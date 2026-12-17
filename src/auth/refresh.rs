//! On-demand refresh. Only requests that are due for renewal enter the
//! in-flight map. The exchange outlives the initiating HTTP request so a
//! disconnected client cannot drop a rotated token before it is committed.
use super::{
    grant::Grant,
    now,
    session::{Key, Lookup, Session},
    verify, Auth, Failure, Identity, Snapshot,
};
use crate::model::{Host, Provider};
use anyhow::{bail, Context, Result};
use openidconnect::{
    core::CoreErrorResponseType, Nonce, NonceVerifier, OAuth2TokenResponse, RefreshToken,
    RequestTokenError,
};
use std::{
    collections::HashMap,
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::sync::watch;

#[derive(Default)]
pub(super) struct Flights(Mutex<HashMap<String, watch::Receiver<()>>>);

// Remove the entry even if a worker shuts down or the exchange panics.
struct Flight {
    auth: Arc<Auth>,
    id: String,
}

impl Drop for Flight {
    fn drop(&mut self) {
        self.auth.renewals.0.lock().unwrap().remove(&self.id);
    }
}

impl Auth {
    pub async fn identity(
        self: &Arc<Self>,
        h: &Host,
        p: &'static Provider,
        sid: Option<&str>,
    ) -> Result<Option<Identity>> {
        let Some(sid) = sid else { return Ok(None) };
        let key = Key::new(h, p, sid);
        let (state, key) = self.storage(move |db| Ok((db.lookup(&key)?, key))).await?;
        let state = if matches!(state, Lookup::Refresh) {
            let mut finished = self.join_refresh(p, key.clone());
            finished.changed().await.context("session renewal failed")?;
            // Read the committed record even for the leader. A concurrent
            // logout, idle expiry or policy change must win over this request.
            self.storage(move |db| db.lookup(&key)).await?
        } else {
            state
        };
        match state {
            Lookup::Missing => Ok(None),
            Lookup::Ready(identity) => Ok(Some(identity)),
            Lookup::Unavailable | Lookup::Refresh => bail!("renewal unavailable"),
        }
    }

    fn join_refresh(self: &Arc<Self>, p: &'static Provider, key: Key) -> watch::Receiver<()> {
        let mut flights = self.renewals.0.lock().unwrap();
        if let Some(rx) = flights.get(&key.id) {
            return rx.clone();
        }
        let (tx, rx) = watch::channel(());
        flights.insert(key.id.clone(), rx.clone());
        drop(flights);
        let flight = Flight {
            auth: self.clone(),
            id: key.id.clone(),
        };
        tokio::spawn(async move {
            let result = flight.auth.refresh(p, key).await;
            drop(flight);
            if result.is_ok() {
                let _ = tx.send(());
            } else {
                log::warn!(target: "gate::auth", "provider={} stage=renewal outcome=failed", p.name);
            }
        });
        rx
    }

    async fn refresh(&self, p: &Provider, key: Key) -> Result<()> {
        let (candidate, key) = self.storage(move |db| Ok((db.renewal(&key)?, key))).await?;
        let Some((mut session, mut sealed)) = candidate else {
            return Ok(());
        };
        let cipher = &self.issuers[p.name].grants;
        let Ok(mut grant) = cipher.open(&key, &mut sealed) else {
            // A changed client secret makes the previous grant unreadable.
            return self.end_session(p, key).await;
        };
        // The issuer can rotate the grant before UserInfo completes. Keep its
        // replacement outside the timed future, even if that future is dropped.
        let mut replacement = None;
        let response = tokio::time::timeout(
            Duration::from_secs(10),
            self.exchange(p, &grant, &session, &mut replacement),
        )
        .await
        .unwrap_or(Err(Failure::Unavailable));
        match response {
            Ok((claims, expires)) => {
                session.identity.claims = claims;
                session.renew(now(), expires, p.session.refresh_before);
            }
            Err(Failure::Rejected) => return self.end_session(p, key).await,
            Err(Failure::Unavailable) => {
                log::warn!(target: "gate::auth", "provider={} stage=renewal outcome=unavailable", p.name);
                session.refresh_at = Some(now() + 3);
            }
        }
        let rotated = if let Some(token) = replacement {
            grant.token = token;
            let Ok(sealed) = cipher.seal(&key, &grant) else {
                return self.end_session(p, key).await;
            };
            Some(sealed)
        } else {
            None
        };
        let commit_key = key.clone();
        if let Err(e) = self
            .storage(move |db| db.finish_refresh(&commit_key, &session, rotated.as_deref()))
            .await
        {
            self.end_session(p, key).await?;
            return Err(e);
        }
        Ok(())
    }

    async fn end_session(&self, p: &Provider, key: Key) -> Result<()> {
        log::info!(target: "gate::auth", "provider={} stage=renewal outcome=rejected", p.name);
        self.storage(move |db| db.logout(&key.id)).await
    }

    async fn exchange(
        &self,
        p: &Provider,
        grant: &Grant,
        session: &Session,
        replacement: &mut Option<RefreshToken>,
    ) -> Result<(Snapshot, i64), Failure> {
        let client = self.client(p, self.metadata(p).await.map_err(|_| Failure::Unavailable)?);
        let Ok(request) = client.exchange_refresh_token(&grant.token) else {
            return Err(Failure::Unavailable);
        };
        let tokens = match request.request_async(&self.http).await {
            Ok(tokens) => tokens,
            Err(RequestTokenError::ServerResponse(err))
                if matches!(err.error(), CoreErrorResponseType::InvalidGrant) =>
            {
                return Err(Failure::Rejected);
            }
            Err(_) => return Err(Failure::Unavailable),
        };
        // OIDC Core 12.2 permits omission of the nonce on refresh. If present
        // it must still refer to the original login.
        let check_nonce = |nonce: Option<&Nonce>| match nonce {
            Some(n) => (&Nonce::new(grant.nonce.clone())).verify(Some(n)),
            None => Ok(()),
        };
        let Ok(claims) = verify(&client, p, &tokens, check_nonce) else {
            return Err(Failure::Rejected);
        };
        if tokens
            .refresh_token()
            .is_some_and(|token| token.secret().is_empty())
            || claims.subject != session.identity.subject
            || claims.azp != grant.azp
            || claims
                .auth_time
                .zip(grant.auth_time)
                .is_some_and(|(new, old)| new != old)
            || claims.expires <= now()
        {
            return Err(Failure::Rejected);
        }
        *replacement = tokens.refresh_token().cloned();
        let slots = self
            .snapshot(
                p,
                &client,
                &tokens,
                &claims,
                grant.original_scopes.as_deref(),
            )
            .await?;
        if claims.expires <= now() {
            return Err(Failure::Rejected);
        }
        Ok((slots, claims.expires))
    }
}
