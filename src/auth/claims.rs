//! One authorization snapshot per verified exchange. Nix assigns the same
//! ordered slots to the extraction plan and all policies using this client.
use super::{Auth, Client, Failure, Verified};
use crate::model::{Claim, ClaimSource, ClaimType, Provider, Text};
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use openidconnect::{
    core::{CoreTokenResponse, CoreTokenType},
    OAuth2TokenResponse, Scope,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

const MAX_ITEMS: usize = 4096;

// Retain the original wire representation for group-only redb sessions.
#[derive(Serialize, Deserialize, Clone)]
#[serde(rename_all = "lowercase")]
pub enum Snapshot {
    Groups(Vec<String>),
    Claims(Vec<Vec<String>>),
}

impl Snapshot {
    pub fn slots(&self) -> &[Vec<String>] {
        match self {
            Self::Groups(values) => std::slice::from_ref(values),
            Self::Claims(values) => values,
        }
    }
}

pub(super) fn legacy_field(fields: &[Claim]) -> Option<Text> {
    match fields {
        [] => Some(""),
        [Claim {
            name,
            source: ClaimSource::IdToken,
            kind: ClaimType::StringList,
            requires: [],
        }] => Some(name),
        _ => None,
    }
}

// RFC 6749 sections 5.1 and 6. An omitted response scope means the requested
// grant at login, and the original grant on a refresh without a scope parameter.
fn permitted(field: &Claim, granted: Option<&[Scope]>) -> bool {
    // Nix already checked that every required scope is requested.
    granted.is_none_or(|scopes| {
        field
            .requires
            .iter()
            .all(|s| scopes.iter().any(|g| g.as_str() == *s))
    })
}

fn extract(kind: &ClaimType, value: Value) -> Option<Vec<String>> {
    match (kind, value) {
        (ClaimType::String, Value::String(s)) => Some(vec![s]),
        (ClaimType::StringList, Value::Array(xs)) if xs.len() <= MAX_ITEMS => xs
            .into_iter()
            .map(|x| {
                if let Value::String(s) = x {
                    Some(s)
                } else {
                    None
                }
            })
            .collect(),
        _ => None,
    }
}

fn document(bytes: &[u8]) -> Result<Value, Failure> {
    let value: Value = serde_json::from_slice(bytes).map_err(|_| Failure::Rejected)?;
    if !value.is_object() {
        return Err(Failure::Rejected);
    }
    Ok(value)
}

impl Auth {
    pub(super) async fn snapshot(
        &self,
        p: &Provider,
        client: &Client,
        tokens: &CoreTokenResponse,
        verified: &Verified,
        original: Option<&[Scope]>,
    ) -> Result<Snapshot, Failure> {
        let reported = tokens.scopes().map(Vec::as_slice);
        // Never broaden a narrowed original grant even if the server later
        // reports a superset. Each field is independent inside an any rule.
        let eligible = |c: &Claim| permitted(c, original) && permitted(c, reported);
        let needs = |source| p.claims.iter().any(|c| c.source == source && eligible(c));
        let mut id = if needs(ClaimSource::IdToken) {
            // Read extra fields from the exact token already authenticated by verify().
            let raw = tokens
                .extra_fields()
                .id_token()
                .ok_or(Failure::Rejected)?
                .to_string();
            let payload = raw.split('.').nth(1).ok_or(Failure::Rejected)?;
            document(
                &URL_SAFE_NO_PAD
                    .decode(payload)
                    .map_err(|_| Failure::Rejected)?,
            )?
        } else {
            Value::Null
        };
        let mut info = if needs(ClaimSource::UserInfo) {
            self.user_info(client, tokens, &verified.subject).await?
        } else {
            Value::Null
        };

        let mut slots = Vec::with_capacity(p.claims.len());
        for field in p.claims {
            let source = match field.source {
                ClaimSource::IdToken => &mut id,
                ClaimSource::UserInfo => &mut info,
            };
            let result = if !eligible(field) {
                Err("scope")
            } else if let Some(value) = source.get_mut(field.name) {
                extract(&field.kind, value.take()).ok_or("invalid")
            } else {
                Err("missing")
            };
            slots.push(result.unwrap_or_else(|reason| {
                log::debug!(target: "gate::auth",
                    "provider={} source={:?} field={} outcome={reason}",
                    p.name, field.source, field.name
                );
                Vec::new()
            }));
        }
        if legacy_field(p.claims).is_some() {
            Ok(Snapshot::Groups(slots.pop().unwrap_or_default()))
        } else {
            Ok(Snapshot::Claims(slots))
        }
    }

    async fn user_info(
        &self,
        client: &Client,
        tokens: &CoreTokenResponse,
        subject: &str,
    ) -> Result<Value, Failure> {
        use Failure::Rejected;
        let endpoint = client.user_info_url().ok_or(Rejected)?.url();
        if tokens.token_type() != &CoreTokenType::Bearer
            || tokens.access_token().secret().is_empty()
        {
            return Err(Rejected);
        }
        let body = self
            .http
            .user_info(endpoint, tokens.access_token().secret())
            .await?;
        let info = document(&body)?;
        if info.get("sub").and_then(Value::as_str) != Some(subject) {
            return Err(Rejected);
        }
        Ok(info)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn extract_requires_the_exact_declared_shape() {
        use ClaimType::{String, StringList};
        assert_eq!(extract(&String, json!("A")).unwrap(), ["A"]);
        assert_eq!(extract(&StringList, json!(["A", "b"])).unwrap(), ["A", "b"]);
        assert!(extract(&StringList, json!([])).unwrap().is_empty());
        assert!(extract(&StringList, json!("A")).is_none());
        assert!(extract(&String, json!(["A"])).is_none());
        assert!(extract(&StringList, json!(["A", null])).is_none());
        assert!(extract(&StringList, json!(vec!["a"; MAX_ITEMS + 1])).is_none());
    }

    #[test]
    fn explicit_grants_must_include_all_required_scopes() {
        let field = Claim {
            name: "roles",
            source: ClaimSource::IdToken,
            kind: ClaimType::StringList,
            requires: &["a", "b"],
        };
        assert!(permitted(&field, None));
        assert!(permitted(
            &field,
            Some(&[Scope::new("b".into()), Scope::new("a".into())])
        ));
        assert!(!permitted(
            &field,
            Some(&[Scope::new("a".into()), Scope::new("B".into())])
        ));
        assert!(!permitted(&field, Some(&[])));
        assert!(legacy_field(&[field]).is_none());
    }

    #[test]
    fn redb_identities_preserve_group_sessions_and_empty_slots() {
        for (data, expected) in [
            (json!({"groups": ["old"]}), vec![vec!["old"]]),
            (json!({"claims": [[], ["new"]]}), vec![vec![], vec!["new"]]),
        ] {
            let mut row = json!({"issuer":"https://issuer.test","subject":"user","csrf":"test"});
            row.as_object_mut()
                .unwrap()
                .extend(data.as_object().unwrap().clone());
            let identity: super::super::Identity = serde_json::from_value(row.clone()).unwrap();
            assert_eq!(identity.claims.slots(), expected);
            assert_eq!(serde_json::to_value(identity).unwrap(), row);
        }
    }
}
