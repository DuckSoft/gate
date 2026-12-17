//! Bound issuer responses while streaming, before the OIDC client parses them.
//! Keep transport errors and protocol rejections distinct, without carrying
//! response bodies or provider error strings into application diagnostics.
use openidconnect::AsyncHttpClient;
use openidconnect::{
    core::CoreErrorResponseType, HttpRequest, HttpResponse, RequestTokenError,
    StandardErrorResponse,
};
use serde::Deserialize;
use std::{borrow::Cow, fmt, future::Future, pin::Pin, time::Duration};

const MAX_DOCUMENT: usize = 256 * 1024;
// A token response includes the encoded ID token, access and refresh tokens.
// Discovery metadata and the issuer's key set use the same transport limit.
const MAX_RESPONSE: usize = 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    Rejected,
    Unavailable,
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "OIDC exchange {self:?}")
    }
}
impl std::error::Error for Failure {}

type TokenError = RequestTokenError<Failure, StandardErrorResponse<CoreErrorResponseType>>;

impl From<TokenError> for Failure {
    fn from(error: TokenError) -> Self {
        match error {
            TokenError::Request(failure) => failure,
            TokenError::ServerResponse(e) if e.error() != &CoreErrorResponseType::InvalidGrant => {
                Self::Unavailable
            }
            // An invalid grant or malformed token cannot renew an identity.
            _ => Self::Rejected,
        }
    }
}

async fn bounded_body(response: &mut reqwest::Response, limit: usize) -> Result<Vec<u8>, Failure> {
    let status = response.status();
    if status.is_server_error() || matches!(status.as_u16(), 408 | 429) {
        return Err(Failure::Unavailable);
    }
    let mut body = Vec::new();
    while let Some(chunk) = response.chunk().await.map_err(|_| Failure::Unavailable)? {
        if chunk.len() > limit - body.len() {
            return Err(Failure::Rejected);
        }
        body.extend_from_slice(&chunk);
    }
    Ok(body)
}

// Gate requires an ID token on both exchanges. Inspect only the envelope
// before handing it to openidconnect for parsing and signature verification.
fn check_token(body: &[u8]) -> Result<(), Failure> {
    #[derive(Deserialize)]
    struct Envelope<'a> {
        #[serde(borrow)]
        id_token: Cow<'a, str>,
        // oauth2 also maps explicit null to None. Only an omitted scope may
        // inherit the requested or original grant.
        #[serde(default, borrow, rename = "scope")]
        _scope: Cow<'a, str>,
    }
    let envelope: Envelope<'_> = serde_json::from_slice(body).map_err(|_| Failure::Rejected)?;
    let payload = envelope
        .id_token
        .split('.')
        .nth(1)
        .ok_or(Failure::Rejected)?;
    if payload.len() > (MAX_DOCUMENT * 4).div_ceil(3) {
        return Err(Failure::Rejected);
    }
    Ok(())
}

pub(super) struct IssuerHttp(reqwest::Client);

impl IssuerHttp {
    pub(super) fn new() -> Result<Self, reqwest::Error> {
        reqwest::Client::builder()
            .https_only(true)
            .redirect(reqwest::redirect::Policy::none())
            .timeout(Duration::from_secs(10))
            .build()
            .map(Self)
    }

    pub(super) async fn user_info(
        &self,
        endpoint: &url::Url,
        token: &str,
    ) -> Result<Vec<u8>, Failure> {
        use Failure::{Rejected, Unavailable};
        let mut response = self
            .0
            .get(endpoint.clone())
            .bearer_auth(token)
            .header("Accept", "application/json")
            .send()
            .await
            .map_err(|_| Unavailable)?;
        let body = bounded_body(&mut response, MAX_DOCUMENT).await?;
        if response.status() != reqwest::StatusCode::OK
            || !response
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok())
                .and_then(|v| v.split(';').next())
                .is_some_and(|v| v.trim().eq_ignore_ascii_case("application/json"))
        {
            return Err(Rejected);
        }
        Ok(body)
    }
}

impl<'a> AsyncHttpClient<'a> for IssuerHttp {
    type Error = Failure;
    type Future = Pin<Box<dyn Future<Output = Result<HttpResponse, Failure>> + Send + 'a>>;

    fn call(&'a self, request: HttpRequest) -> Self::Future {
        Box::pin(async move {
            // Only token exchanges use POST. Discovery and JWKS use GET.
            let token = request.method() == http::Method::POST;
            let request = request.try_into().map_err(|_| Failure::Rejected)?;
            let mut response = self
                .0
                .execute(request)
                .await
                .map_err(|_| Failure::Unavailable)?;
            let body = bounded_body(&mut response, MAX_RESPONSE).await?;
            if token && response.status() == http::StatusCode::OK {
                check_token(&body)?;
            }
            let mut result = HttpResponse::new(body);
            *result.status_mut() = response.status();
            *result.version_mut() = response.version();
            *result.headers_mut() = std::mem::take(response.headers_mut());
            Ok(result)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};

    #[test]
    fn token_size_counts_decoded_bytes_including_the_last_partial_block() {
        for n in [MAX_DOCUMENT - 1, MAX_DOCUMENT, MAX_DOCUMENT + 1] {
            let payload = URL_SAFE_NO_PAD.encode(vec![b'x'; n]);
            let body = format!(r#"{{"id_token":"header.{payload}.signature"}}"#);
            assert_eq!(check_token(body.as_bytes()).is_ok(), n <= MAX_DOCUMENT);
        }
    }

    #[test]
    fn omitted_and_malformed_scopes_are_distinct() {
        assert!(check_token(br#"{"id_token":"a.b.c"}"#).is_ok());
        assert!(check_token(br#"{"id_token":"a.b.c","scope":"openid"}"#).is_ok());
        assert_eq!(
            check_token(br#"{"id_token":"a.b.c","scope":null}"#),
            Err(Failure::Rejected)
        );
    }

    #[tokio::test]
    async fn enforce_limit_without_trusting_content_length() {
        for (status, len, error) in [
            (200, 4, None),
            (200, 5, Some(Failure::Rejected)),
            (429, 5, Some(Failure::Unavailable)),
            (503, 0, Some(Failure::Unavailable)),
        ] {
            let mut response = http::Response::builder()
                .status(status)
                .body(vec![0u8; len])
                .unwrap()
                .into();
            assert_eq!(bounded_body(&mut response, 4).await.err(), error);
        }
    }
}
