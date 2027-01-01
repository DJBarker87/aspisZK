//! HTTP transport used for JSON-RPC, relayers, Kora gateways and cosigners.
//!
//! The wallet sends every network request through one [`HttpTransport`]. The default,
//! [`UreqTransport`] (feature `ureq-transport`), is a blocking client with rustls TLS. Supply
//! your own implementation to route requests through a proxy, add headers, or mock the network
//! in tests.

use std::time::Duration;

/// HTTP method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    /// `GET`
    Get,
    /// `POST`
    Post,
}

/// One HTTP request.
#[derive(Clone, Copy, Debug)]
pub struct HttpRequest<'a> {
    /// Method.
    pub method: Method,
    /// Absolute `http://` or `https://` URL. Treat it as secret: RPC URLs often embed API keys.
    pub url: &'a str,
    /// `Content-Type` header, when there is a body.
    pub content_type: Option<&'a str>,
    /// Request body.
    pub body: Option<&'a [u8]>,
    /// Whole-request timeout.
    pub timeout: Duration,
}

/// One HTTP response: status code and body, whatever the status.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpResponse {
    /// Status code.
    pub status: u16,
    /// Body bytes.
    pub body: Vec<u8>,
}

/// A blocking HTTP client.
///
/// Implementations must return non-2xx statuses as `Ok` responses (the wallet interprets status
/// codes itself) and must never log the URL or body. The error string must not contain the URL.
///
/// ```
/// use aspis_pay::transport::{HttpRequest, HttpResponse, HttpTransport};
///
/// /// Answers every request with HTTP 503.
/// struct Down;
/// impl HttpTransport for Down {
///     fn request(&self, _req: HttpRequest<'_>) -> Result<HttpResponse, String> {
///         Ok(HttpResponse { status: 503, body: Vec::new() })
///     }
/// }
/// ```
pub trait HttpTransport: Send + Sync {
    /// Perform `req`.
    fn request(&self, req: HttpRequest<'_>) -> Result<HttpResponse, String>;
}

/// [`HttpTransport`] on `ureq` 3 (rustls TLS, webpki root certificates, connection reuse).
///
/// ```
/// # #[cfg(feature = "ureq-transport")] {
/// use aspis_pay::transport::UreqTransport;
/// let t = UreqTransport::new();
/// # let _ = t; }
/// ```
#[cfg(feature = "ureq-transport")]
#[derive(Clone)]
pub struct UreqTransport {
    agent: ureq::Agent,
}

#[cfg(feature = "ureq-transport")]
impl Default for UreqTransport {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "ureq-transport")]
impl UreqTransport {
    /// A transport with its own connection pool.
    // `ring::default_provider` is deprecated only for lacking post-quantum key exchange;
    // aws-lc-rs would add it but needs CMake/NASM on Windows and cross targets.
    #[allow(deprecated)]
    pub fn new() -> Self {
        let config = ureq::Agent::config_builder()
            .http_status_as_error(false)
            .max_redirects(0)
            .user_agent("aspis-pay")
            .tls_config(
                ureq::tls::TlsConfig::builder()
                    .provider(ureq::tls::TlsProvider::Rustls)
                    .root_certs(ureq::tls::RootCerts::WebPki)
                    // ring: portable (no CMake/NASM), and no process-wide provider is installed.
                    .unversioned_rustls_crypto_provider(std::sync::Arc::new(rustls::crypto::ring::default_provider()))
                    .build(),
            )
            .build();
        Self { agent: ureq::Agent::new_with_config(config) }
    }
}

#[cfg(feature = "ureq-transport")]
impl HttpTransport for UreqTransport {
    fn request(&self, req: HttpRequest<'_>) -> Result<HttpResponse, String> {
        use std::io::Read;
        let timeout = Some(req.timeout.max(Duration::from_secs(1)));
        let result = match req.method {
            Method::Get => self.agent.get(req.url).config().timeout_global(timeout).build().call(),
            Method::Post => {
                let mut b = self.agent.post(req.url).config().timeout_global(timeout).build();
                if let Some(ct) = req.content_type {
                    b = b.header("Content-Type", ct);
                }
                b.send(req.body.unwrap_or(&[]))
            }
        };
        // ureq errors can quote the URL; report only the kind.
        let mut resp = result.map_err(|e| format!("HTTP transport failed ({})", error_kind(&e)))?;
        let status = resp.status().as_u16();
        let mut body = Vec::new();
        resp.body_mut()
            .as_reader()
            .take(64 << 20)
            .read_to_end(&mut body)
            .map_err(|_| "HTTP transport failed (body)".to_string())?;
        Ok(HttpResponse { status, body })
    }
}

#[cfg(feature = "ureq-transport")]
fn error_kind(e: &ureq::Error) -> &'static str {
    match e {
        ureq::Error::Timeout(_) => "timeout",
        ureq::Error::Io(_) => "io",
        ureq::Error::HostNotFound => "host not found",
        ureq::Error::ConnectionFailed => "connection failed",
        ureq::Error::Tls(_) => "tls",
        ureq::Error::BadUri(_) => "bad url",
        _ => "other",
    }
}
