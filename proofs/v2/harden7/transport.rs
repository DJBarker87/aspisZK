//! Direct TLS for the two public listeners. The keeper has a separate HTTP listener.
use crate::hardening::tls_ratelimit::TlsProxyConfigV2;
use rustls::{
    pki_types::{pem::PemObject, CertificateDer, PrivateKeyDer},
    ServerConfig, ServerConnection, StreamOwned,
};
use std::{
    io::{self, Read, Write},
    net::{IpAddr, TcpStream},
    sync::{atomic::{AtomicUsize, Ordering}, Arc},
    time::{Duration, Instant},
};

pub struct ListenerTls {
    config: Arc<ServerConfig>,
    timeout: Duration,
    max_body: usize,
}

impl ListenerTls {
    pub fn new(settings: &TlsProxyConfigV2) -> Result<Self, String> {
        settings.validate().map_err(|e| format!("TLS policy: {e:?}"))?;
        if !settings.trusted_proxy_peers.is_empty() {
            return Err("direct TLS requires an empty trusted_proxy_peers list".into());
        }
        let chain = CertificateDer::pem_file_iter(&settings.cert_path)
            .map_err(|_| "cannot open TLS chain")?
            .collect::<Result<Vec<_>, _>>().map_err(|_| "invalid certificate PEM")?;
        let key = PrivateKeyDer::from_pem_file(&settings.key_path)
            .map_err(|_| "invalid TLS private key")?;
        let versions = if settings.min_tls_version == "1.3" {
            &[&rustls::version::TLS13][..]
        } else {
            rustls::DEFAULT_VERSIONS
        };
        let config = ServerConfig::builder_with_provider(Arc::new(rustls::crypto::ring::default_provider()))
            .with_protocol_versions(versions).map_err(|_| "TLS versions")?
            .with_no_client_auth()
            .with_single_cert(chain, key).map_err(|_| "invalid TLS identity")?;
        Ok(Self {
            config: Arc::new(config),
            timeout: Duration::from_secs(settings.request_timeout_secs),
            max_body: settings.max_body_bytes,
        })
    }

    pub fn accept(&self, socket: TcpStream, cap: usize)
        -> io::Result<(StreamOwned<ServerConnection, TimedSocket>, IpAddr, usize)> {
        let peer = socket.peer_addr()?.ip().to_canonical();
        socket.set_write_timeout(Some(self.timeout))?;
        let socket = TimedSocket { socket, end: Instant::now() + self.timeout };
        let conn = ServerConnection::new(self.config.clone()).map_err(io::Error::other)?;
        Ok((StreamOwned::new(conn, socket), peer, cap.min(self.max_body)))
    }
}

// Charge the handshake and the entire request against a single read deadline.
pub struct TimedSocket {
    socket: TcpStream,
    end: Instant,
}

impl Read for TimedSocket {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let left = self.end.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        self.socket.set_read_timeout(Some(left))?;
        self.socket.read(buf)
    }
}

impl Write for TimedSocket {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.socket.write(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.socket.flush()
    }
}

static ACTIVE: AtomicUsize = AtomicUsize::new(0);
pub struct Permit;
impl Permit {
    pub fn acquire() -> Option<Self> {
        ACTIVE.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| (n < 128).then_some(n+1))
            .ok().map(|_| Self)
    }
}
impl Drop for Permit {
    fn drop(&mut self) {
        ACTIVE.fetch_sub(1, Ordering::Relaxed);
    }
}

#[test]
fn bounded_until_connection_drops() {
    let mut permits: Vec<_> = (0..128).map(|_| Permit::acquire().unwrap()).collect();
    assert!(Permit::acquire().is_none());
    permits.pop();
    assert!(Permit::acquire().is_some());
}
