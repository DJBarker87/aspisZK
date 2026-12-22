//! H4: TLS termination policy validation and persistent per-IP rate limiting
//! for Aspis V2 relayer and cosigner services.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::net::IpAddr;
use std::path::Path;
#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TlsConfigErrorV2 {
    MissingCertOrKey,
    InsecureKeyPermissions,
    InsecureMinTlsVersion,
    BodyLimitOutOfRange,
    TimeoutOutOfRange,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsProxyConfigV2 {
    pub cert_path: std::path::PathBuf,
    pub key_path: std::path::PathBuf,
    pub min_tls_version: String,
    pub max_body_bytes: usize,
    pub request_timeout_secs: u64,
    pub trusted_proxy_peers: Vec<IpAddr>,
}

impl TlsProxyConfigV2 {
    pub fn validate(&self) -> Result<(), TlsConfigErrorV2> {
        if !self.cert_path.is_file() || !self.key_path.is_file() {
            return Err(TlsConfigErrorV2::MissingCertOrKey);
        }
        #[cfg(unix)]
        {
            let mode = fs::metadata(&self.key_path)
                .map_err(|_| TlsConfigErrorV2::MissingCertOrKey)?
                .permissions()
                .mode();
            if mode & 0o077 != 0 {
                return Err(TlsConfigErrorV2::InsecureKeyPermissions);
            }
        }
        if !matches!(self.min_tls_version.as_str(), "1.2" | "1.3") {
            return Err(TlsConfigErrorV2::InsecureMinTlsVersion);
        }
        if self.max_body_bytes == 0 || self.max_body_bytes > 256 * 1024 {
            return Err(TlsConfigErrorV2::BodyLimitOutOfRange);
        }
        if self.request_timeout_secs == 0 || self.request_timeout_secs > 120 {
            return Err(TlsConfigErrorV2::TimeoutOutOfRange);
        }
        Ok(())
    }

    /// Resolves the rate-limit client IP. `X-Forwarded-For` is trusted ONLY when
    /// the direct socket peer appears in `trusted_proxy_peers` (preventing spoofing).
    pub fn resolve_client_ip(&self, peer_ip: IpAddr, x_forwarded_for: Option<&str>) -> IpAddr {
        if !self.trusted_proxy_peers.contains(&peer_ip) {
            return peer_ip;
        }
        x_forwarded_for
            .and_then(|hdr| hdr.split(',').next())
            .and_then(|first| first.trim().parse::<IpAddr>().ok())
            .unwrap_or(peer_ip)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct IpWindowEntryV2 {
    window_start_secs: u64,
    count: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RateLimitDenyV2 {
    PerIpLimitExceeded,
    GlobalLimitExceeded,
    TableSaturated,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PerIpRateLimiterV2 {
    window_secs: u64,
    per_ip_limit: u32,
    global_limit: u32,
    max_tracked_ips: usize,
    global_window_start_secs: u64,
    global_count: u32,
    per_ip: BTreeMap<String, IpWindowEntryV2>,
}

impl PerIpRateLimiterV2 {
    pub fn new(
        window_secs: u64,
        per_ip_limit: u32,
        global_limit: u32,
        max_tracked_ips: usize,
    ) -> Self {
        Self {
            window_secs: window_secs.max(1),
            per_ip_limit,
            global_limit,
            max_tracked_ips: max_tracked_ips.max(1),
            global_window_start_secs: 0,
            global_count: 0,
            per_ip: BTreeMap::new(),
        }
    }

    pub fn check_and_record(&mut self, ip: IpAddr, now_secs: u64) -> Result<(), RateLimitDenyV2> {
        let win_start = (now_secs / self.window_secs) * self.window_secs;
        if win_start != self.global_window_start_secs {
            self.global_window_start_secs = win_start;
            self.global_count = 0;
        }
        // Evict stale IP entries before checking table capacity.
        self.per_ip
            .retain(|_, v| now_secs.saturating_sub(v.window_start_secs) < self.window_secs);
        if self.global_count >= self.global_limit {
            return Err(RateLimitDenyV2::GlobalLimitExceeded);
        }
        let key = ip.to_string();
        if let Some(entry) = self.per_ip.get_mut(&key) {
            if entry.window_start_secs != win_start {
                entry.window_start_secs = win_start;
                entry.count = 0;
            }
            if entry.count >= self.per_ip_limit {
                return Err(RateLimitDenyV2::PerIpLimitExceeded);
            }
            entry.count += 1;
        } else {
            if self.per_ip.len() >= self.max_tracked_ips {
                return Err(RateLimitDenyV2::TableSaturated);
            }
            if self.per_ip_limit == 0 {
                return Err(RateLimitDenyV2::PerIpLimitExceeded);
            }
            self.per_ip.insert(
                key,
                IpWindowEntryV2 {
                    window_start_secs: win_start,
                    count: 1,
                },
            );
        }
        self.global_count += 1;
        Ok(())
    }

    pub fn save_json(&self, path: &Path) -> std::io::Result<()> {
        let tmp = path.with_extension("tmp");
        let mut f = OpenOptions::new()
            .create(true)
            .truncate(true)
            .write(true)
            .open(&tmp)?;
        let raw = serde_json::to_vec_pretty(self)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
        f.write_all(&raw)?;
        f.sync_all()?;
        fs::rename(&tmp, path)
    }

    pub fn load_json(path: &Path) -> std::io::Result<Self> {
        let raw = fs::read(path)?;
        serde_json::from_slice(&raw)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::str::FromStr;

    #[test]
    fn rate_limiter_enforces_per_ip_global_saturation_and_persistence() {
        let mut lim = PerIpRateLimiterV2::new(3600, 2, 3, 2);
        let ip1 = IpAddr::from_str("198.51.100.1").unwrap();
        let ip2 = IpAddr::from_str("198.51.100.2").unwrap();
        let ip3 = IpAddr::from_str("198.51.100.3").unwrap();

        assert!(lim.check_and_record(ip1, 3601).is_ok());
        assert!(lim.check_and_record(ip1, 3602).is_ok());
        assert_eq!(
            lim.check_and_record(ip1, 3603).unwrap_err(),
            RateLimitDenyV2::PerIpLimitExceeded
        );
        assert!(lim.check_and_record(ip2, 3604).is_ok());
        assert_eq!(
            lim.check_and_record(ip3, 3605).unwrap_err(),
            RateLimitDenyV2::GlobalLimitExceeded
        );
        // Persistence round-trip preserves counts across restarts.
        let p = std::env::temp_dir().join(format!("aspis-v2-h4-{}.json", std::process::id()));
        lim.save_json(&p).unwrap();
        let mut reloaded = PerIpRateLimiterV2::load_json(&p).unwrap();
        assert_eq!(
            reloaded.check_and_record(ip1, 3610).unwrap_err(),
            RateLimitDenyV2::GlobalLimitExceeded
        );
        // New window resets counts.
        assert!(reloaded.check_and_record(ip1, 7200).is_ok());
        let _ = fs::remove_file(&p);

        // Saturation fails closed even when global limit has headroom.
        let mut sat = PerIpRateLimiterV2::new(3600, 2, 10, 1);
        assert!(sat.check_and_record(ip1, 100).is_ok());
        assert_eq!(
            sat.check_and_record(ip2, 101).unwrap_err(),
            RateLimitDenyV2::TableSaturated
        );
    }

    #[test]
    fn tls_config_and_proxy_ip_resolution() {
        let dir = std::env::temp_dir().join(format!("aspis-v2-h4-tls-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cert = dir.join("cert.pem");
        let key = dir.join("key.pem");
        fs::write(&cert, b"CERT").unwrap();
        fs::write(&key, b"KEY").unwrap();
        #[cfg(unix)]
        fs::set_permissions(&key, fs::Permissions::from_mode(0o600)).unwrap();

        let proxy = IpAddr::from_str("127.0.0.1").unwrap();
        let cfg = TlsProxyConfigV2 {
            cert_path: cert,
            key_path: key.clone(),
            min_tls_version: "1.3".into(),
            max_body_bytes: 128 * 1024,
            request_timeout_secs: 30,
            trusted_proxy_peers: vec![proxy],
        };
        assert!(cfg.validate().is_ok());
        assert_eq!(
            cfg.resolve_client_ip(proxy, Some("203.0.113.9, 10.0.0.1")),
            IpAddr::from_str("203.0.113.9").unwrap()
        );
        let untrusted = IpAddr::from_str("203.0.113.5").unwrap();
        assert_eq!(
            cfg.resolve_client_ip(untrusted, Some("198.51.100.7")),
            untrusted
        );

        #[cfg(unix)]
        {
            fs::set_permissions(&key, fs::Permissions::from_mode(0o644)).unwrap();
            assert_eq!(cfg.validate().unwrap_err(), TlsConfigErrorV2::InsecureKeyPermissions);
        }
        let _ = fs::remove_dir_all(&dir);
    }
}
