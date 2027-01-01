//! Shared HTTP, RPC, durable-persistence, and sponsored-deposit cosigner logic
//! for the Aspis V2 local wallet services (`relayer_v2` and `cosigner_v2`).

pub mod deposit_limits;

use aspis_core::field::M31;
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, POOL_V24_DEPOSIT_HEADER_BYTES,
};
use aspis_pool::{
    pool_v1_pair_forest_lane_address, pool_v1_pair_forest_master_address,
    pool_v1_root_page_address, pool_v1_vault_token_account_address, LEGACY_SPL_TOKEN_PROGRAM_ID,
    NATIVE_SOL_ASSET_MINT,
};
use aspis_statement::pool_v1::f5w24_types::{
    PairForestLaneState24, ROOT_PAGE_24_CAPACITY,
};
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, digest24_canonical, note_commitment_24, Digest24,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signature as Ed25519Signature, Signer, SigningKey, VerifyingKey};
use serde_json::{json, Value};
use solana_program::pubkey::Pubkey;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    io::{ErrorKind, Read, Write},
    net::TcpStream,
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    str::FromStr,
    sync::{Mutex, OnceLock},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

pub const COMPUTE_BUDGET: &str = "ComputeBudget111111111111111111111111111111";
pub const STRICT_CU_LIMIT: u32 = 1_299_999;

/// Canonical V2 `ASNE` envelope constants (matching `docs/v2-128/wallet/src/envelope_v2.rs`).
pub const RECIPIENT_ENVELOPE_24_BYTES: usize = 1248;
pub const CHANGE_ENVELOPE_24_BYTES: usize = 152;
pub const NOTE_ENVELOPE_24_MAGIC: [u8; 4] = *b"ASNE";
pub const NOTE_ENVELOPE_24_VERSION: u8 = 2;
pub const ENVELOPE_KIND_RECIPIENT_24: u8 = 0x01;
pub const ENVELOPE_KIND_CHANGE_24: u8 = 0x02;
pub const XWING_HPKE_KEM_ID: u16 = 0x647a;
pub const SYMMETRIC_KEM_ID_NONE: u16 = 0x0000;
pub const HKDF_SHA256_KDF_ID: u16 = 0x0001;
pub const CHACHA20_POLY1305_AEAD_ID: u16 = 0x0003;
pub const NOTE_AEAD_CIPHERTEXT_24_BYTES: u16 = 112;

/// Maximum priority fee (in lamports) a sponsored SPL deposit may ask the sponsor to pay.
pub const MAX_SPONSOR_PRIORITY_LAMPORTS: u64 = 100_000;

/// Conservative lifetime for unconfirmed per-source-ATA deposit reservations (matches Solana blockhash expiry).
pub const PENDING_SOURCE_TTL: Duration = Duration::from_secs(120);

pub fn p(s: &str) -> Pubkey {
    Pubkey::from_str(s).expect("pubkey")
}

pub fn pk_of(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(k.verifying_key().to_bytes())
}

pub fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hex length".into());
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    for pair in s.as_bytes().chunks_exact(2) {
        let b = u8::from_str_radix(std::str::from_utf8(pair).map_err(|_| "bad utf8")?, 16)
            .map_err(|_| "bad hex")?;
        out.push(b);
    }
    Ok(out)
}

pub fn hex_decode_fixed<const N: usize>(s: &str) -> Result<[u8; N], String> {
    hex_decode(s)?
        .try_into()
        .map_err(|_| format!("expected {N} bytes"))
}

pub fn encode_base58(input: &[u8]) -> String {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let zeros = input.iter().take_while(|&&b| b == 0).count();
    let mut digits = Vec::<u8>::new();
    for &byte in input {
        let mut carry = u32::from(byte);
        for d in digits.iter_mut() {
            carry += u32::from(*d) << 8;
            *d = (carry % 58) as u8;
            carry /= 58;
        }
        while carry > 0 {
            digits.push((carry % 58) as u8);
            carry /= 58;
        }
    }
    let mut out = String::with_capacity(zeros + digits.len());
    for _ in 0..zeros {
        out.push('1');
    }
    for &d in digits.iter().rev() {
        out.push(ALPHABET[d as usize] as char);
    }
    out
}

pub fn load_key(path: &Path) -> SigningKey {
    let raw = fs::read(path).expect("read key");
    let seed: [u8; 32] = if raw.len() == 32 {
        raw.try_into().unwrap()
    } else {
        let arr: Vec<u8> = serde_json::from_slice(&raw).unwrap();
        arr[..32].try_into().unwrap()
    };
    SigningKey::from_bytes(&seed)
}

/// Ensure `path` exists with strict owner-only directory permissions (`0o700`, `R6`).
pub fn ensure_private_dir(path: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut builder = fs::DirBuilder::new();
        builder.recursive(true).mode(0o700);
        builder
            .create(path)
            .map_err(|e| format!("mkdir {}: {e}", path.display()))?;
        fs::set_permissions(path, fs::Permissions::from_mode(0o700))
            .map_err(|e| format!("chmod 0700 {}: {e}", path.display()))?;
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(path).map_err(|e| format!("mkdir {}: {e}", path.display()))?;
    }
    Ok(())
}

/// Atomically write `bytes` to `path` with mode `0o600`, syncing both the temp file
/// and the parent directory entry (matching V1 `crates/aspis-wallet/src/bin/relayer.rs:33-46`).
/// Newly created parent directories are created with mode `0o700` (`R6`).
pub fn durable_write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    if !parent.exists() {
        ensure_private_dir(parent)?;
    }
    let pid = std::process::id();
    let tmp_name = format!(
        ".{}.tmp.{pid}",
        path.file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("durable")
    );
    let tmp = parent.join(tmp_name);
    let mut f = fs::OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .mode(0o600)
        .open(&tmp)
        .map_err(|e| format!("open tmp: {e}"))?;
    f.write_all(bytes).map_err(|e| format!("write: {e}"))?;
    f.sync_all().map_err(|e| format!("sync: {e}"))?;
    drop(f);
    fs::rename(&tmp, path).map_err(|e| format!("rename: {e}"))?;
    if let Ok(dir) = fs::File::open(parent) {
        let _ = dir.sync_all();
    }
    Ok(())
}

#[cfg(unix)]
pub mod file_lock {
    use std::fs::{self, File};
    use std::io;
    use std::os::unix::fs::OpenOptionsExt;
    use std::os::unix::io::AsRawFd;
    use std::path::Path;

    const LOCK_EX: std::ffi::c_int = 2;
    const LOCK_UN: std::ffi::c_int = 8;

    extern "C" {
        fn flock(fd: std::ffi::c_int, operation: std::ffi::c_int) -> std::ffi::c_int;
    }

    pub struct FileLockGuard {
        file: File,
    }

    impl FileLockGuard {
        pub fn lock_exclusive(lock_path: &Path) -> Result<Self, String> {
            let file = fs::OpenOptions::new()
                .create(true)
                .read(true)
                .write(true)
                .mode(0o600)
                .open(lock_path)
                .map_err(|e| format!("open lock {}: {e}", lock_path.display()))?;
            let fd = file.as_raw_fd();
            loop {
                let rc = unsafe { flock(fd, LOCK_EX) };
                if rc == 0 {
                    return Ok(Self { file });
                }
                let err = io::Error::last_os_error();
                if err.kind() != io::ErrorKind::Interrupted {
                    return Err(format!("flock {}: {err}", lock_path.display()));
                }
            }
        }
    }

    impl Drop for FileLockGuard {
        fn drop(&mut self) {
            unsafe {
                let _ = flock(self.file.as_raw_fd(), LOCK_UN);
            }
        }
    }
}

pub fn unix_time_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or(Duration::ZERO)
        .as_millis() as u64
}

fn parse_plain_http_url(url: &str) -> Option<(String, String)> {
    let rest = url.strip_prefix("http://")?;
    let (host_port, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if host_port.is_empty() || host_port.contains('@') {
        return None;
    }
    let addr = if host_port.contains(':') {
        host_port.to_string()
    } else {
        format!("{host_port}:80")
    };
    Some((addr, path.to_string()))
}

fn http_pool() -> &'static Mutex<HashMap<String, Vec<TcpStream>>> {
    static POOL: OnceLock<Mutex<HashMap<String, Vec<TcpStream>>>> = OnceLock::new();
    POOL.get_or_init(|| Mutex::new(HashMap::new()))
}

fn read_http_response(stream: &mut TcpStream) -> Result<(u16, Vec<u8>, bool), String> {
    let mut buf = Vec::with_capacity(4096);
    let mut tmp = [0u8; 4096];
    let header_end = loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos + 4;
        }
        let n = stream.read(&mut tmp).map_err(|e| format!("http read: {e}"))?;
        if n == 0 {
            return Err("http eof before headers".into());
        }
        buf.extend_from_slice(&tmp[..n]);
        if buf.len() > 65_536 {
            return Err("http headers too large".into());
        }
    };
    let head = String::from_utf8_lossy(&buf[..header_end - 4]);
    let status: u16 = head
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| "bad http status line".to_string())?;
    let mut content_len: Option<usize> = None;
    let mut chunked = false;
    let mut conn_close = false;
    for line in head.lines().skip(1) {
        let low = line.to_ascii_lowercase();
        if let Some(v) = low.strip_prefix("content-length:") {
            content_len = v.trim().parse().ok();
        } else if let Some(v) = low.strip_prefix("transfer-encoding:") {
            if v.contains("chunked") {
                chunked = true;
            }
        } else if let Some(v) = low.strip_prefix("connection:") {
            if v.contains("close") {
                conn_close = true;
            }
        }
    }
    let mut rest = buf[header_end..].to_vec();
    let body = if chunked {
        let mut out = Vec::new();
        let mut cursor = 0usize;
        loop {
            while rest[cursor..].windows(2).position(|w| w == b"\r\n").is_none() {
                let n = stream.read(&mut tmp).map_err(|e| format!("chunk read: {e}"))?;
                if n == 0 {
                    return Err("eof in chunk size".into());
                }
                rest.extend_from_slice(&tmp[..n]);
            }
            let rel_end = rest[cursor..].windows(2).position(|w| w == b"\r\n").unwrap();
            let size_line = std::str::from_utf8(&rest[cursor..cursor + rel_end])
                .map_err(|_| "bad chunk size utf8")?;
            let size_hex = size_line.split(';').next().unwrap_or("").trim();
            let sz = usize::from_str_radix(size_hex, 16).map_err(|_| "bad chunk size")?;
            cursor += rel_end + 2;
            if sz == 0 {
                // Consume trailing CRLF after 0-length terminator if buffered or present.
                while rest.len() < cursor + 2 {
                    let n = stream.read(&mut tmp).map_err(|e| format!("chunk end: {e}"))?;
                    if n == 0 {
                        break;
                    }
                    rest.extend_from_slice(&tmp[..n]);
                }
                break;
            }
            while rest.len() < cursor + sz + 2 {
                let n = stream.read(&mut tmp).map_err(|e| format!("chunk data: {e}"))?;
                if n == 0 {
                    return Err("eof in chunk data".into());
                }
                rest.extend_from_slice(&tmp[..n]);
            }
            out.extend_from_slice(&rest[cursor..cursor + sz]);
            cursor += sz + 2;
        }
        out
    } else if let Some(len) = content_len {
        while rest.len() < len {
            let n = stream.read(&mut tmp).map_err(|e| format!("body read: {e}"))?;
            if n == 0 {
                return Err("eof in body".into());
            }
            rest.extend_from_slice(&tmp[..n]);
        }
        rest.truncate(len);
        rest
    } else {
        conn_close = true;
        loop {
            let n = stream.read(&mut tmp).map_err(|e| format!("body eof read: {e}"))?;
            if n == 0 {
                break;
            }
            rest.extend_from_slice(&tmp[..n]);
        }
        rest
    };
    Ok((status, body, !conn_close))
}

fn http_post_json_keepalive(addr: &str, path: &str, body: &[u8]) -> Result<(u16, Vec<u8>), String> {
    let req = format!(
        "POST {path} HTTP/1.1\r\nHost: {addr}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: keep-alive\r\n\r\n",
        body.len()
    );
    let mut pooled = http_pool()
        .lock()
        .ok()
        .and_then(|mut m| m.get_mut(addr).and_then(Vec::pop));
    for attempt in 0..2 {
        let (mut stream, reused) = if attempt == 0 {
            if let Some(s) = pooled.take() {
                (s, true)
            } else {
                let s = TcpStream::connect(addr).map_err(|e| format!("http connect {addr}: {e}"))?;
                let _ = s.set_nodelay(true);
                let _ = s.set_read_timeout(Some(Duration::from_secs(45)));
                let _ = s.set_write_timeout(Some(Duration::from_secs(45)));
                (s, false)
            }
        } else {
            let s = TcpStream::connect(addr).map_err(|e| format!("http connect {addr}: {e}"))?;
            let _ = s.set_nodelay(true);
            let _ = s.set_read_timeout(Some(Duration::from_secs(45)));
            let _ = s.set_write_timeout(Some(Duration::from_secs(45)));
            (s, false)
        };
        if stream.write_all(req.as_bytes()).is_err() || stream.write_all(body).is_err() {
            if reused {
                continue;
            }
            return Err("http write failed".into());
        }
        match read_http_response(&mut stream) {
            Ok((status, resp_body, keep_alive)) => {
                if keep_alive {
                    if let Ok(mut m) = http_pool().lock() {
                        let slot = m.entry(addr.to_string()).or_default();
                        if slot.len() < 32 {
                            slot.push(stream);
                        }
                    }
                }
                return Ok((status, resp_body));
            }
            Err(_) if reused => continue,
            Err(e) => return Err(e),
        }
    }
    Err("http keepalive exhausted".into())
}

const RENT_CACHE_TTL: Duration = Duration::from_secs(600);

fn rent_cache() -> &'static Mutex<HashMap<(String, u64), (u64, Instant)>> {
    static CACHE: OnceLock<Mutex<HashMap<(String, u64), (u64, Instant)>>> = OnceLock::new();
    CACHE.get_or_init(|| Mutex::new(HashMap::new()))
}

/// Cached `getMinimumBalanceForRentExemption(data_len)` per endpoint (10-minute TTL).
pub fn cached_rent_min(endpoint: &str, data_len: u64) -> Result<u64, String> {
    let key = (endpoint.to_string(), data_len);
    if let Ok(guard) = rent_cache().lock() {
        if let Some(&(val, at)) = guard.get(&key) {
            if at.elapsed() < RENT_CACHE_TTL {
                return Ok(val);
            }
        }
    }
    let val = rpc_call(
        endpoint,
        "getMinimumBalanceForRentExemption",
        json!([data_len]),
    )?
    .as_u64()
    .ok_or_else(|| format!("rent minimum({data_len}) missing"))?;
    if let Ok(mut guard) = rent_cache().lock() {
        guard.insert(key, (val, Instant::now()));
    }
    Ok(val)
}

pub fn rpc_call(endpoint: &str, method: &str, params: Value) -> Result<Value, String> {
    let body = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).to_string();
    let raw_resp = if let Some((addr, path)) = parse_plain_http_url(endpoint) {
        let (status, resp) = http_post_json_keepalive(&addr, &path, body.as_bytes())?;
        if status != 200 {
            return Err(format!("RPC {method} HTTP {status}"));
        }
        resp
    } else {
        let mut child = Command::new("curl")
            .args([
                "-sS",
                "--max-time",
                "45",
                "-H",
                "Content-Type: application/json",
                "--data-binary",
                "@-",
                endpoint,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("curl: {e}"))?;
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(body.as_bytes())
            .map_err(|e| format!("{e}"))?;
        let out = child.wait_with_output().map_err(|e| format!("{e}"))?;
        if !out.status.success() {
            return Err(format!(
                "curl failed: {}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        out.stdout
    };
    let v: Value = serde_json::from_slice(&raw_resp).map_err(|e| format!("json: {e}"))?;
    if !v["error"].is_null() {
        return Err(format!("RPC {method}: {}", v["error"]));
    }
    Ok(v["result"].clone())
}

pub fn format_http_response(status: u16, ctype: &str, body_len: usize, cors_origin: Option<&str>) -> String {
    let reason = match status {
        200 => "OK",
        204 => "No Content",
        400 => "Bad Request",
        404 => "Not Found",
        409 => "Conflict",
        413 => "Payload Too Large",
        429 => "Too Many Requests",
        503 => "Service Unavailable",
        _ => "Error",
    };
    let cors_hdrs = match cors_origin {
        Some(o) if !o.is_empty() => format!(
            "Access-Control-Allow-Origin: {o}\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type\r\nCross-Origin-Resource-Policy: cross-origin\r\n"
        ),
        _ => String::new(),
    };
    format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: {ctype}\r\nContent-Length: {body_len}\r\nCache-Control: no-store\r\n{cors_hdrs}Connection: close\r\n\r\n"
    )
}

pub fn respond_with_cors(
    stream: &mut TcpStream,
    status: u16,
    ctype: &str,
    body: &[u8],
    cors_origin: Option<&str>,
) {
    let head = format_http_response(status, ctype, body.len(), cors_origin);
    let _ = stream.write_all(head.as_bytes());
    if !body.is_empty() {
        let _ = stream.write_all(body);
    }
}

pub fn respond(stream: &mut TcpStream, status: u16, ctype: &str, body: &[u8]) {
    respond_with_cors(stream, status, ctype, body, None);
}

pub fn read_http_request(
    stream: &mut TcpStream,
    max_content_len: usize,
) -> Option<(String, String, Vec<u8>)> {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(15)));
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    let mut header_end = None;
    let mut content_len = 0usize;
    let max_hdr = max_content_len.saturating_add(5000);
    while header_end.is_none() {
        let Ok(n) = stream.read(&mut chunk) else {
            return None;
        };
        if n == 0 {
            return None;
        }
        buf.extend_from_slice(&chunk[..n]);
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            header_end = Some(pos + 4);
            let hdr_str = String::from_utf8_lossy(&buf[..pos]);
            for line in hdr_str.lines() {
                if let Some(v) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    content_len = v.trim().parse().unwrap_or(0);
                }
            }
            if content_len > max_content_len {
                respond(stream, 400, "text/plain", b"body too large");
                return None;
            }
        }
        if buf.len() > max_hdr {
            return None;
        }
    }
    let body_start = header_end.unwrap();
    while buf.len() < body_start + content_len {
        let Ok(n) = stream.read(&mut chunk) else {
            return None;
        };
        if n == 0 {
            break;
        }
        buf.extend_from_slice(&chunk[..n]);
    }
    let first_line = String::from_utf8_lossy(&buf[..body_start])
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    let mut parts = first_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let body = buf[body_start..buf.len().min(body_start + content_len)].to_vec();
    Some((method, path, body))
}

pub fn validate_envelope_header(env: &[u8], is_recipient: bool) -> Result<(), String> {
    let (expected_len, kind, kem_id) = if is_recipient {
        (
            RECIPIENT_ENVELOPE_24_BYTES,
            ENVELOPE_KIND_RECIPIENT_24,
            XWING_HPKE_KEM_ID,
        )
    } else {
        (
            CHANGE_ENVELOPE_24_BYTES,
            ENVELOPE_KIND_CHANGE_24,
            SYMMETRIC_KEM_ID_NONE,
        )
    };
    if env.len() != expected_len
        || env[0..4] != NOTE_ENVELOPE_24_MAGIC
        || env[4] != NOTE_ENVELOPE_24_VERSION
        || env[5] != kind
        || u16::from_be_bytes([env[6], env[7]]) != kem_id
        || u16::from_be_bytes([env[8], env[9]]) != HKDF_SHA256_KDF_ID
        || u16::from_be_bytes([env[10], env[11]]) != CHACHA20_POLY1305_AEAD_ID
        || u16::from_be_bytes([env[12], env[13]]) != NOTE_AEAD_CIPHERTEXT_24_BYTES
        || env[14] != 0
        || (is_recipient && env[15] != 0)
    {
        return Err("invalid inner ASNE v2 envelope header".into());
    }
    Ok(())
}

// ============================================================================
// Strict Solana v0 Message Decoder & Sponsored SPL Deposit Validator (D1/W1/W4)
// ============================================================================

#[derive(Debug, Clone)]
pub struct DecodedCompiledIx {
    pub program_id: Pubkey,
    pub program_is_signer: bool,
    pub program_is_writable: bool,
    pub accounts: Vec<(Pubkey, bool /*is_signer*/, bool /*is_writable*/)>,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct DecodedV0Message {
    pub num_required_signatures: u8,
    pub num_readonly_signed_accounts: u8,
    pub num_readonly_unsigned_accounts: u8,
    pub keys: Vec<Pubkey>,
    pub recent_blockhash: [u8; 32],
    pub instructions: Vec<DecodedCompiledIx>,
}

pub fn read_short_u16(bytes: &[u8], pos: &mut usize) -> Result<usize, String> {
    let mut val: u32 = 0;
    for i in 0..3 {
        let b = *bytes.get(*pos).ok_or("truncated short_u16")?;
        *pos += 1;
        val |= u32::from(b & 0x7f) << (7 * i);
        if b < 0x80 {
            if i > 0 && b == 0 {
                return Err("non-canonical short_u16".into());
            }
            if val > u32::from(u16::MAX) {
                return Err("short_u16 overflow".into());
            }
            return Ok(val as usize);
        }
    }
    Err("overlong short_u16".into())
}

/// Strictly decode a Solana v0 message (`0x80` prefix, zero address lookup tables,
/// canonical short_u16 lengths, unique static account keys, zero trailing bytes).
pub fn decode_v0_message(raw: &[u8]) -> Result<DecodedV0Message, String> {
    let mut pos = 0usize;
    let take_u8 = |p: &mut usize| -> Result<u8, String> {
        let b = *raw.get(*p).ok_or("v0 message truncated")?;
        *p += 1;
        Ok(b)
    };
    let take_slice = |p: &mut usize, n: usize| -> Result<&[u8], String> {
        let end = p.checked_add(n).ok_or("v0 length overflow")?;
        let s = raw.get(*p..end).ok_or("v0 message truncated")?;
        *p = end;
        Ok(s)
    };

    if take_u8(&mut pos)? != 0x80 {
        return Err("expected Solana v0 message prefix 0x80".into());
    }
    let num_required_signatures = take_u8(&mut pos)?;
    let num_readonly_signed_accounts = take_u8(&mut pos)?;
    let num_readonly_unsigned_accounts = take_u8(&mut pos)?;
    let key_count = read_short_u16(raw, &mut pos)?;
    if num_required_signatures == 0
        || num_readonly_signed_accounts >= num_required_signatures
        || usize::from(num_required_signatures) + usize::from(num_readonly_unsigned_accounts)
            > key_count
    {
        return Err("invalid v0 message header".into());
    }

    let mut keys = Vec::with_capacity(key_count);
    let mut seen = BTreeSet::new();
    for _ in 0..key_count {
        let kbytes: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();
        let pk = Pubkey::new_from_array(kbytes);
        if !seen.insert(pk) {
            return Err("duplicate static account key in v0 message".into());
        }
        keys.push(pk);
    }
    let recent_blockhash: [u8; 32] = take_slice(&mut pos, 32)?.try_into().unwrap();

    let key_meta = |idx: usize| -> Result<(Pubkey, bool, bool), String> {
        let pk = *keys.get(idx).ok_or("account index out of bounds")?;
        let signers = usize::from(num_required_signatures);
        let ro_signed = usize::from(num_readonly_signed_accounts);
        let ro_unsigned = usize::from(num_readonly_unsigned_accounts);
        let is_signer = idx < signers;
        let is_writable = if is_signer {
            idx < signers - ro_signed
        } else {
            idx < key_count - ro_unsigned
        };
        Ok((pk, is_signer, is_writable))
    };

    let ix_count = read_short_u16(raw, &mut pos)?;
    let mut instructions = Vec::with_capacity(ix_count);
    for _ in 0..ix_count {
        let prog_idx = usize::from(take_u8(&mut pos)?);
        let (program_id, program_is_signer, program_is_writable) = key_meta(prog_idx)?;
        let acct_len = read_short_u16(raw, &mut pos)?;
        let acct_indices = take_slice(&mut pos, acct_len)?;
        let mut accounts = Vec::with_capacity(acct_len);
        for &idx in acct_indices {
            accounts.push(key_meta(usize::from(idx))?);
        }
        let data_len = read_short_u16(raw, &mut pos)?;
        let data = take_slice(&mut pos, data_len)?.to_vec();
        instructions.push(DecodedCompiledIx {
            program_id,
            program_is_signer,
            program_is_writable,
            accounts,
            data,
        });
    }

    let alt_count = read_short_u16(raw, &mut pos)?;
    if alt_count != 0 {
        return Err("address lookup tables are forbidden in sponsored deposits".into());
    }
    if pos != raw.len() {
        return Err("trailing bytes in v0 message".into());
    }

    Ok(DecodedV0Message {
        num_required_signatures,
        num_readonly_signed_accounts,
        num_readonly_unsigned_accounts,
        keys,
        recent_blockhash,
        instructions,
    })
}

#[derive(Debug, Clone)]
pub struct CosignPolicy {
    pub sponsor_pk: Pubkey,
    pub pool: Pubkey,
    pub mint: Pubkey,
    pub asset_id: u32,
    pub max_priority_lamports: u64,
    pub include_deposit_limits: bool,
}

#[derive(Debug, Clone)]
pub struct CosignStructural {
    pub msg: DecodedV0Message,
    pub pool_ix_idx: usize,
    pub lane_id: u8,
    pub lane_pk: Pubkey,
    pub owner_key: Digest24,
    pub expected_leaf_index: u64,
    pub amount: u32,
    pub user_authority: Pubkey,
    pub cu_limit: u32,
    pub priority_lamports: u64,
}

#[derive(Debug, Clone)]
pub struct ValidatedCosignDeposit {
    pub lane_id: u8,
    pub expected_leaf_index: u64,
    pub amount: u32,
    pub source_token_account: Pubkey,
    pub user_authority: Pubkey,
    pub is_genesis_or_rollover: bool,
    pub priority_lamports: u64,
}

/// Phase 1 (pure, pre-RPC): decode Solana v0 message, enforce SPL-only policy, exact
/// 2-signer header (sponsor writable at 0, user readonly at 1), readonly non-signer
/// program IDs (`W4`), allowed programs `{ComputeBudget, cfg.pool}` only, explicit
/// `SetComputeUnitLimit` (`W1`), bounded priority fee, and valid 152-byte `ASNE` v2
/// change envelope payload in `AS2D` (`W4`).
pub fn validate_cosign_structural(
    raw: &[u8],
    policy: &CosignPolicy,
) -> Result<CosignStructural, String> {
    if policy.mint == NATIVE_SOL_ASSET_MINT {
        return Err("sponsored deposit is only supported for SPL pools".into());
    }
    let msg = decode_v0_message(raw)?;
    if msg.num_required_signatures != 2 || msg.num_readonly_signed_accounts != 1 {
        return Err(
            "sponsored deposit requires exactly 2 signers (1 writable sponsor, 1 readonly user)"
                .into(),
        );
    }
    if msg.keys[0] != policy.sponsor_pk {
        return Err("fee payer (key[0]) must be the configured deposit sponsor".into());
    }
    let user_authority = msg.keys[1];
    if user_authority == policy.sponsor_pk {
        return Err("user authority cannot alias deposit sponsor".into());
    }

    let cb_id = p(COMPUTE_BUDGET);
    let mut seen_cu_limit: Option<u32> = None;
    let mut seen_cu_price: Option<u64> = None;
    let mut pool_ix_idx: Option<usize> = None;

    for (idx, ix) in msg.instructions.iter().enumerate() {
        // W4: program_id accounts must never be marked writable or signer.
        if ix.program_is_signer || ix.program_is_writable {
            return Err("program_id account must be readonly and non-signer in sponsored deposit".into());
        }
        if ix.program_id == cb_id {
            if !ix.accounts.is_empty() {
                return Err("ComputeBudget instruction must have zero accounts".into());
            }
            match ix.data.first().copied() {
                Some(2) if ix.data.len() == 5 => {
                    if seen_cu_limit.is_some() {
                        return Err("duplicate SetComputeUnitLimit instruction".into());
                    }
                    let units = u32::from_le_bytes(ix.data[1..5].try_into().unwrap());
                    if units == 0 || units > STRICT_CU_LIMIT {
                        return Err("ComputeUnitLimit out of bounds".into());
                    }
                    seen_cu_limit = Some(units);
                }
                Some(3) if ix.data.len() == 9 => {
                    if seen_cu_price.is_some() {
                        return Err("duplicate SetComputeUnitPrice instruction".into());
                    }
                    let micro_lamports = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
                    seen_cu_price = Some(micro_lamports);
                }
                _ => {
                    return Err("disallowed ComputeBudget instruction in sponsored deposit".into());
                }
            }
        } else if ix.program_id == policy.pool {
            if pool_ix_idx.is_some() {
                return Err("multiple Pool instructions in sponsored deposit".into());
            }
            pool_ix_idx = Some(idx);
        } else {
            return Err(format!(
                "disallowed program {} in sponsored deposit",
                ix.program_id
            ));
        }
    }

    let pool_ix_idx = pool_ix_idx.ok_or("missing Pool AS2D instruction")?;
    // W1: Require an explicit SetComputeUnitLimit so Agave's default CU grant cannot exceed the fee cap.
    let cu_limit = seen_cu_limit
        .ok_or("sponsored deposit requires explicit SetComputeUnitLimit instruction")?;
    let cu_price = seen_cu_price.unwrap_or(0);
    let priority_lamports_u128 =
        (u128::from(cu_price) * u128::from(cu_limit)).div_ceil(1_000_000);
    if priority_lamports_u128 > u128::from(policy.max_priority_lamports) {
        return Err("sponsored deposit priority fee exceeds sponsor limit".into());
    }
    let priority_lamports = priority_lamports_u128 as u64;

    let pool_ix = &msg.instructions[pool_ix_idx];
    let dep = decode_pair_forest_deposit_w24_instruction(&pool_ix.data)
        .map_err(|e| format!("invalid AS2D instruction data: {e:?}"))?;
    // W4: Restrict sponsored AS2D payload to the 152-byte ASNE v2 change envelope documented in WALLET2.md.
    let payload = pool_ix
        .data
        .get(POOL_V24_DEPOSIT_HEADER_BYTES..)
        .ok_or("missing AS2D encrypted note payload")?;
    if dep.encrypted_note_payload_len as usize != CHANGE_ENVELOPE_24_BYTES
        || payload.len() != CHANGE_ENVELOPE_24_BYTES
    {
        return Err("sponsored deposit requires 152-byte ASNE v2 change envelope payload".into());
    }
    validate_envelope_header(payload, false)?;

    let lane_id = dep.lane_id;
    let master = pool_v1_pair_forest_master_address(&policy.pool, &policy.mint).0;
    let lane_pk = pool_v1_pair_forest_lane_address(&policy.pool, &master, lane_id)
        .map_err(|_| "lane PDA derivation failed")?
        .0;

    Ok(CosignStructural {
        msg,
        pool_ix_idx,
        lane_id,
        lane_pk,
        owner_key: dep.owner_key,
        expected_leaf_index: dep.expected_leaf_index,
        amount: dep.amount,
        user_authority,
        cu_limit,
        priority_lamports,
    })
}

/// Phase 2 (pure, given live lane sequence): enforce `AS2D` v2 `expected_leaf_index == live_lane_seq`,
/// verify the Pool-derived deposit commitment is canonical (Option B3 accepts `cm[9] == 0`
/// unconditionally), reconstruct the exact expected SPL account list, and require exact
/// account/signer/writable equality, unique accounts, and zero unreferenced keys.
pub fn validate_cosign_against_lane(
    st: &CosignStructural,
    policy: &CosignPolicy,
    live_lane_seq: u64,
) -> Result<ValidatedCosignDeposit, String> {
    if st.expected_leaf_index != live_lane_seq {
        return Err(format!(
            "stale deposit expected_leaf_index: {} != live {live_lane_seq}",
            st.expected_leaf_index
        ));
    }
    let salt = derive_deposit_salt_24(st.lane_id, live_lane_seq);
    let cm = note_commitment_24(&st.owner_key, st.amount, M31(policy.asset_id), &salt);
    if !digest24_canonical(&cm) {
        return Err("deposit commitment is non-canonical".into());
    }
    let master = pool_v1_pair_forest_master_address(&policy.pool, &policy.mint).0;
    let vault_pk = pool_v1_vault_token_account_address(&policy.pool, &master).0;
    let cur_page_num = live_lane_seq / (ROOT_PAGE_24_CAPACITY as u64);
    let next_page_num = (live_lane_seq + 1) / (ROOT_PAGE_24_CAPACITY as u64);
    let is_genesis = live_lane_seq == 0;
    let is_rollover = next_page_num != cur_page_num;
    let cur_page_pk = pool_v1_root_page_address(&policy.pool, &st.lane_pk, cur_page_num).0;
    let next_page_pk = pool_v1_root_page_address(&policy.pool, &st.lane_pk, next_page_num).0;

    let pool_ix = &st.msg.instructions[st.pool_ix_idx];
    let src_idx = if is_rollover { 5 } else { 4 };
    let source_token_account = pool_ix
        .accounts
        .get(src_idx)
        .ok_or("missing source_token_account in AS2D")?
        .0;
    if source_token_account == policy.sponsor_pk
        || source_token_account == vault_pk
        || source_token_account == master
        || source_token_account == st.lane_pk
        || source_token_account == st.user_authority
    {
        return Err("invalid source_token_account alias in AS2D".into());
    }

    let mut expected: Vec<(Pubkey, bool, bool)> = vec![
        (master, false, false),
        (st.lane_pk, false, true),
    ];
    if is_rollover {
        expected.push((cur_page_pk, false, false));
        expected.push((next_page_pk, false, true));
    } else {
        expected.push((cur_page_pk, false, true));
    }
    expected.extend([
        (policy.mint, false, false),
        (source_token_account, false, true),
        (st.user_authority, true, false),
        (vault_pk, false, true),
        (LEGACY_SPL_TOKEN_PROGRAM_ID, false, false),
    ]);
    if is_genesis || is_rollover {
        expected.push((policy.sponsor_pk, true, true));
        expected.push((Pubkey::default(), false, false));
    }
    if policy.include_deposit_limits {
        let limits_pda =
            deposit_limits::pool_v24_deposit_limits_address(&policy.pool, &master).0;
        expected.push((limits_pda, false, false));
    }

    let mut ix_unique = BTreeSet::new();
    for (pk, _, _) in &expected {
        if !ix_unique.insert(*pk) {
            return Err("duplicate account in reconstructed AS2D layout".into());
        }
    }
    if pool_ix.accounts != expected {
        return Err(
            "AS2D account list, order, or privileges do not match canonical SPL layout".into(),
        );
    }

    let mut allowed_keys = BTreeSet::new();
    allowed_keys.insert(policy.sponsor_pk);
    for ix in &st.msg.instructions {
        allowed_keys.insert(ix.program_id);
        for (pk, _, _) in &ix.accounts {
            allowed_keys.insert(*pk);
        }
    }
    if st.msg.keys.iter().any(|k| !allowed_keys.contains(k)) {
        return Err("unreferenced extra account key in sponsored deposit message".into());
    }

    Ok(ValidatedCosignDeposit {
        lane_id: st.lane_id,
        expected_leaf_index: st.expected_leaf_index,
        amount: st.amount,
        source_token_account,
        user_authority: st.user_authority,
        is_genesis_or_rollover: is_genesis || is_rollover,
        priority_lamports: st.priority_lamports,
    })
}

// ============================================================================
// Durable, Cross-Process Atomic Reserve-Then-Commit Cosign Spend Limiter (W1/R1)
// ============================================================================

const COSIGN_WINDOW_MS: u64 = 3_600_000;
const COSIGN_STATE_VERSION: u64 = 1;

#[derive(Clone, Debug)]
struct PendingSourceDeposit {
    tx_sig: Option<String>,
    raw_amount: u64,
    reserved_at_ms: u64,
    tag: String,
}

#[derive(Clone, Debug)]
struct PendingLeafSlot {
    tx_sig: Option<String>,
    reserved_at_ms: u64,
    tag: String,
}

#[derive(Clone, Debug)]
struct CosignWindow {
    window_start_ms: u64,
    cosigns: u32,
    start_sponsor_total: Option<u64>,
    /// Sum of `max_tx_cost` for every cosignature committed or currently reserved in this hour.
    /// Prevents burst/TOCTOU/restart/replica overruns before transactions land on chain (`W1`/`R1`).
    committed_lamports: u64,
    /// Unconfirmed per-source-token-account deposits keyed by base58 `source_token_account`.
    pending_sources: BTreeMap<String, Vec<PendingSourceDeposit>>,
    /// Unconfirmed `(lane_id, expected_leaf_index)` reservations preventing concurrent double-cosign
    /// of guaranteed-to-lose `AS2D` v2 races (`F2`).
    pending_lane_leaves: BTreeMap<(u8, u64), PendingLeafSlot>,
}

impl CosignWindow {
    fn fresh(now_ms: u64) -> Self {
        Self {
            window_start_ms: now_ms,
            cosigns: 0,
            start_sponsor_total: None,
            committed_lamports: 0,
            pending_sources: BTreeMap::new(),
            pending_lane_leaves: BTreeMap::new(),
        }
    }

    fn reset_if_expired(&mut self, now_ms: u64) {
        if now_ms.saturating_sub(self.window_start_ms) >= COSIGN_WINDOW_MS {
            *self = Self::fresh(now_ms);
        }
    }

    fn to_json(&self) -> Value {
        let mut pending = serde_json::Map::new();
        for (ata, list) in &self.pending_sources {
            let arr: Vec<Value> = list
                .iter()
                .map(|e| {
                    json!({
                        "tx_sig": e.tx_sig,
                        "raw_amount": e.raw_amount,
                        "reserved_at_ms": e.reserved_at_ms,
                        "tag": e.tag,
                    })
                })
                .collect();
            pending.insert(ata.clone(), Value::Array(arr));
        }
        let mut pending_leaves = serde_json::Map::new();
        for ((lane_id, leaf_idx), slot) in &self.pending_lane_leaves {
            pending_leaves.insert(
                format!("{lane_id}:{leaf_idx}"),
                json!({
                    "tx_sig": slot.tx_sig,
                    "reserved_at_ms": slot.reserved_at_ms,
                    "tag": slot.tag,
                }),
            );
        }
        json!({
            "version": COSIGN_STATE_VERSION,
            "window_start_ms": self.window_start_ms,
            "cosigns": self.cosigns,
            "start_sponsor_total": self.start_sponsor_total,
            "committed_lamports": self.committed_lamports,
            "pending_sources": Value::Object(pending),
            "pending_lane_leaves": Value::Object(pending_leaves),
        })
    }

    fn from_json(v: &Value) -> Result<Self, String> {
        if v.get("version").and_then(Value::as_u64) != Some(COSIGN_STATE_VERSION) {
            return Err("unsupported cosign state version".into());
        }
        let window_start_ms = v
            .get("window_start_ms")
            .and_then(Value::as_u64)
            .ok_or("missing window_start_ms")?;
        let cosigns = u32::try_from(
            v.get("cosigns")
                .and_then(Value::as_u64)
                .ok_or("missing cosigns")?,
        )
        .map_err(|_| "cosigns overflow")?;
        let start_sponsor_total = match v.get("start_sponsor_total") {
            None | Some(Value::Null) => None,
            Some(x) => Some(x.as_u64().ok_or("bad start_sponsor_total")?),
        };
        let committed_lamports = v
            .get("committed_lamports")
            .and_then(Value::as_u64)
            .ok_or("missing committed_lamports")?;
        let pending_obj = v
            .get("pending_sources")
            .and_then(Value::as_object)
            .ok_or("missing pending_sources")?;
        let mut pending_sources = BTreeMap::new();
        for (ata, arr_v) in pending_obj {
            let arr = arr_v.as_array().ok_or("bad pending_sources entry")?;
            let mut entries = Vec::with_capacity(arr.len());
            for row in arr {
                let tx_sig = match row.get("tx_sig") {
                    None | Some(Value::Null) => None,
                    Some(s) => Some(s.as_str().ok_or("bad tx_sig")?.to_string()),
                };
                let raw_amount = row
                    .get("raw_amount")
                    .and_then(Value::as_u64)
                    .ok_or("missing raw_amount")?;
                let reserved_at_ms = row
                    .get("reserved_at_ms")
                    .and_then(Value::as_u64)
                    .ok_or("missing reserved_at_ms")?;
                let tag = row
                    .get("tag")
                    .and_then(Value::as_str)
                    .ok_or("missing tag")?
                    .to_string();
                entries.push(PendingSourceDeposit {
                    tx_sig,
                    raw_amount,
                    reserved_at_ms,
                    tag,
                });
            }
            if !entries.is_empty() {
                pending_sources.insert(ata.clone(), entries);
            }
        }
        let mut pending_lane_leaves = BTreeMap::new();
        if let Some(lane_obj_v) = v.get("pending_lane_leaves") {
            let lane_obj = lane_obj_v
                .as_object()
                .ok_or("bad pending_lane_leaves")?;
            for (k, row) in lane_obj {
                let (lane_s, leaf_s) = k
                    .split_once(':')
                    .ok_or("bad pending_lane_leaves key")?;
                let lane_id: u8 = lane_s
                    .parse()
                    .map_err(|_| "bad pending_lane_leaves lane_id")?;
                let expected_leaf_index: u64 = leaf_s
                    .parse()
                    .map_err(|_| "bad pending_lane_leaves leaf_index")?;
                let tx_sig = match row.get("tx_sig") {
                    None | Some(Value::Null) => None,
                    Some(s) => Some(
                        s.as_str()
                            .ok_or("bad pending_lane_leaves tx_sig")?
                            .to_string(),
                    ),
                };
                let reserved_at_ms = row
                    .get("reserved_at_ms")
                    .and_then(Value::as_u64)
                    .ok_or("missing pending_lane_leaves reserved_at_ms")?;
                let tag = row
                    .get("tag")
                    .and_then(Value::as_str)
                    .ok_or("missing pending_lane_leaves tag")?
                    .to_string();
                pending_lane_leaves.insert(
                    (lane_id, expected_leaf_index),
                    PendingLeafSlot {
                        tx_sig,
                        reserved_at_ms,
                        tag,
                    },
                );
            }
        }
        Ok(Self {
            window_start_ms,
            cosigns,
            start_sponsor_total,
            committed_lamports,
            pending_sources,
            pending_lane_leaves,
        })
    }
}

pub struct CosignLimiter {
    cosign_per_hour: u32,
    cosign_spend_lamports_per_hour: u64,
    gate: Mutex<()>,
    window: Mutex<CosignWindow>,
    state_path: Option<PathBuf>,
    lock_path: Option<PathBuf>,
}

pub struct CosignReservation<'a> {
    limiter: &'a CosignLimiter,
    cost: u64,
    source_ata: String,
    lane_id: u8,
    expected_leaf_index: u64,
    tag: String,
    committed: bool,
}

impl<'a> CosignReservation<'a> {
    /// Finalise the reservation after a sponsor signature is cleared to be returned.
    pub fn commit(mut self, tx_sig_b58: String) -> Result<(), (u16, &'static str)> {
        let _guard = self.limiter.gate.lock().map_err(|_| (503, "busy"))?;
        let _flock = self
            .limiter
            .acquire_file_lock()
            .map_err(|_| (503, "cosign state lock unavailable"))?;
        let mut w = self
            .limiter
            .load_window_locked(unix_time_ms())
            .map_err(|_| (503, "cosign state unavailable"))?;
        if let Some(entries) = w.pending_sources.get_mut(&self.source_ata) {
            if let Some(ent) = entries
                .iter_mut()
                .rev()
                .find(|e| e.tx_sig.is_none() && e.tag == self.tag)
            {
                ent.tx_sig = Some(tx_sig_b58.clone());
            }
        }
        if let Some(slot) = w
            .pending_lane_leaves
            .get_mut(&(self.lane_id, self.expected_leaf_index))
        {
            if slot.tx_sig.is_none() && slot.tag == self.tag {
                slot.tx_sig = Some(tx_sig_b58);
            }
        }
        self.limiter
            .save_window_locked(&w)
            .map_err(|_| (503, "cosign state persist failed"))?;
        self.committed = true;
        Ok(())
    }
}

impl Drop for CosignReservation<'_> {
    fn drop(&mut self) {
        if !self.committed {
            let Ok(_guard) = self.limiter.gate.lock() else {
                return;
            };
            let Ok(_flock) = self.limiter.acquire_file_lock() else {
                return;
            };
            let Ok(mut w) = self.limiter.load_window_locked(unix_time_ms()) else {
                return;
            };
            let mut removed_source = false;
            if let Some(entries) = w.pending_sources.get_mut(&self.source_ata) {
                if let Some(pos) = entries
                    .iter()
                    .rposition(|e| e.tx_sig.is_none() && e.tag == self.tag)
                {
                    entries.remove(pos);
                    removed_source = true;
                }
                if entries.is_empty() {
                    w.pending_sources.remove(&self.source_ata);
                }
            }
            let mut removed_leaf = false;
            let leaf_key = (self.lane_id, self.expected_leaf_index);
            if let Some(slot) = w.pending_lane_leaves.get(&leaf_key) {
                if slot.tx_sig.is_none() && slot.tag == self.tag {
                    w.pending_lane_leaves.remove(&leaf_key);
                    removed_leaf = true;
                }
            }
            if removed_source {
                w.cosigns = w.cosigns.saturating_sub(1);
                w.committed_lamports = w.committed_lamports.saturating_sub(self.cost);
            }
            if removed_source || removed_leaf {
                let _ = self.limiter.save_window_locked(&w);
            }
        }
    }
}

impl CosignLimiter {
    pub fn new(cosign_per_hour: u32, cosign_spend_lamports_per_hour: u64) -> Self {
        Self {
            cosign_per_hour,
            cosign_spend_lamports_per_hour,
            gate: Mutex::new(()),
            window: Mutex::new(CosignWindow::fresh(unix_time_ms())),
            state_path: None,
            lock_path: None,
        }
    }

    /// Derive the default shared durable state path for `sponsor_pk` beside its key file (`R1`).
    pub fn default_state_path(sponsor_key_path: &Path, sponsor_pk: &Pubkey) -> PathBuf {
        let base = sponsor_key_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        base.join("cosign-state").join(format!("{sponsor_pk}.json"))
    }

    /// Construct a durable, cross-process `flock`-coordinated cosign limiter (`R1`).
    /// Fails closed if the state directory cannot be secured (`0o700`) or an existing state
    /// file is corrupt.
    pub fn new_persistent(
        cosign_per_hour: u32,
        cosign_spend_lamports_per_hour: u64,
        state_path: PathBuf,
    ) -> Result<Self, String> {
        let parent = state_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        ensure_private_dir(parent)?;
        let lock_path = state_path.with_extension("lock");
        let limiter = Self {
            cosign_per_hour,
            cosign_spend_lamports_per_hour,
            gate: Mutex::new(()),
            window: Mutex::new(CosignWindow::fresh(unix_time_ms())),
            state_path: Some(state_path),
            lock_path: Some(lock_path),
        };
        {
            let _guard = limiter.gate.lock().map_err(|_| "gate mutex poisoned")?;
            let _flock = limiter.acquire_file_lock()?;
            let _ = limiter.load_window_locked(unix_time_ms())?;
        }
        Ok(limiter)
    }

    fn acquire_file_lock(&self) -> Result<Option<file_lock::FileLockGuard>, String> {
        #[cfg(unix)]
        {
            if let Some(ref lp) = self.lock_path {
                return file_lock::FileLockGuard::lock_exclusive(lp).map(Some);
            }
            Ok(None)
        }
        #[cfg(not(unix))]
        {
            Ok(None)
        }
    }

    fn load_window_locked(&self, now_ms: u64) -> Result<CosignWindow, String> {
        if let Some(ref sp) = self.state_path {
            match fs::read(sp) {
                Ok(raw) => {
                    let v: Value = serde_json::from_slice(&raw)
                        .map_err(|e| format!("corrupt cosign state json: {e}"))?;
                    let mut w = CosignWindow::from_json(&v)?;
                    w.reset_if_expired(now_ms);
                    Ok(w)
                }
                Err(e) if e.kind() == ErrorKind::NotFound => Ok(CosignWindow::fresh(now_ms)),
                Err(e) => Err(format!("read cosign state failed: {e}")),
            }
        } else {
            let mut w = self.window.lock().map_err(|_| "window mutex poisoned")?;
            w.reset_if_expired(now_ms);
            Ok(w.clone())
        }
    }

    fn save_window_locked(&self, w: &CosignWindow) -> Result<(), String> {
        if let Some(ref sp) = self.state_path {
            let bytes = serde_json::to_vec(w.to_json().as_object().unwrap())
                .map_err(|e| format!("serialize cosign state: {e}"))?;
            durable_write(sp, &bytes)?;
        }
        if let Ok(mut mem) = self.window.lock() {
            *mem = w.clone();
        }
        Ok(())
    }

    fn new_tag() -> Result<String, (u16, &'static str)> {
        let mut raw = [0u8; 16];
        getrandom::fill(&mut raw).map_err(|_| (503, "entropy unavailable"))?;
        Ok(hex_encode(&raw))
    }

    /// Atomically reserve sponsor rate, hourly lamport spend, live sponsor balance,
    /// unconfirmed source-ATA token balance (`W1`/`R1`), and `(lane_id, expected_leaf_index)` (`F2`)
    /// before signing or simulating. State is persisted durably under an advisory file lock before
    /// the lock is released, so restarts and concurrent replicas sharing a sponsor key cannot
    /// exceed the cap or double-sign racing deposits for the same lane leaf slot.
    /// On drop without `commit(...)`, the reservation is rolled back automatically.
    #[allow(clippy::too_many_arguments)]
    pub fn reserve(
        &self,
        rpc_url: &str,
        sponsor_pk: Pubkey,
        source_ata: Pubkey,
        lane_id: u8,
        expected_leaf_index: u64,
        source_balance_raw: u64,
        required_raw: u64,
        max_tx_cost: u64,
    ) -> Result<CosignReservation<'_>, (u16, &'static str)> {
        let _guard = self.gate.lock().map_err(|_| (503, "busy"))?;
        let _flock = self
            .acquire_file_lock()
            .map_err(|_| (503, "cosign state lock unavailable"))?;

        let now_ms = unix_time_ms();
        let ttl_ms = PENDING_SOURCE_TTL.as_millis() as u64;
        let ata_key = source_ata.to_string();
        let mut w = self
            .load_window_locked(now_ms)
            .map_err(|_| (503, "cosign state unavailable"))?;

        // Snapshot any previously committed signatures for this source_ata or (lane, leaf) slot to release finalised/failed ones.
        let mut pending_sigs: Vec<String> = Vec::new();
        if let Some(entries) = w.pending_sources.get_mut(&ata_key) {
            entries.retain(|e| now_ms.saturating_sub(e.reserved_at_ms) < ttl_ms);
            pending_sigs.extend(entries.iter().filter_map(|e| e.tx_sig.clone()));
        }
        w.pending_lane_leaves
            .retain(|_, slot| now_ms.saturating_sub(slot.reserved_at_ms) < ttl_ms);
        if let Some(slot) = w.pending_lane_leaves.get(&(lane_id, expected_leaf_index)) {
            if let Some(ref s) = slot.tx_sig {
                if !pending_sigs.contains(s) {
                    pending_sigs.push(s.clone());
                }
            }
        }
        let done_sigs: BTreeSet<String> = if !pending_sigs.is_empty() {
            let mut done = BTreeSet::new();
            if let Ok(st) = rpc_call(
                rpc_url,
                "getSignatureStatuses",
                json!([pending_sigs, {"searchTransactionHistory": true}]),
            ) {
                if let Some(vals) = st["value"].as_array() {
                    for (sig, row) in pending_sigs.iter().zip(vals.iter()) {
                        if !row.is_null() {
                            let failed = !row["err"].is_null();
                            let finalized = row["confirmationStatus"].as_str() == Some("finalized");
                            if failed || finalized {
                                done.insert(sig.clone());
                            }
                        }
                    }
                }
            }
            done
        } else {
            BTreeSet::new()
        };

        let bal = rpc_call(
            rpc_url,
            "getBalance",
            json!([sponsor_pk.to_string(), {"commitment": "confirmed"}]),
        )
        .ok()
        .and_then(|v| v["value"].as_u64())
        .ok_or((503, "sponsor balance unavailable"))?;

        self.apply_reserve_locked(
            &mut w,
            now_ms,
            ttl_ms,
            bal,
            &ata_key,
            lane_id,
            expected_leaf_index,
            source_balance_raw,
            required_raw,
            max_tx_cost,
            &done_sigs,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_reserve_locked(
        &self,
        w: &mut CosignWindow,
        now_ms: u64,
        ttl_ms: u64,
        bal: u64,
        ata_key: &str,
        lane_id: u8,
        expected_leaf_index: u64,
        source_balance_raw: u64,
        required_raw: u64,
        max_tx_cost: u64,
        done_sigs: &BTreeSet<String>,
    ) -> Result<CosignReservation<'_>, (u16, &'static str)> {
        if w.cosigns >= self.cosign_per_hour {
            return Err((429, "cosign rate limit"));
        }
        let start = *w.start_sponsor_total.get_or_insert(bal);
        let on_chain_spent = start.saturating_sub(bal);
        let effective_spent = on_chain_spent.max(w.committed_lamports);
        if effective_spent.saturating_add(max_tx_cost) > self.cosign_spend_lamports_per_hour {
            return Err((429, "sponsor spend limit"));
        }
        let unlanded_reserved = w.committed_lamports.saturating_sub(on_chain_spent);
        if bal < unlanded_reserved.saturating_add(max_tx_cost) {
            return Err((503, "insufficient sponsor balance"));
        }

        // Prune finalised/failed/expired source-ATA reservations and ensure enough unreserved tokens remain.
        let mut pending_raw = 0u64;
        if let Some(entries) = w.pending_sources.get_mut(ata_key) {
            entries.retain(|e| {
                if now_ms.saturating_sub(e.reserved_at_ms) >= ttl_ms {
                    return false;
                }
                if let Some(ref s) = e.tx_sig {
                    if done_sigs.contains(s) {
                        return false;
                    }
                }
                true
            });
            for e in entries.iter() {
                pending_raw = pending_raw.saturating_add(e.raw_amount);
            }
            if entries.is_empty() {
                w.pending_sources.remove(ata_key);
            }
        }
        if source_balance_raw.saturating_sub(pending_raw) < required_raw {
            return Err((429, "pending sponsored deposit consumes source token balance"));
        }

        // F2: Prune finalised/failed/expired (lane_id, expected_leaf_index) reservations,
        // and reject concurrent requests competing for the same lane leaf slot with HTTP 409.
        w.pending_lane_leaves.retain(|_, slot| {
            if now_ms.saturating_sub(slot.reserved_at_ms) >= ttl_ms {
                return false;
            }
            if let Some(ref s) = slot.tx_sig {
                if done_sigs.contains(s) {
                    return false;
                }
            }
            true
        });
        let leaf_key = (lane_id, expected_leaf_index);
        if w.pending_lane_leaves.contains_key(&leaf_key) {
            return Err((
                409,
                "lane leaf index already has a pending sponsored deposit; retry",
            ));
        }

        let tag = Self::new_tag()?;
        w.cosigns += 1;
        w.committed_lamports = w.committed_lamports.saturating_add(max_tx_cost);
        w.pending_sources
            .entry(ata_key.to_string())
            .or_default()
            .push(PendingSourceDeposit {
                tx_sig: None,
                raw_amount: required_raw,
                reserved_at_ms: now_ms,
                tag: tag.clone(),
            });
        w.pending_lane_leaves.insert(
            leaf_key,
            PendingLeafSlot {
                tx_sig: None,
                reserved_at_ms: now_ms,
                tag: tag.clone(),
            },
        );
        // R1/F2: Persist durably BEFORE releasing the cross-process lock or signing.
        self.save_window_locked(w)
            .map_err(|_| (503, "cosign state persist failed"))?;
        Ok(CosignReservation {
            limiter: self,
            cost: max_tx_cost,
            source_ata: ata_key.to_string(),
            lane_id,
            expected_leaf_index,
            tag,
            committed: false,
        })
    }

    /// Test helper exercising the exact reserve-then-commit logic (and persistence if configured) without RPC.
    pub fn reserve_for_test(
        &self,
        sponsor_bal: u64,
        source_ata: Pubkey,
        source_balance_raw: u64,
        required_raw: u64,
        max_tx_cost: u64,
    ) -> Result<CosignReservation<'_>, (u16, &'static str)> {
        self.reserve_with_lane_at_ms_for_test(
            sponsor_bal,
            source_ata,
            0,
            0,
            source_balance_raw,
            required_raw,
            max_tx_cost,
            unix_time_ms(),
            &BTreeSet::new(),
        )
    }

    /// Test helper exercising `(lane_id, expected_leaf_index)` reservation, expiry, and `done_sigs` pruning without RPC.
    #[allow(clippy::too_many_arguments)]
    pub fn reserve_with_lane_at_ms_for_test(
        &self,
        sponsor_bal: u64,
        source_ata: Pubkey,
        lane_id: u8,
        expected_leaf_index: u64,
        source_balance_raw: u64,
        required_raw: u64,
        max_tx_cost: u64,
        now_ms: u64,
        done_sigs: &BTreeSet<String>,
    ) -> Result<CosignReservation<'_>, (u16, &'static str)> {
        let _guard = self.gate.lock().map_err(|_| (503, "busy"))?;
        let _flock = self
            .acquire_file_lock()
            .map_err(|_| (503, "cosign state lock unavailable"))?;
        let ttl_ms = PENDING_SOURCE_TTL.as_millis() as u64;
        let ata_key = source_ata.to_string();
        let mut w = self
            .load_window_locked(now_ms)
            .map_err(|_| (503, "cosign state unavailable"))?;
        self.apply_reserve_locked(
            &mut w,
            now_ms,
            ttl_ms,
            sponsor_bal,
            &ata_key,
            lane_id,
            expected_leaf_index,
            source_balance_raw,
            required_raw,
            max_tx_cost,
            done_sigs,
        )
    }
}

#[derive(Clone)]
pub struct CosignConfig {
    pub rpc_url: String,
    pub sponsor: SigningKey,
    pub pool: Pubkey,
    pub mint: Pubkey,
    pub asset_id: u32,
    pub unit: u64,
    pub deposit_limits_mode: deposit_limits::DepositLimitsMode,
}

fn fetch_rpc_account_raw_service(
    rpc_url: &str,
    pk: &Pubkey,
    slice: Option<(usize, usize)>,
) -> Result<Option<deposit_limits::RpcAccountRaw>, String> {
    let mut opts = json!({"encoding": "base64", "commitment": "confirmed"});
    if let Some((off, len)) = slice {
        opts["dataSlice"] = json!({"offset": off, "length": len});
    }
    let v = rpc_call(rpc_url, "getAccountInfo", json!([pk.to_string(), opts]))?;
    let val = &v["value"];
    if val.is_null() {
        return Ok(None);
    }
    let owner = Pubkey::from_str(val["owner"].as_str().ok_or("account owner")?)
        .map_err(|e| e.to_string())?;
    let lamports = val["lamports"].as_u64().unwrap_or(0);
    let data = STANDARD
        .decode(val["data"][0].as_str().ok_or("account data")?)
        .map_err(|e| e.to_string())?;
    Ok(Some(deposit_limits::RpcAccountRaw {
        owner,
        data,
        lamports,
    }))
}

pub fn handle_cosign_deposit(
    stream: &mut TcpStream,
    cfg: &CosignConfig,
    limiter: &CosignLimiter,
    body: &[u8],
) {
    let req_v: Value = match serde_json::from_slice(body) {
        Ok(v) => v,
        Err(_) => {
            respond(stream, 400, "application/json", br#"{"error":"bad json"}"#);
            return;
        }
    };
    let Some(msg_hex) = req_v.get("message").and_then(Value::as_str) else {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"missing message"}"#,
        );
        return;
    };
    if msg_hex.len() > 8192 {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"message too large"}"#,
        );
        return;
    }
    let raw = match hex_decode(msg_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"bad message hex"}"#,
            );
            return;
        }
    };

    let sp_pk = pk_of(&cfg.sponsor);
    let master = pool_v1_pair_forest_master_address(&cfg.pool, &cfg.mint).0;
    let (limits_det, limits_acct) = match deposit_limits::detect_pool_deposit_limits(
        &cfg.pool,
        &master,
        cfg.deposit_limits_mode,
        |pk, slice| fetch_rpc_account_raw_service(&cfg.rpc_url, pk, slice),
    ) {
        Ok(v) => v,
        Err(why) => {
            let body = json!({"error": format!("pool deposit-limits detection failed: {why}")}).to_string();
            respond(stream, 503, "application/json", body.as_bytes());
            return;
        }
    };
    let policy = CosignPolicy {
        sponsor_pk: sp_pk,
        pool: cfg.pool,
        mint: cfg.mint,
        asset_id: cfg.asset_id,
        max_priority_lamports: MAX_SPONSOR_PRIORITY_LAMPORTS,
        include_deposit_limits: limits_det.supports_limits,
    };

    // Step 1: Strict v0 decode + instruction/program/AS2D/payload/CU-limit structural checks.
    let st = match validate_cosign_structural(&raw, &policy) {
        Ok(s) => s,
        Err(why) => {
            let body = json!({"error": why}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    };

    // Step 2: Read live lane and check exact SPL account list.
    let multi = match rpc_call(
        &cfg.rpc_url,
        "getMultipleAccounts",
        json!([[st.lane_pk.to_string()], {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(e) => {
            let body = json!({"error": format!("lane rpc failed: {e}")}).to_string();
            respond(stream, 503, "application/json", body.as_bytes());
            return;
        }
    };
    let lane_val = &multi["value"][0];
    if lane_val.is_null() || lane_val["owner"].as_str() != Some(&cfg.pool.to_string()) {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"deposit lane missing"}"#,
        );
        return;
    }
    let lane_raw = match lane_val["data"][0]
        .as_str()
        .and_then(|s| STANDARD.decode(s).ok())
    {
        Some(b) => b,
        None => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"lane data missing"}"#,
            );
            return;
        }
    };
    let lane_state = match PairForestLaneState24::decode(&lane_raw) {
        Ok(l) => l,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"lane decode failed"}"#,
            );
            return;
        }
    };

    let validated = match validate_cosign_against_lane(&st, &policy, lane_state.tree.next_leaf_index)
    {
        Ok(v) => v,
        Err(why) => {
            let body = json!({"error": why}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    };

    if limits_det.supports_limits {
        let vault_pk = pool_v1_vault_token_account_address(&cfg.pool, &master).0;
        let base_units = u64::from(validated.amount).saturating_mul(cfg.unit);
        if let Err(why) = deposit_limits::check_deposit_limits_before_send(
            &cfg.pool,
            &master,
            limits_acct.as_ref(),
            base_units,
            || {
                let vault = rpc_call(
                    &cfg.rpc_url,
                    "getAccountInfo",
                    json!([vault_pk.to_string(), {"encoding":"base64","commitment":"confirmed"}]),
                )?;
                let b64 = vault["value"]["data"][0]
                    .as_str()
                    .ok_or("pool SPL vault account data missing")?;
                let raw = STANDARD.decode(b64).map_err(|e| e.to_string())?;
                Ok(u64::from_le_bytes(
                    raw.get(64..72).ok_or("vault token data too short")?.try_into().unwrap(),
                ))
            },
        ) {
            let body = json!({"error": why}).to_string();
            respond(stream, 400, "application/json", body.as_bytes());
            return;
        }
    }

    // Step 3: Verify on-chain source SPL token account ownership, mint, state, and balance.
    let src_acct = match rpc_call(
        &cfg.rpc_url,
        "getAccountInfo",
        json!([validated.source_token_account.to_string(), {"encoding":"base64","commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(_) => {
            respond(
                stream,
                503,
                "application/json",
                br#"{"error":"source token rpc failed"}"#,
            );
            return;
        }
    };
    let src_val = &src_acct["value"];
    if src_val.is_null()
        || src_val["owner"].as_str() != Some(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string())
    {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"invalid source SPL token account"}"#,
        );
        return;
    }
    let src_raw = match src_val["data"][0]
        .as_str()
        .and_then(|s| STANDARD.decode(s).ok())
    {
        Some(b) if b.len() == 165 => b,
        _ => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"source token account layout invalid"}"#,
            );
            return;
        }
    };
    let token_mint = &src_raw[0..32];
    let token_owner = &src_raw[32..64];
    let token_amount = u64::from_le_bytes(src_raw[64..72].try_into().unwrap());
    let token_state = src_raw[108];
    let required_raw = u64::from(validated.amount).saturating_mul(cfg.unit);
    if token_mint != cfg.mint.as_ref()
        || token_owner != validated.user_authority.as_ref()
        || token_state != 1
        || token_amount < required_raw
    {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"source token account mint, owner, state, or balance mismatch"}"#,
        );
        return;
    }

    // Step 4: Require and verify the depositor's Ed25519 signature over the exact v0 message.
    let Some(user_sig_hex) = req_v.get("user_signature").and_then(Value::as_str) else {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"missing user_signature"}"#,
        );
        return;
    };
    let user_sig_bytes: [u8; 64] = match hex_decode_fixed(user_sig_hex) {
        Ok(b) => b,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"bad user_signature hex"}"#,
            );
            return;
        }
    };
    let user_vk = match VerifyingKey::from_bytes(&validated.user_authority.to_bytes()) {
        Ok(vk) => vk,
        Err(_) => {
            respond(
                stream,
                400,
                "application/json",
                br#"{"error":"invalid user pubkey"}"#,
            );
            return;
        }
    };
    let user_ed_sig = Ed25519Signature::from_bytes(&user_sig_bytes);
    if user_vk.verify_strict(&raw, &user_ed_sig).is_err() {
        respond(
            stream,
            400,
            "application/json",
            br#"{"error":"invalid user_signature"}"#,
        );
        return;
    }

    // Step 5: Atomically reserve sponsor rate, hourly lamport spend cap, and source-ATA balance (W1).
    let est_rent = if validated.is_genesis_or_rollover {
        rpc_call(
            &cfg.rpc_url,
            "getMinimumBalanceForRentExemption",
            json!([5184]),
        )
        .ok()
        .and_then(|v| v.as_u64())
        .unwrap_or(50_000_000)
    } else {
        0
    };
    let max_tx_cost = 10_000u64
        .saturating_add(validated.priority_lamports)
        .saturating_add(est_rent);
    let reservation = match limiter.reserve(
        &cfg.rpc_url,
        sp_pk,
        validated.source_token_account,
        validated.lane_id,
        validated.expected_leaf_index,
        token_amount,
        required_raw,
        max_tx_cost,
    ) {
        Ok(r) => r,
        Err((code, why)) => {
            let body = json!({"error": why}).to_string();
            respond(stream, code, "application/json", body.as_bytes());
            return;
        }
    };

    // Step 6: Sign and simulate the complete 2-signer transaction; reservation rolls back on drop if sim fails.
    let sp_sig = cfg.sponsor.sign(&raw).to_bytes();
    let mut wire = Vec::with_capacity(1 + 64 + 64 + raw.len());
    wire.push(2u8);
    wire.extend_from_slice(&sp_sig);
    wire.extend_from_slice(&user_sig_bytes);
    wire.extend_from_slice(&raw);
    let sim = match rpc_call(
        &cfg.rpc_url,
        "simulateTransaction",
        json!([STANDARD.encode(&wire), {"encoding":"base64","sigVerify":true,"commitment":"confirmed"}]),
    ) {
        Ok(v) => v,
        Err(e) => {
            let body = json!({"error": format!("cosign simulation rpc failed: {e}")}).to_string();
            respond(stream, 503, "application/json", body.as_bytes());
            return;
        }
    };
    if !sim["value"]["err"].is_null() {
        let body = json!({"error": "deposit simulation rejected", "sim_err": sim["value"]["err"]})
            .to_string();
        respond(stream, 400, "application/json", body.as_bytes());
        return;
    }

    if let Err((code, why)) = reservation.commit(encode_base58(&sp_sig)) {
        let body = json!({"error": why}).to_string();
        respond(stream, code, "application/json", body.as_bytes());
        return;
    }
    let resp = json!({
        "signature": hex_encode(&sp_sig),
        "pubkey": sp_pk.to_string(),
        "lane": validated.lane_id,
    })
    .to_string();
    respond(stream, 200, "application/json", resp.as_bytes());
}

// ============================================================================
// H1-H5 hardening integration (docs/v2-128/hardening)
// ============================================================================

pub use aspis_v2_hardening as hardening;

/// Validate an RPC endpoint with H1 rules (HTTPS required unless
/// `allow_loopback_http` is explicitly enabled for local validator tests).
/// Never includes the URL in the returned error message.
pub fn validate_service_rpc_url(
    raw: &str,
    allow_loopback_http: bool,
) -> Result<hardening::rpc_quorum::ValidatedRpcUrlV2, String> {
    hardening::rpc_quorum::ValidatedRpcUrlV2::parse(raw, allow_loopback_http)
        .map_err(|e| format!("rpc endpoint rejected: {e:?}"))
}

/// Call JSON-RPC after enforcing H1 endpoint scheme/host/query/userinfo policy.
pub fn rpc_call_validated(
    endpoint: &hardening::rpc_quorum::ValidatedRpcUrlV2,
    method: &str,
    params: Value,
) -> Result<Value, String> {
    rpc_call(endpoint.as_str(), method, params)
}

/// Validate an optional H2 private Unix-domain signer socket path (`0600`, no symlinks).
#[cfg(unix)]
pub fn validate_service_signer_socket(path: &Path) -> Result<(), String> {
    hardening::unix_signer::validate_private_socket_v2(path)
        .map_err(|e| format!("unix signer socket rejected: {e:?}"))
}

// BEGIN account-facts (RELAYDEST.md; no logging in this region, guarded by a unit test)

/// Largest request body accepted by `POST /account-facts` (a JSON object with one address).
pub const FACTS_MAX_BODY_BYTES: usize = 256;
/// Default global admission rate for `POST /account-facts`, requests per minute.
pub const FACTS_PER_MINUTE_DEFAULT: u32 = 120;
/// Maximum concurrent `POST /account-facts` upstream reads.
pub const FACTS_MAX_CONCURRENT: usize = 4;
/// The wallet decides on `data_len == 0` (plain SOL account) and `data_len == 165` (token
/// account), so the relayer asks the RPC for at most 166 bytes and reports `min(actual, 166)`.
pub const FACTS_DATA_SLICE_BYTES: usize = 166;

/// Global fixed-window rate limiter and concurrency cap for the account-facts endpoint.
/// It stores two counters and a window start; it keeps no address, peer or request record.
pub struct FactsLimiter {
    per_minute: u32,
    window: Mutex<(u64, u32)>,
    in_flight: std::sync::atomic::AtomicUsize,
}

pub struct FactsGuard<'a>(&'a FactsLimiter);
impl Drop for FactsGuard<'_> {
    fn drop(&mut self) {
        self.0
            .in_flight
            .fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
    }
}

impl FactsLimiter {
    pub fn new(per_minute: u32) -> Self {
        Self {
            per_minute,
            window: Mutex::new((0, 0)),
            in_flight: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    /// Admit one request at `now_ms`, or return the HTTP status to answer with.
    pub fn admit(&self, now_ms: u64) -> Result<FactsGuard<'_>, u16> {
        {
            let mut w = self.window.lock().map_err(|_| 503u16)?;
            if now_ms.saturating_sub(w.0) >= 60_000 {
                *w = (now_ms, 0);
            }
            if w.1 >= self.per_minute {
                return Err(429);
            }
            w.1 += 1;
        }
        let n = self
            .in_flight
            .fetch_add(1, std::sync::atomic::Ordering::AcqRel);
        if n >= FACTS_MAX_CONCURRENT {
            self.in_flight
                .fetch_sub(1, std::sync::atomic::Ordering::AcqRel);
            return Err(429);
        }
        Ok(FactsGuard(self))
    }
}

/// Parse `{"address":"<base58 pubkey>"}`; any other shape is rejected.
pub fn parse_facts_request(body: &[u8]) -> Result<Pubkey, &'static str> {
    if body.len() > FACTS_MAX_BODY_BYTES {
        return Err("request too large");
    }
    let v: Value = serde_json::from_slice(body).map_err(|_| "bad json")?;
    let obj = v.as_object().ok_or("bad request")?;
    if obj.len() != 1 {
        return Err("bad request");
    }
    let s = obj.get("address").and_then(Value::as_str).ok_or("bad request")?;
    Pubkey::from_str(s).map_err(|_| "bad address")
}

/// RPC parameters for the single account read the endpoint performs.
pub fn facts_rpc_params(address: &Pubkey) -> Value {
    json!([address.to_string(), {
        "encoding": "base64",
        "commitment": "finalized",
        "dataSlice": {"offset": 0, "length": FACTS_DATA_SLICE_BYTES},
    }])
}

/// Build the response body from a `getAccountInfo` result (`{context, value}`) and the
/// rent-exempt minimum for a zero-length account. The response never contains the address.
pub fn account_facts_json(info: &Value, rent_exempt_min_0: u64) -> Result<Value, &'static str> {
    let slot = info["context"]["slot"].as_u64().unwrap_or(0);
    let val = &info["value"];
    let mut out = json!({
        "commitment": "finalized",
        "slot": slot,
        "exists": false,
        "lamports": 0u64,
        "owner": Value::Null,
        "executable": false,
        "data_len": 0usize,
        "token": Value::Null,
        "rent_exempt_min_0": rent_exempt_min_0,
    });
    if val.is_null() {
        return Ok(out);
    }
    let lamports = val["lamports"].as_u64().ok_or("bad upstream account")?;
    let owner = val["owner"].as_str().ok_or("bad upstream account")?;
    let executable = val["executable"].as_bool().unwrap_or(false);
    let raw = val["data"][0]
        .as_str()
        .and_then(|s| STANDARD.decode(s).ok())
        .ok_or("bad upstream account")?;
    if raw.len() > FACTS_DATA_SLICE_BYTES {
        return Err("bad upstream account");
    }
    out["exists"] = json!(true);
    out["lamports"] = json!(lamports);
    out["owner"] = json!(owner);
    out["executable"] = json!(executable);
    out["data_len"] = json!(raw.len());
    if owner == LEGACY_SPL_TOKEN_PROGRAM_ID.to_string() && raw.len() == 165 {
        let mint = Pubkey::new_from_array(raw[0..32].try_into().unwrap());
        out["token"] = json!({
            "mint": mint.to_string(),
            "amount": u64::from_le_bytes(raw[64..72].try_into().unwrap()),
            "state": raw[108],
            "is_native_flag": u32::from_le_bytes(raw[109..113].try_into().unwrap()),
        });
    }
    Ok(out)
}

/// Serve one account-facts request. `rpc` performs a JSON-RPC call (injected for tests).
/// Returns `(status, body)`. Error bodies carry a fixed message and never the address.
pub fn serve_account_facts(
    limiter: &FactsLimiter,
    now_ms: u64,
    body: &[u8],
    rpc: &dyn Fn(&str, Value) -> Result<Value, String>,
) -> (u16, Value) {
    let _guard = match limiter.admit(now_ms) {
        Ok(g) => g,
        Err(code) => return (code, json!({"error": "rate limited"})),
    };
    let address = match parse_facts_request(body) {
        Ok(a) => a,
        Err(e) => return (400, json!({"error": e})),
    };
    let unavailable = || (503u16, json!({"error": "upstream rpc unavailable"}));
    let Ok(info) = rpc("getAccountInfo", facts_rpc_params(&address)) else {
        return unavailable();
    };
    let Some(rent) = rpc("getMinimumBalanceForRentExemption", json!([0]))
        .ok()
        .and_then(|v| v.as_u64())
    else {
        return unavailable();
    };
    match account_facts_json(&info, rent) {
        Ok(v) => (200, v),
        Err(e) => (503, json!({"error": e})),
    }
}

// END account-facts

#[cfg(test)]
mod hardening_integration_tests {
    use super::*;
    use hardening::execution_journal::{ExecutionJournalV2, ExecutionPhaseV2};
    use hardening::note_store_v2::{
        open_note_v2, seal_note_v2, NoteAccessV2, NoteOpeningV2, NotePositionV2, NoteStoreCipherV2,
    };
    use hardening::rpc_quorum::{
        provider_set_digest_v2, request_binding_digest_v2, RelayerRpcEndpointV2, RequestIdSequenceV2,
    };
    use hardening::tls_ratelimit::{PerIpRateLimiterV2, RateLimitDenyV2};
    use std::net::IpAddr;

    #[test]
    fn h1_validates_https_and_rejects_plain_remote_http() {
        assert!(validate_service_rpc_url("https://rpc.example.invalid", false).is_ok());
        assert!(validate_service_rpc_url("http://rpc.example.invalid", true).is_err());
        assert!(validate_service_rpc_url("http://127.0.0.1:8899", false).is_err());
        assert!(validate_service_rpc_url("http://127.0.0.1:8899", true).is_ok());
        let pset = provider_set_digest_v2(&[[1u8; 32], [2u8; 32]]).unwrap();
        let mut seq = RequestIdSequenceV2::new(1);
        let id = seq.next_id().unwrap();
        assert_eq!(id, 1);
        let _ = request_binding_digest_v2(
            RelayerRpcEndpointV2::GetBlock,
            &[3u8; 32],
            &pset,
            id,
            Some(10),
            b"{}",
        );
    }

    #[test]
    fn h3_journal_blocks_finalized_failure_to_expiry() {
        let mut j = ExecutionJournalV2::empty();
        let nf = "00".repeat(40);
        j.append(nf.clone(), None, ExecutionPhaseV2::Simulated, [1u8; 32]).unwrap();
        j.append(nf.clone(), None, ExecutionPhaseV2::Signed, [2u8; 32]).unwrap();
        j.append(nf.clone(), Some("sig1".into()), ExecutionPhaseV2::Submitted, [3u8; 32]).unwrap();
        j.append(nf.clone(), Some("sig1".into()), ExecutionPhaseV2::FinalizedFailure, [4u8; 32]).unwrap();
        assert!(j.append(nf, Some("sig1".into()), ExecutionPhaseV2::ExpiredBeforeLand, [5u8; 32]).is_err());
    }

    #[test]
    fn h4_per_ip_limiter_enforces_quota() {
        let mut lim = PerIpRateLimiterV2::new(60, 1, 10, 16);
        let ip: IpAddr = "127.0.0.1".parse().unwrap();
        assert!(lim.check_and_record(ip, 1000).is_ok());
        assert_eq!(lim.check_and_record(ip, 1001), Err(RateLimitDenyV2::PerIpLimitExceeded));
    }

    #[test]
    fn h5_note_store_roundtrip_under_service_reexport() {
        let cipher = NoteStoreCipherV2::from_key_bytes([0x42; 32]).unwrap();
        let pos = NotePositionV2 {
            pool: [1u8; 32],
            master: [2u8; 32],
            lane_id: 0,
            leaf_index: 3,
            slot_index: 1,
            commitment: [0u8; 40],
        };
        let opening = NoteOpeningV2 {
            owner_key: [0u8; 40],
            salt: [0u8; 40],
            value: 77,
            asset_id: 0,
            second_occupied: true,
            nullifier_key: [0u8; 40],
        };
        let sealed = seal_note_v2(&cipher, &pos, NoteAccessV2::Spendable, &opening).unwrap();
        let opened = open_note_v2(&cipher, &pos, NoteAccessV2::Spendable, &sealed).unwrap();
        assert_eq!(opened.value, 77);
    }
}

#[cfg(test)]
mod account_facts_tests {
    use super::*;
    use std::cell::RefCell;

    const SYS: &str = "11111111111111111111111111111111";

    fn addr() -> Pubkey {
        Pubkey::new_from_array([7u8; 32])
    }
    fn body(a: &Pubkey) -> Vec<u8> {
        json!({"address": a.to_string()}).to_string().into_bytes()
    }
    fn info_for(owner: &str, lamports: u64, data: &[u8], exec: bool) -> Value {
        json!({"context": {"slot": 77}, "value": {
            "lamports": lamports, "owner": owner, "executable": exec, "rentEpoch": 0,
            "data": [STANDARD.encode(data), "base64"]}})
    }
    fn stub(info: Value) -> impl Fn(&str, Value) -> Result<Value, String> {
        move |m, _p| match m {
            "getAccountInfo" => Ok(info.clone()),
            "getMinimumBalanceForRentExemption" => Ok(json!(890_880u64)),
            _ => Err("unexpected method".into()),
        }
    }

    #[test]
    fn missing_account_reports_not_exists_and_rent_minimum() {
        let l = FactsLimiter::new(10);
        let (c, v) = serve_account_facts(&l, 1, &body(&addr()), &stub(json!({"context": {"slot": 5}, "value": null})));
        assert_eq!(c, 200);
        assert_eq!(v["exists"], false);
        assert_eq!(v["lamports"], 0);
        assert_eq!(v["rent_exempt_min_0"], 890_880);
        assert!(v["owner"].is_null() && v["token"].is_null());
    }

    #[test]
    fn plain_system_account_facts() {
        let l = FactsLimiter::new(10);
        let (c, v) = serve_account_facts(&l, 1, &body(&addr()), &stub(info_for(SYS, 2_000_000, &[], false)));
        assert_eq!(c, 200);
        assert_eq!((v["exists"].clone(), v["lamports"].clone(), v["data_len"].clone()), (json!(true), json!(2_000_000u64), json!(0)));
        assert_eq!(v["owner"], SYS);
        assert_eq!(v["executable"], false);
        assert_eq!(v["slot"], 77);
    }

    #[test]
    fn token_account_facts_and_ata_state() {
        let mint = Pubkey::new_from_array([9u8; 32]);
        let mut raw = vec![0u8; 165];
        raw[0..32].copy_from_slice(mint.as_ref());
        raw[64..72].copy_from_slice(&123_456u64.to_le_bytes());
        raw[108] = 1;
        let l = FactsLimiter::new(10);
        let (c, v) = serve_account_facts(
            &l, 1, &body(&addr()),
            &stub(info_for(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string(), 2_039_280, &raw, false)),
        );
        assert_eq!(c, 200);
        assert_eq!(v["data_len"], 165);
        assert_eq!(v["token"]["mint"], mint.to_string());
        assert_eq!(v["token"]["amount"], 123_456);
        assert_eq!(v["token"]["state"], 1);
        assert_eq!(v["token"]["is_native_flag"], 0);
        // A token-program account of another length reports no token block.
        let (_, v2) = serve_account_facts(
            &l, 2, &body(&addr()),
            &stub(info_for(&LEGACY_SPL_TOKEN_PROGRAM_ID.to_string(), 1, &raw[..82], false)),
        );
        assert_eq!(v2["data_len"], 82);
        assert!(v2["token"].is_null());
    }

    #[test]
    fn data_length_is_capped_at_the_slice() {
        // The RPC honours the 166-byte slice; a 166-byte reply means "166 or more".
        let l = FactsLimiter::new(10);
        let (c, v) = serve_account_facts(&l, 1, &body(&addr()), &stub(info_for(SYS, 5, &vec![1u8; 166], false)));
        assert_eq!((c, v["data_len"].clone()), (200, json!(166)));
        // An upstream that ignores the slice and returns more is refused.
        let (c, _) = serve_account_facts(&l, 2, &body(&addr()), &stub(info_for(SYS, 5, &vec![1u8; 167], false)));
        assert_eq!(c, 503);
    }

    #[test]
    fn upstream_request_is_one_sliced_finalized_read_of_the_address() {
        let seen: RefCell<Vec<(String, Value)>> = RefCell::new(vec![]);
        let rpc = |m: &str, p: Value| -> Result<Value, String> {
            seen.borrow_mut().push((m.to_string(), p));
            if m == "getAccountInfo" { Ok(json!({"context": {"slot": 1}, "value": null})) } else { Ok(json!(890_880u64)) }
        };
        let l = FactsLimiter::new(10);
        let a = addr();
        let (c, _) = serve_account_facts(&l, 1, &body(&a), &rpc);
        assert_eq!(c, 200);
        let s = seen.borrow();
        assert_eq!(s.len(), 2);
        assert_eq!(s[0].0, "getAccountInfo");
        assert_eq!(s[0].1[0], a.to_string());
        assert_eq!(s[0].1[1]["commitment"], "finalized");
        assert_eq!(s[0].1[1]["dataSlice"]["length"], FACTS_DATA_SLICE_BYTES);
        assert_eq!(s[1].0, "getMinimumBalanceForRentExemption");
    }

    #[test]
    fn rate_limit_window_and_concurrency_cap() {
        let l = FactsLimiter::new(3);
        let rpc = stub(json!({"context": {"slot": 1}, "value": null}));
        for i in 0..3 {
            assert_eq!(serve_account_facts(&l, 1_000 + i, &body(&addr()), &rpc).0, 200);
        }
        assert_eq!(serve_account_facts(&l, 1_010, &body(&addr()), &rpc).0, 429);
        assert_eq!(serve_account_facts(&l, 59_000, &body(&addr()), &rpc).0, 429);
        // A new window opens 60 s after the window start.
        assert_eq!(serve_account_facts(&l, 61_001, &body(&addr()), &rpc).0, 200);
        // Concurrency: four guards held, the fifth is refused, and a released guard frees a slot.
        let c = FactsLimiter::new(1000);
        let g: Vec<_> = (0..FACTS_MAX_CONCURRENT).map(|_| c.admit(1).unwrap()).collect();
        assert_eq!(c.admit(1).err(), Some(429));
        drop(g);
        assert!(c.admit(1).is_ok());
    }

    #[test]
    fn malformed_requests_are_rejected_without_an_upstream_call() {
        let calls = RefCell::new(0u32);
        let rpc = |_: &str, _: Value| -> Result<Value, String> { *calls.borrow_mut() += 1; Err("x".into()) };
        let l = FactsLimiter::new(1000);
        let a = addr().to_string();
        let cases: Vec<Vec<u8>> = vec![
            b"".to_vec(),
            b"not json".to_vec(),
            b"[]".to_vec(),
            br#"{"address":"nope"}"#.to_vec(),
            br#"{"address":5}"#.to_vec(),
            format!(r#"{{"address":"{a}","extra":1}}"#).into_bytes(),
            format!(r#"{{"addr":"{a}"}}"#).into_bytes(),
            vec![b' '; FACTS_MAX_BODY_BYTES + 1],
        ];
        for b in cases {
            assert_eq!(serve_account_facts(&l, 1, &b, &rpc).0, 400);
        }
        assert_eq!(*calls.borrow(), 0);
    }

    #[test]
    fn replies_and_errors_never_contain_the_address() {
        let a = addr();
        let l = FactsLimiter::new(1000);
        let leaky = |_: &str, _: Value| -> Result<Value, String> { Err(format!("RPC error for {a}")) };
        let (c, v) = serve_account_facts(&l, 1, &body(&a), &leaky);
        assert_eq!(c, 503);
        assert!(!v.to_string().contains(&a.to_string()));
        let (c, v) = serve_account_facts(&l, 2, &body(&a), &stub(info_for(SYS, 9, &[], false)));
        assert_eq!(c, 200);
        assert!(!v.to_string().contains(&a.to_string()));
    }

    #[test]
    fn account_facts_regions_contain_no_logging() {
        for (name, src) in [("lib.rs", include_str!("lib.rs")), ("relayer_v2.rs", include_str!("bin/relayer_v2.rs"))] {
            let b = src.find("// BEGIN account-facts").unwrap_or_else(|| panic!("{name}: begin marker"));
            let e = src.find("// END account-facts").unwrap_or_else(|| panic!("{name}: end marker"));
            // The test module itself is outside the markers; check the marked region only.
            let region = &src[b..e];
            for bad in ["println!", "eprintln!", "print!", "dbg!", "log::", "tracing::"] {
                assert!(!region.contains(bad), "{name}: account-facts region contains {bad}");
            }
        }
    }
}
