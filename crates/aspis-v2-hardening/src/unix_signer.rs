//! H2: Bounded Unix-domain socket signer isolation for Aspis V2 relayer.
//!
//! Modelled on V1 `relayer_unix_signer.rs`. Keeps signing keypairs completely
//! out of the relayer process behind a private `0600` Unix socket with
//! domain-separated SHA-256 request/response framing.

use sha2::{Digest as _, Sha256};
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::fs::{FileTypeExt as _, PermissionsExt as _};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::Duration;
use subtle::ConstantTimeEq as _;

pub const REQUEST_MAGIC_V2: [u8; 4] = *b"ASH2";
pub const RESPONSE_MAGIC_V2: [u8; 4] = *b"ASR2";
pub const VERSION_V2: u8 = 2;
pub const CHECKSUM_BYTES_V2: usize = 32;
pub const MAX_UNSIGNED_MESSAGE_BYTES_V2: usize = 4096;
pub const MAX_SIGNED_TX_WIRE_BYTES_V2: usize = 4096;
pub const REQUEST_CHECKSUM_DOMAIN_V2: &[u8] =
    b"aspis:v2:external-relayer-signer-request:sha256:v1";
pub const RESPONSE_CHECKSUM_DOMAIN_V2: &[u8] =
    b"aspis:v2:external-relayer-signer-response:sha256:v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnixSignerErrorV2 {
    InvalidSocketPath,
    UnsafeSocketPath,
    InsecureSocketPermissions,
    InvalidTimeout,
    RequestTooLarge,
    ResponseTooLarge,
    InvalidResponse,
    WrongRequestDigest,
    ChecksumMismatch,
    Io(io::ErrorKind),
}

impl From<io::Error> for UnixSignerErrorV2 {
    fn from(e: io::Error) -> Self {
        Self::Io(e.kind())
    }
}

pub fn validate_private_socket_v2(path: &Path) -> Result<(), UnixSignerErrorV2> {
    if !path.is_absolute() || path.as_os_str().is_empty() {
        return Err(UnixSignerErrorV2::InvalidSocketPath);
    }
    let parent = path.parent().ok_or(UnixSignerErrorV2::InvalidSocketPath)?;
    let parent_meta = fs::symlink_metadata(parent)?;
    if parent_meta.file_type().is_symlink() || !parent_meta.is_dir() {
        return Err(UnixSignerErrorV2::UnsafeSocketPath);
    }
    if parent_meta.permissions().mode() & 0o022 != 0 {
        return Err(UnixSignerErrorV2::InsecureSocketPermissions);
    }
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.file_type().is_socket() {
        return Err(UnixSignerErrorV2::UnsafeSocketPath);
    }
    if meta.permissions().mode() & 0o077 != 0 {
        return Err(UnixSignerErrorV2::InsecureSocketPermissions);
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct SigningRequestV2<'a> {
    pub startup_receipt_digest: [u8; 32],
    pub simulation_binding_sha256: [u8; 32],
    pub nullifier_digest: [u8; 40],
    pub unsigned_message: &'a [u8],
}

pub fn encode_request_v2(
    req: &SigningRequestV2<'_>,
) -> Result<(Vec<u8>, [u8; 32]), UnixSignerErrorV2> {
    if req.unsigned_message.is_empty()
        || req.unsigned_message.len() > MAX_UNSIGNED_MESSAGE_BYTES_V2
    {
        return Err(UnixSignerErrorV2::RequestTooLarge);
    }
    // Frame: magic(4) | ver(1) | startup(32) | sim(32) | nullifier(40) | msg_len(4) | msg | checksum(32)
    let body_len = 4 + 1 + 32 + 32 + 40 + 4 + req.unsigned_message.len();
    let mut frame = Vec::with_capacity(body_len + CHECKSUM_BYTES_V2);
    frame.extend_from_slice(&REQUEST_MAGIC_V2);
    frame.push(VERSION_V2);
    frame.extend_from_slice(&req.startup_receipt_digest);
    frame.extend_from_slice(&req.simulation_binding_sha256);
    frame.extend_from_slice(&req.nullifier_digest);
    frame.extend_from_slice(&(req.unsigned_message.len() as u32).to_le_bytes());
    frame.extend_from_slice(req.unsigned_message);
    let mut h = Sha256::new();
    h.update(REQUEST_CHECKSUM_DOMAIN_V2);
    h.update(&frame);
    let digest: [u8; 32] = h.finalize().into();
    frame.extend_from_slice(&digest);
    Ok((frame, digest))
}

pub fn decode_request_v2(bytes: &[u8]) -> Result<([u8; 32], Vec<u8>), UnixSignerErrorV2> {
    let min_len = 4 + 1 + 32 + 32 + 40 + 4 + CHECKSUM_BYTES_V2;
    if bytes.len() < min_len {
        return Err(UnixSignerErrorV2::InvalidResponse);
    }
    let body = &bytes[..bytes.len() - CHECKSUM_BYTES_V2];
    let claimed = &bytes[bytes.len() - CHECKSUM_BYTES_V2..];
    if body[..4] != REQUEST_MAGIC_V2 || body[4] != VERSION_V2 {
        return Err(UnixSignerErrorV2::InvalidResponse);
    }
    let mut h = Sha256::new();
    h.update(REQUEST_CHECKSUM_DOMAIN_V2);
    h.update(body);
    let computed: [u8; 32] = h.finalize().into();
    if computed.ct_eq(claimed).unwrap_u8() != 1 {
        return Err(UnixSignerErrorV2::ChecksumMismatch);
    }
    let msg_len = u32::from_le_bytes(body[109..113].try_into().unwrap()) as usize;
    if msg_len == 0 || msg_len > MAX_UNSIGNED_MESSAGE_BYTES_V2 || 113 + msg_len != body.len() {
        return Err(UnixSignerErrorV2::RequestTooLarge);
    }
    Ok((computed, body[113..].to_vec()))
}

pub fn encode_response_v2(
    request_digest: [u8; 32],
    signed_tx_wire: &[u8],
) -> Result<Vec<u8>, UnixSignerErrorV2> {
    if signed_tx_wire.is_empty() || signed_tx_wire.len() > MAX_SIGNED_TX_WIRE_BYTES_V2 {
        return Err(UnixSignerErrorV2::ResponseTooLarge);
    }
    // Frame: magic(4) | ver(1) | req_digest(32) | wire_len(4) | wire | checksum(32)
    let mut frame = Vec::with_capacity(4 + 1 + 32 + 4 + signed_tx_wire.len() + CHECKSUM_BYTES_V2);
    frame.extend_from_slice(&RESPONSE_MAGIC_V2);
    frame.push(VERSION_V2);
    frame.extend_from_slice(&request_digest);
    frame.extend_from_slice(&(signed_tx_wire.len() as u32).to_le_bytes());
    frame.extend_from_slice(signed_tx_wire);
    let mut h = Sha256::new();
    h.update(RESPONSE_CHECKSUM_DOMAIN_V2);
    h.update(&frame);
    let sum: [u8; 32] = h.finalize().into();
    frame.extend_from_slice(&sum);
    Ok(frame)
}

pub fn decode_response_v2(
    bytes: &[u8],
    expected_request_digest: [u8; 32],
) -> Result<Vec<u8>, UnixSignerErrorV2> {
    let min_len = 4 + 1 + 32 + 4 + CHECKSUM_BYTES_V2;
    if bytes.len() < min_len {
        return Err(UnixSignerErrorV2::InvalidResponse);
    }
    let body = &bytes[..bytes.len() - CHECKSUM_BYTES_V2];
    let claimed = &bytes[bytes.len() - CHECKSUM_BYTES_V2..];
    if body[..4] != RESPONSE_MAGIC_V2 || body[4] != VERSION_V2 {
        return Err(UnixSignerErrorV2::InvalidResponse);
    }
    let mut h = Sha256::new();
    h.update(RESPONSE_CHECKSUM_DOMAIN_V2);
    h.update(body);
    let computed: [u8; 32] = h.finalize().into();
    if computed.ct_eq(claimed).unwrap_u8() != 1 {
        return Err(UnixSignerErrorV2::ChecksumMismatch);
    }
    if body[5..37].ct_eq(&expected_request_digest).unwrap_u8() != 1 {
        return Err(UnixSignerErrorV2::WrongRequestDigest);
    }
    let wire_len = u32::from_le_bytes(body[37..41].try_into().unwrap()) as usize;
    if wire_len == 0 || wire_len > MAX_SIGNED_TX_WIRE_BYTES_V2 || 41 + wire_len != body.len() {
        return Err(UnixSignerErrorV2::ResponseTooLarge);
    }
    Ok(body[41..].to_vec())
}

pub struct UnixSocketRelayerSignerV2 {
    socket_path: PathBuf,
    timeout: Duration,
}

impl UnixSocketRelayerSignerV2 {
    pub fn new(socket_path: &Path, timeout: Duration) -> Result<Self, UnixSignerErrorV2> {
        if timeout.is_zero() || timeout > Duration::from_secs(60) {
            return Err(UnixSignerErrorV2::InvalidTimeout);
        }
        validate_private_socket_v2(socket_path)?;
        Ok(Self {
            socket_path: socket_path.to_owned(),
            timeout,
        })
    }

    pub fn sign(&self, req: &SigningRequestV2<'_>) -> Result<Vec<u8>, UnixSignerErrorV2> {
        validate_private_socket_v2(&self.socket_path)?;
        let (frame, req_digest) = encode_request_v2(req)?;
        let mut stream = UnixStream::connect(&self.socket_path)?;
        stream.set_read_timeout(Some(self.timeout))?;
        stream.set_write_timeout(Some(self.timeout))?;
        stream.write_all(&frame)?;
        stream.shutdown(std::net::Shutdown::Write)?;
        let cap = 4 + 1 + 32 + 4 + MAX_SIGNED_TX_WIRE_BYTES_V2 + CHECKSUM_BYTES_V2 + 1;
        let mut resp = Vec::new();
        stream.take(cap as u64).read_to_end(&mut resp)?;
        if resp.len() >= cap {
            return Err(UnixSignerErrorV2::ResponseTooLarge);
        }
        decode_response_v2(&resp, req_digest)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::UnixListener;
    use std::thread;

    #[test]
    fn private_socket_round_trip_and_negative_checks() {
        let dir = PathBuf::from(format!("/tmp/aspis-v2-h2-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();

        let sock = dir.join("signer.sock");
        let listener = UnixListener::bind(&sock).unwrap();
        fs::set_permissions(&sock, fs::Permissions::from_mode(0o600)).unwrap();

        let server = thread::spawn(move || {
            let (mut s, _) = listener.accept().unwrap();
            let mut buf = Vec::new();
            s.read_to_end(&mut buf).unwrap();
            let (dig, msg) = decode_request_v2(&buf).unwrap();
            let mut signed = vec![0xAA; 64];
            signed.extend_from_slice(&msg);
            let resp = encode_response_v2(dig, &signed).unwrap();
            s.write_all(&resp).unwrap();
        });

        let client = UnixSocketRelayerSignerV2::new(&sock, Duration::from_secs(5)).unwrap();
        let out = client
            .sign(&SigningRequestV2 {
                startup_receipt_digest: [1u8; 32],
                simulation_binding_sha256: [2u8; 32],
                nullifier_digest: [3u8; 40],
                unsigned_message: b"txv1-message-bytes",
            })
            .unwrap();
        assert_eq!(&out[..4], &[0xAA; 4]);
        assert_eq!(&out[64..], b"txv1-message-bytes");
        server.join().unwrap();

        // Reject tampered checksum and wrong digest
        let (frame, dig) = encode_request_v2(&SigningRequestV2 {
            startup_receipt_digest: [1u8; 32],
            simulation_binding_sha256: [2u8; 32],
            nullifier_digest: [3u8; 40],
            unsigned_message: b"hello",
        })
        .unwrap();
        let mut bad_frame = frame.clone();
        *bad_frame.last_mut().unwrap() ^= 1;
        assert_eq!(decode_request_v2(&bad_frame).unwrap_err(), UnixSignerErrorV2::ChecksumMismatch);

        let resp = encode_response_v2(dig, b"signed").unwrap();
        assert_eq!(decode_response_v2(&resp, [0xFF; 32]).unwrap_err(), UnixSignerErrorV2::WrongRequestDigest);

        // Reject insecure permissions (0o644)
        fs::set_permissions(&sock, fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(
            validate_private_socket_v2(&sock).unwrap_err(),
            UnixSignerErrorV2::InsecureSocketPermissions
        );

        // Reject symlink
        let sym = dir.join("sym.sock");
        std::os::unix::fs::symlink(&sock, &sym).unwrap();
        assert_eq!(
            validate_private_socket_v2(&sym).unwrap_err(),
            UnixSignerErrorV2::UnsafeSocketPath
        );

        // Reject group-writable parent directory
        fs::set_permissions(&sock, fs::Permissions::from_mode(0o600)).unwrap();
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o770)).unwrap();
        assert_eq!(
            validate_private_socket_v2(&sock).unwrap_err(),
            UnixSignerErrorV2::InsecureSocketPermissions
        );

        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
        let _ = fs::remove_dir_all(&dir);
    }
}
