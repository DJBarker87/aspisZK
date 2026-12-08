//! Direct post-quantum payment address format (Owner Decision 2).
//!
//! # Layout
//! Raw binary payload before encoding (1,253 bytes):
//! - Byte `0`:        `version = 0x02` (v2 post-quantum X-Wing address)
//! - Bytes `1..33`:   `owner_key` (32-byte canonical M31[8] commitment key)
//! - Bytes `33..1249`: `xwing_pk` (1,216-byte X-Wing encapsulation key: `pk_M || pk_X`)
//! - Bytes `1249..1253`: 4-byte cryptographic checksum
//!   `SHA-256("aspis:pq-address:checksum:v2" || version || owner_key || xwing_pk)[0..4]`
//!
//! # Text Encoding (Mobile Copy-Paste + QR Code)
//! - Prefix: `"aspis1"` (human-readable prefix `"aspis"` + separator `'1'`,
//!   which never appears in the data alphabet).
//! - Data: MSB-first 5-bit Base32 over the 1,253 bytes using the unambiguous
//!   Bech32 character set `qpzry9x8gf2tvdw0s3jn54khce6mua7l` (excludes `1`, `b`,
//!   `i`, `o`).
//! - Total canonical length: **`2,011` ASCII alphanumeric characters**
//!   (`6 + ceil(1253 * 8 / 5) = 6 + 2005 = 2011`).
//! - Zero punctuation (`-`, `_`, `+`, `/`, `=`, `:`), so double-tap on iOS and
//!   Android selects the entire address cleanly without splitting at hyphens or
//!   triggers for URL/phone auto-linking.
//! - Case-insensitive decoding (survives mobile auto-capitalization) and
//!   whitespace-tolerant decoding (survives SMS/email line wrapping).
//! - For QR codes, [`PqAddress::encode_qr_uppercase`] outputs uppercase
//!   `ASPIS1...`, enabling ISO/IEC 18004 **QR Alphanumeric Mode** (5.5 bits/char),
//!   which fits in **QR Version 29-L** (133×133, max 2,132 chars) or
//!   **QR Version 34-M** (153×153, max 2,119 chars) — well under QR Version 40-L
//!   (4,296 chars).
//! - Unlike standard BIP-350 Bech32m (whose 30-bit BCH checksum only has
//!   guaranteed error-detection distance up to 89 characters), the 32-bit
//!   SHA-256 checksum maintains uniform $1 - 2^{-32}$ tamper/truncation detection
//!   at 2,011 characters.
//!
//! # Human Fingerprint
//! [`PqAddress::fingerprint`] returns 8 unambiguous uppercase alphanumeric
//! characters (`40` bits of `SHA-256("aspis:pq-address:fingerprint:v2" || version || owner_key || xwing_pk)`)
//! so humans can verify out-of-band that a pasted or scanned address was not
//! swapped. [`PqAddress::fingerprint_grouped`] formats it as `XXXX-XXXX`.

use aspis_core::field::P;
use sha2::{Digest as _, Sha256};

use crate::xwing::{XWingPublicKey, XWING_PUBLIC_KEY_BYTES};

/// Human-readable prefix + separator (`'1'` is excluded from the data alphabet).
pub const PQ_ADDRESS_PREFIX: &str = "aspis1";

/// Version byte for X-Wing (`X25519` + `ML-KEM-768`) direct addresses.
pub const PQ_ADDRESS_VERSION_V2: u8 = 0x02;

/// Owner key size in bytes (8 canonical M31 limbs, little-endian).
pub const PQ_ADDRESS_OWNER_KEY_BYTES: usize = 32;

/// Cryptographic checksum size in bytes (32 bits).
pub const PQ_ADDRESS_CHECKSUM_BYTES: usize = 4;

/// Raw binary size before Base32 encoding: `1 + 32 + 1216 + 4 = 1253` bytes.
pub const PQ_ADDRESS_RAW_BYTES: usize =
    1 + PQ_ADDRESS_OWNER_KEY_BYTES + XWING_PUBLIC_KEY_BYTES + PQ_ADDRESS_CHECKSUM_BYTES;

/// Number of Base32 data characters: `ceil(1253 * 8 / 5) = 2005`.
pub const PQ_ADDRESS_DATA_CHARS: usize = (PQ_ADDRESS_RAW_BYTES * 8).div_ceil(5);

/// Exact canonical encoded string length: `6 ("aspis1") + 2005 = 2011` characters.
pub const PQ_ADDRESS_ENCODED_CHARS: usize = PQ_ADDRESS_PREFIX.len() + PQ_ADDRESS_DATA_CHARS;

/// Exact human-readable fingerprint length in characters (40 bits = 8 Base32 chars).
pub const PQ_ADDRESS_FINGERPRINT_CHARS: usize = 8;

const CHECKSUM_DOMAIN_V2: &[u8] = b"aspis:pq-address:checksum:v2";
const FINGERPRINT_DOMAIN_V2: &[u8] = b"aspis:pq-address:fingerprint:v2";

/// Unambiguous 32-character Bech32 alphabet (excludes `1`, `b`, `i`, `o`).
const CHARSET_LOWER: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
const CHARSET_UPPER: &[u8; 32] = b"QPZRY9X8GF2TVDW0S3JN54KHCE6MUA7L";

/// Errors returned when constructing or decoding a [`PqAddress`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressError {
    /// Missing or wrong `"aspis1"` prefix.
    InvalidPrefix,
    /// Decoded string did not have exact length `PQ_ADDRESS_ENCODED_CHARS` (2,011).
    InvalidLength,
    /// Encountered a character outside the 32-character alphabet.
    InvalidCharacter,
    /// Non-zero trailing padding bit in the final 5-bit Base32 group.
    NonCanonicalPadding,
    /// 32-bit SHA-256 checksum did not match.
    ChecksumMismatch,
    /// Unsupported address version byte (expected `0x02`).
    UnsupportedVersion(u8),
    /// `owner_key` is not a canonical M31[8] digest (some limb `>= 2^31 - 1`).
    NonCanonicalOwnerKey,
    /// X-Wing public key failed FIPS 203 §7.2 encapsulation key validation.
    InvalidXWingPublicKey,
}

/// Complete direct post-quantum Aspis payment address (`version || owner_key || xwing_pk`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PqAddress {
    version: u8,
    owner_key: [u8; PQ_ADDRESS_OWNER_KEY_BYTES],
    xwing_pk: XWingPublicKey,
}

impl PqAddress {
    /// Construct a validated v2 PQ address from a canonical `owner_key` and
    /// validated `XWingPublicKey`.
    pub fn new(
        owner_key: [u8; PQ_ADDRESS_OWNER_KEY_BYTES],
        xwing_pk: XWingPublicKey,
    ) -> Result<Self, AddressError> {
        if !digest_bytes_are_canonical(&owner_key) {
            return Err(AddressError::NonCanonicalOwnerKey);
        }
        Ok(Self {
            version: PQ_ADDRESS_VERSION_V2,
            owner_key,
            xwing_pk,
        })
    }

    pub fn version(&self) -> u8 {
        self.version
    }

    pub fn owner_key(&self) -> &[u8; PQ_ADDRESS_OWNER_KEY_BYTES] {
        &self.owner_key
    }

    pub fn xwing_public_key(&self) -> &XWingPublicKey {
        &self.xwing_pk
    }

    /// Raw 1,253-byte payload including version byte and 4-byte SHA-256 checksum.
    pub fn to_raw_bytes(&self) -> [u8; PQ_ADDRESS_RAW_BYTES] {
        let mut raw = [0u8; PQ_ADDRESS_RAW_BYTES];
        raw[0] = self.version;
        raw[1..33].copy_from_slice(&self.owner_key);
        raw[33..33 + XWING_PUBLIC_KEY_BYTES].copy_from_slice(self.xwing_pk.as_bytes());
        let checksum = compute_checksum(self.version, &self.owner_key, self.xwing_pk.as_bytes());
        raw[PQ_ADDRESS_RAW_BYTES - PQ_ADDRESS_CHECKSUM_BYTES..].copy_from_slice(&checksum);
        raw
    }

    /// Encode to the canonical 2,011-character lowercase alphanumeric string
    /// (`aspis1...`) for copy-paste in chat apps, notes, and mobile browsers.
    pub fn encode(&self) -> String {
        let raw = self.to_raw_bytes();
        let mut out = String::with_capacity(PQ_ADDRESS_ENCODED_CHARS);
        out.push_str(PQ_ADDRESS_PREFIX);
        encode_base32_into(&raw, CHARSET_LOWER, &mut out);
        debug_assert_eq!(out.len(), PQ_ADDRESS_ENCODED_CHARS);
        out
    }

    /// Encode to the 2,011-character uppercase string (`ASPIS1...`) so QR code
    /// generators select ISO/IEC 18004 Alphanumeric Mode (5.5 bits/char).
    pub fn encode_qr_uppercase(&self) -> String {
        let raw = self.to_raw_bytes();
        let mut out = String::with_capacity(PQ_ADDRESS_ENCODED_CHARS);
        out.push_str("ASPIS1");
        encode_base32_into(&raw, CHARSET_UPPER, &mut out);
        debug_assert_eq!(out.len(), PQ_ADDRESS_ENCODED_CHARS);
        out
    }

    /// Decode a pasted or scanned address. Tolerates leading/trailing/wrapped
    /// ASCII whitespace and arbitrary ASCII casing, while strictly enforcing
    /// prefix, exact length, canonical Base32 padding, 32-bit SHA-256 checksum,
    /// version byte, canonical `owner_key`, and FIPS 203 §7.2 `xwing_pk`.
    pub fn decode(input: &str) -> Result<Self, AddressError> {
        let cleaned: String = input
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .map(|c| c.to_ascii_lowercase())
            .collect();

        if !cleaned.starts_with(PQ_ADDRESS_PREFIX) {
            return Err(AddressError::InvalidPrefix);
        }
        if cleaned.len() != PQ_ADDRESS_ENCODED_CHARS {
            return Err(AddressError::InvalidLength);
        }

        let data_part = &cleaned.as_bytes()[PQ_ADDRESS_PREFIX.len()..];
        let raw = decode_base32(data_part)?;

        let version = raw[0];
        if version != PQ_ADDRESS_VERSION_V2 {
            return Err(AddressError::UnsupportedVersion(version));
        }

        let mut owner_key = [0u8; PQ_ADDRESS_OWNER_KEY_BYTES];
        owner_key.copy_from_slice(&raw[1..33]);

        let mut pk_bytes = [0u8; XWING_PUBLIC_KEY_BYTES];
        pk_bytes.copy_from_slice(&raw[33..33 + XWING_PUBLIC_KEY_BYTES]);

        let expected_checksum = compute_checksum(version, &owner_key, &pk_bytes);
        if raw[PQ_ADDRESS_RAW_BYTES - PQ_ADDRESS_CHECKSUM_BYTES..] != expected_checksum {
            return Err(AddressError::ChecksumMismatch);
        }

        if !digest_bytes_are_canonical(&owner_key) {
            return Err(AddressError::NonCanonicalOwnerKey);
        }
        let xwing_pk =
            XWingPublicKey::from_bytes(pk_bytes).map_err(|_| AddressError::InvalidXWingPublicKey)?;

        Ok(Self {
            version,
            owner_key,
            xwing_pk,
        })
    }

    /// 8-character human-verifiable fingerprint (40 bits from domain-separated
    /// SHA-256, encoded in the unambiguous uppercase Bech32 alphabet).
    pub fn fingerprint(&self) -> String {
        let mut h = Sha256::new();
        h.update(FINGERPRINT_DOMAIN_V2);
        h.update([self.version]);
        h.update(self.owner_key);
        h.update(self.xwing_pk.as_bytes());
        let digest = h.finalize();

        let mut out = String::with_capacity(PQ_ADDRESS_FINGERPRINT_CHARS);
        encode_base32_into(&digest[..5], CHARSET_UPPER, &mut out);
        debug_assert_eq!(out.len(), PQ_ADDRESS_FINGERPRINT_CHARS);
        out
    }

    /// Human display form of the 8-character fingerprint: `"XXXX-XXXX"`.
    pub fn fingerprint_grouped(&self) -> String {
        let fp = self.fingerprint();
        format!("{}-{}", &fp[..4], &fp[4..])
    }
}

impl core::fmt::Debug for PqAddress {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "PqAddress(v{}, fp={})", self.version, self.fingerprint_grouped())
    }
}

fn compute_checksum(
    version: u8,
    owner_key: &[u8; PQ_ADDRESS_OWNER_KEY_BYTES],
    xwing_pk: &[u8; XWING_PUBLIC_KEY_BYTES],
) -> [u8; PQ_ADDRESS_CHECKSUM_BYTES] {
    let mut h = Sha256::new();
    h.update(CHECKSUM_DOMAIN_V2);
    h.update([version]);
    h.update(owner_key);
    h.update(xwing_pk);
    let digest = h.finalize();
    let mut out = [0u8; PQ_ADDRESS_CHECKSUM_BYTES];
    out.copy_from_slice(&digest[..PQ_ADDRESS_CHECKSUM_BYTES]);
    out
}

fn digest_bytes_are_canonical(bytes: &[u8; 32]) -> bool {
    bytes
        .chunks_exact(4)
        .all(|limb| u32::from_le_bytes(limb.try_into().unwrap()) < P)
}

fn encode_base32_into(bytes: &[u8], alphabet: &[u8; 32], out: &mut String) {
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for &b in bytes {
        acc = (acc << 8) | u32::from(b);
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            let idx = ((acc >> bits) & 0x1f) as usize;
            out.push(alphabet[idx] as char);
        }
    }
    if bits > 0 {
        let idx = ((acc << (5 - bits)) & 0x1f) as usize;
        out.push(alphabet[idx] as char);
    }
}

fn decode_base32_char(b: u8) -> Option<u8> {
    match b {
        b'q' => Some(0),
        b'p' => Some(1),
        b'z' => Some(2),
        b'r' => Some(3),
        b'y' => Some(4),
        b'9' => Some(5),
        b'x' => Some(6),
        b'8' => Some(7),
        b'g' => Some(8),
        b'f' => Some(9),
        b'2' => Some(10),
        b't' => Some(11),
        b'v' => Some(12),
        b'd' => Some(13),
        b'w' => Some(14),
        b'0' => Some(15),
        b's' => Some(16),
        b'3' => Some(17),
        b'j' => Some(18),
        b'n' => Some(19),
        b'5' => Some(20),
        b'4' => Some(21),
        b'k' => Some(22),
        b'h' => Some(23),
        b'c' => Some(24),
        b'e' => Some(25),
        b'6' => Some(26),
        b'm' => Some(27),
        b'u' => Some(28),
        b'a' => Some(29),
        b'7' => Some(30),
        b'l' => Some(31),
        _ => None,
    }
}

fn decode_base32(chars: &[u8]) -> Result<[u8; PQ_ADDRESS_RAW_BYTES], AddressError> {
    let mut out = [0u8; PQ_ADDRESS_RAW_BYTES];
    let mut out_idx = 0usize;
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;

    for &c in chars {
        let val = decode_base32_char(c).ok_or(AddressError::InvalidCharacter)?;
        acc = (acc << 5) | u32::from(val);
        bits += 5;
        if bits >= 8 {
            bits -= 8;
            if out_idx >= PQ_ADDRESS_RAW_BYTES {
                return Err(AddressError::InvalidLength);
            }
            out[out_idx] = ((acc >> bits) & 0xff) as u8;
            out_idx += 1;
        }
    }

    if out_idx != PQ_ADDRESS_RAW_BYTES {
        return Err(AddressError::InvalidLength);
    }
    // Any remaining low bits (1 bit for 1,253 bytes * 8 = 10,024 bits vs 2,005 * 5 = 10,025 bits)
    // MUST be zero for canonical encoding.
    let pad_mask = (1u32 << bits) - 1;
    if (acc & pad_mask) != 0 {
        return Err(AddressError::NonCanonicalPadding);
    }

    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::xwing::XWingDecapsulationKey;

    fn sample_owner_key(tag: u32) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[i * 4..(i + 1) * 4].copy_from_slice(&(tag + i as u32 + 1).to_le_bytes());
        }
        out
    }

    #[test]
    fn address_round_trip_and_mobile_paste_resilience() {
        let dk = XWingDecapsulationKey::from_seed([0x42; 32]);
        let addr = PqAddress::new(sample_owner_key(100), dk.public_key()).unwrap();

        let encoded = addr.encode();
        assert_eq!(encoded.len(), PQ_ADDRESS_ENCODED_CHARS);
        assert_eq!(encoded.len(), 2011);
        assert!(encoded.starts_with("aspis1"));
        assert!(encoded.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit()));

        // Direct decode
        assert_eq!(PqAddress::decode(&encoded).unwrap(), addr);

        // QR uppercase mode
        let qr = addr.encode_qr_uppercase();
        assert_eq!(qr.len(), 2011);
        assert!(qr.starts_with("ASPIS1"));
        assert!(qr.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit()));
        assert_eq!(PqAddress::decode(&qr).unwrap(), addr);

        // iOS auto-capitalization + chat line-wrapping + surrounding spaces
        let mut auto_cap = String::from("  Aspis1");
        let rest = &encoded[6..];
        for chunk in rest.as_bytes().chunks(64) {
            auto_cap.push_str(core::str::from_utf8(chunk).unwrap());
            auto_cap.push_str("\r\n");
        }
        auto_cap.push(' ');
        assert_eq!(PqAddress::decode(&auto_cap).unwrap(), addr);

        // 8-character human fingerprint
        let fp = addr.fingerprint();
        assert_eq!(fp.len(), 8);
        assert!(fp.bytes().all(|b| CHARSET_UPPER.contains(&b)));
        let grouped = addr.fingerprint_grouped();
        assert_eq!(grouped.len(), 9);
        assert_eq!(&grouped[4..5], "-");
    }

    #[test]
    fn address_detects_single_char_corruption_and_truncation() {
        let dk = XWingDecapsulationKey::from_seed([0x55; 32]);
        let addr = PqAddress::new(sample_owner_key(200), dk.public_key()).unwrap();
        let encoded = addr.encode();

        // Single character flip anywhere in the data part fails checksum or padding.
        for pos in [6, 7, 40, 500, 1500, 2005, 2009, 2010] {
            let mut mutated = encoded.clone().into_bytes();
            mutated[pos] = if mutated[pos] == b'q' { b'p' } else { b'q' };
            let mutated_str = String::from_utf8(mutated).unwrap();
            let err = PqAddress::decode(&mutated_str).unwrap_err();
            assert!(
                matches!(
                    err,
                    AddressError::ChecksumMismatch
                        | AddressError::NonCanonicalPadding
                        | AddressError::UnsupportedVersion(_)
                ),
                "unexpected error at pos {pos}: {err:?}"
            );
        }

        // Truncated by 1 char
        assert_eq!(
            PqAddress::decode(&encoded[..encoded.len() - 1]),
            Err(AddressError::InvalidLength)
        );
        // Wrong prefix
        let bad_prefix = format!("solana{}", &encoded[6..]);
        assert_eq!(PqAddress::decode(&bad_prefix), Err(AddressError::InvalidPrefix));
    }

    #[test]
    fn fingerprint_distinguishes_keys() {
        let dk1 = XWingDecapsulationKey::from_seed([0x01; 32]);
        let dk2 = XWingDecapsulationKey::from_seed([0x02; 32]);
        let a1 = PqAddress::new(sample_owner_key(1), dk1.public_key()).unwrap();
        let a2 = PqAddress::new(sample_owner_key(1), dk2.public_key()).unwrap();
        let a3 = PqAddress::new(sample_owner_key(2), dk1.public_key()).unwrap();

        assert_ne!(a1.fingerprint(), a2.fingerprint());
        assert_ne!(a1.fingerprint(), a3.fingerprint());
        assert_ne!(a2.fingerprint(), a3.fingerprint());
    }

    #[test]
    fn kit_addresses_canonical_and_fingerprints() {
        use crate::kdf::derive_pq_wallet_keys_from_solflare_signature;

        let vectors = [
            ([0xA1u8; 64], 0u32, "QR8C46ZE", "QR8C-46ZE"),
            ([0xB2u8; 64], 0u32, "PRUHQQ9U", "PRUH-QQ9U"),
            ([0xC3u8; 64], 1u32, "WYVMZ352", "WYVM-Z352"),
        ];
        for (sig, acct, expected_fp, expected_grouped) in vectors {
            let keys = derive_pq_wallet_keys_from_solflare_signature(&sig, acct);
            let addr = keys.address();
            let canonical = addr.encode();
            let upper = addr.encode_qr_uppercase();

            assert_eq!(canonical.len(), PQ_ADDRESS_ENCODED_CHARS);
            assert_eq!(addr.fingerprint(), expected_fp);
            assert_eq!(addr.fingerprint_grouped(), expected_grouped);
            assert_eq!(PqAddress::decode(&canonical).unwrap(), *addr);
            assert_eq!(PqAddress::decode(&upper).unwrap(), *addr);
            assert_eq!(PqAddress::decode(&upper).unwrap().encode(), canonical);
            assert_eq!(
                PqAddress::decode(&upper).unwrap().fingerprint_grouped(),
                expected_grouped
            );
        }
    }
}
