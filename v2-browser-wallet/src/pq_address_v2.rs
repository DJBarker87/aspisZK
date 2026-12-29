//! Direct post-quantum payment address format for Aspis V2 (width-24 owner keys).
//!
//! Layout before Base32 encoding (`1,261` bytes):
//! - Byte `0`:          `version = 0x03` (v2 width-24 post-quantum X-Wing address)
//! - Bytes `1..41`:     `owner_key` (40-byte canonical `M31[10]` width-24 owner key)
//! - Bytes `41..1257`:  `xwing_pk` (1,216-byte X-Wing encapsulation key, FIPS 203 validated)
//! - Bytes `1257..1261`: 4-byte checksum
//!   `SHA-256("aspis:pq-address:checksum:v2:w24" || version || owner_key || xwing_pk)[0..4]`
//!
//! Text encoding: prefix `"aspis1"` + `ceil(1261 * 8 / 5) = 2,018` Bech32 characters
//! (`2,024` characters total), case-insensitive and whitespace-tolerant on decode.
//! Human fingerprint: 8 uppercase Bech32 characters (`XXXX-XXXX`), 40 bits of
//! `SHA-256("aspis:pq-address:fingerprint:v2:w24" || version || owner_key || xwing_pk)`.

use crate::note_format_v2::DIGEST24_BYTES;
use aspis_pq_notes::{XWingPublicKey, XWING_PUBLIC_KEY_BYTES};
use aspis_statement::poseidon24::decode_digest24_canonical;
use serde_json::json;
use sha2::{Digest as _, Sha256};

pub const PQ_ADDRESS_V2_PREFIX: &str = "aspis1";
pub const PQ_ADDRESS_V2_VERSION: u8 = 0x04;
pub const PQ_ADDRESS_V2_CHECKSUM_BYTES: usize = 4;
pub const PQ_ADDRESS_V2_RAW_BYTES: usize =
    1 + DIGEST24_BYTES + XWING_PUBLIC_KEY_BYTES + PQ_ADDRESS_V2_CHECKSUM_BYTES; // 1261
pub const PQ_ADDRESS_V2_DATA_CHARS: usize = (PQ_ADDRESS_V2_RAW_BYTES * 8).div_ceil(5); // 2018
pub const PQ_ADDRESS_V2_ENCODED_CHARS: usize = PQ_ADDRESS_V2_PREFIX.len() + PQ_ADDRESS_V2_DATA_CHARS; // 2024

const CHECKSUM_DOMAIN: &[u8] = b"aspis:pq-address:checksum:v2:w24";
const FINGERPRINT_DOMAIN: &[u8] = b"aspis:pq-address:fingerprint:v2:w24";
const CHARSET_LOWER: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
const CHARSET_UPPER: &[u8; 32] = b"QPZRY9X8GF2TVDW0S3JN54KHCE6MUA7L";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressV2Error {
    InvalidPrefix,
    InvalidLength,
    InvalidCharacter,
    NonCanonicalPadding,
    ChecksumMismatch,
    UnsupportedVersion(u8),
    NonCanonicalOwnerKey,
    InvalidXWingPublicKey,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PqAddressV2 {
    version: u8,
    owner_key: [u8; DIGEST24_BYTES],
    xwing_pk: XWingPublicKey,
}

fn compute_checksum(version: u8, owner_key: &[u8; DIGEST24_BYTES], xwing_pk: &[u8]) -> [u8; 4] {
    let mut h = Sha256::new();
    h.update(CHECKSUM_DOMAIN);
    h.update([version]);
    h.update(owner_key);
    h.update(xwing_pk);
    let d = h.finalize();
    [d[0], d[1], d[2], d[3]]
}

fn encode_base32_into(raw: &[u8], alphabet: &[u8; 32], out: &mut String) {
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for &b in raw {
        acc = (acc << 8) | u32::from(b);
        bits += 8;
        while bits >= 5 {
            bits -= 5;
            out.push(alphabet[((acc >> bits) & 0x1f) as usize] as char);
        }
    }
    if bits > 0 {
        out.push(alphabet[((acc << (5 - bits)) & 0x1f) as usize] as char);
    }
}

fn decode_base32_exact<const N: usize>(chars: &[u8]) -> Result<[u8; N], AddressV2Error> {
    let mut out = [0u8; N];
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    let mut pos = 0usize;
    for &c in chars {
        let lower = c.to_ascii_lowercase();
        let val = CHARSET_LOWER
            .iter()
            .position(|&x| x == lower)
            .ok_or(AddressV2Error::InvalidCharacter)? as u32;
        acc = (acc << 5) | val;
        bits += 5;
        if bits >= 8 {
            bits -= 8;
            if pos >= N {
                return Err(AddressV2Error::InvalidLength);
            }
            out[pos] = ((acc >> bits) & 0xff) as u8;
            pos += 1;
        }
    }
    if pos != N {
        return Err(AddressV2Error::InvalidLength);
    }
    if bits >= 5 || (bits > 0 && (acc & ((1u32 << bits) - 1)) != 0) {
        return Err(AddressV2Error::NonCanonicalPadding);
    }
    Ok(out)
}

impl PqAddressV2 {
    pub fn new(
        owner_key: [u8; DIGEST24_BYTES],
        xwing_pk: XWingPublicKey,
    ) -> Result<Self, AddressV2Error> {
        if decode_digest24_canonical(&owner_key).is_err() {
            return Err(AddressV2Error::NonCanonicalOwnerKey);
        }
        Ok(Self {
            version: PQ_ADDRESS_V2_VERSION,
            owner_key,
            xwing_pk,
        })
    }

    pub fn version(&self) -> u8 {
        self.version
    }

    pub fn owner_key(&self) -> &[u8; DIGEST24_BYTES] {
        &self.owner_key
    }

    pub fn xwing_public_key(&self) -> &XWingPublicKey {
        &self.xwing_pk
    }

    pub fn to_raw_bytes(&self) -> [u8; PQ_ADDRESS_V2_RAW_BYTES] {
        let mut raw = [0u8; PQ_ADDRESS_V2_RAW_BYTES];
        raw[0] = self.version;
        raw[1..1 + DIGEST24_BYTES].copy_from_slice(&self.owner_key);
        raw[1 + DIGEST24_BYTES..1 + DIGEST24_BYTES + XWING_PUBLIC_KEY_BYTES]
            .copy_from_slice(self.xwing_pk.as_bytes());
        let cksum = compute_checksum(self.version, &self.owner_key, self.xwing_pk.as_bytes());
        raw[PQ_ADDRESS_V2_RAW_BYTES - PQ_ADDRESS_V2_CHECKSUM_BYTES..].copy_from_slice(&cksum);
        raw
    }

    pub fn encode(&self) -> String {
        let raw = self.to_raw_bytes();
        let mut out = String::with_capacity(PQ_ADDRESS_V2_ENCODED_CHARS);
        out.push_str(PQ_ADDRESS_V2_PREFIX);
        encode_base32_into(&raw, CHARSET_LOWER, &mut out);
        debug_assert_eq!(out.len(), PQ_ADDRESS_V2_ENCODED_CHARS);
        out
    }

    pub fn encode_qr_uppercase(&self) -> String {
        let raw = self.to_raw_bytes();
        let mut out = String::with_capacity(PQ_ADDRESS_V2_ENCODED_CHARS);
        out.push_str("ASPIS1");
        encode_base32_into(&raw, CHARSET_UPPER, &mut out);
        out
    }

    pub fn decode(input: &str) -> Result<Self, AddressV2Error> {
        let cleaned: Vec<u8> = input
            .bytes()
            .filter(|b| !b.is_ascii_whitespace())
            .collect();
        if cleaned.len() < PQ_ADDRESS_V2_PREFIX.len()
            || !cleaned[..PQ_ADDRESS_V2_PREFIX.len()].eq_ignore_ascii_case(PQ_ADDRESS_V2_PREFIX.as_bytes())
        {
            return Err(AddressV2Error::InvalidPrefix);
        }
        if cleaned.len() != PQ_ADDRESS_V2_ENCODED_CHARS {
            return Err(AddressV2Error::InvalidLength);
        }
        let raw: [u8; PQ_ADDRESS_V2_RAW_BYTES] =
            decode_base32_exact(&cleaned[PQ_ADDRESS_V2_PREFIX.len()..])?;
        let version = raw[0];
        let owner_key: [u8; DIGEST24_BYTES] = raw[1..1 + DIGEST24_BYTES].try_into().unwrap();
        let xwing_slice = &raw[1 + DIGEST24_BYTES..1 + DIGEST24_BYTES + XWING_PUBLIC_KEY_BYTES];
        let expected_cksum = compute_checksum(version, &owner_key, xwing_slice);
        if raw[PQ_ADDRESS_V2_RAW_BYTES - PQ_ADDRESS_V2_CHECKSUM_BYTES..] != expected_cksum {
            return Err(AddressV2Error::ChecksumMismatch);
        }
        if version != PQ_ADDRESS_V2_VERSION {
            return Err(AddressV2Error::UnsupportedVersion(version));
        }
        if decode_digest24_canonical(&owner_key).is_err() {
            return Err(AddressV2Error::NonCanonicalOwnerKey);
        }
        let xwing_pk =
            XWingPublicKey::from_slice(xwing_slice).map_err(|_| AddressV2Error::InvalidXWingPublicKey)?;
        Ok(Self {
            version,
            owner_key,
            xwing_pk,
        })
    }

    pub fn fingerprint(&self) -> String {
        let mut h = Sha256::new();
        h.update(FINGERPRINT_DOMAIN);
        h.update([self.version]);
        h.update(&self.owner_key);
        h.update(self.xwing_pk.as_bytes());
        let d = h.finalize();
        let mut out = String::with_capacity(8);
        encode_base32_into(&d[..5], CHARSET_UPPER, &mut out);
        out
    }

    pub fn fingerprint_grouped(&self) -> String {
        let fp = self.fingerprint();
        format!("{}-{}", &fp[..4], &fp[4..8])
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn error_code(err: AddressV2Error, input: &str) -> &'static str {
    match err {
        AddressV2Error::InvalidPrefix => {
            if input.trim().is_empty() {
                "empty"
            } else {
                "invalid_prefix"
            }
        }
        AddressV2Error::InvalidLength => {
            let cleaned_len = input.bytes().filter(|b| !b.is_ascii_whitespace()).count();
            if cleaned_len < PQ_ADDRESS_V2_ENCODED_CHARS {
                "truncated"
            } else if cleaned_len > PQ_ADDRESS_V2_ENCODED_CHARS {
                "too_long"
            } else {
                "invalid_length"
            }
        }
        AddressV2Error::InvalidCharacter => "invalid_character",
        AddressV2Error::NonCanonicalPadding => "non_canonical_padding",
        AddressV2Error::ChecksumMismatch => "checksum_mismatch",
        AddressV2Error::UnsupportedVersion(_) => "unsupported_version",
        AddressV2Error::NonCanonicalOwnerKey => "invalid_owner_key",
        AddressV2Error::InvalidXWingPublicKey => "invalid_xwing_key",
    }
}

pub fn inspect_pq_address_v2_json(text: &str) -> String {
    match PqAddressV2::decode(text) {
        Ok(addr) => json!({
            "ok": true,
            "canonical": addr.encode(),
            "version": addr.version(),
            "fingerprint": addr.fingerprint_grouped(),
            "fingerprint_raw": addr.fingerprint(),
            "owner": hex(addr.owner_key()),
            "xwing_public": hex(addr.xwing_public_key().as_bytes()),
        })
        .to_string(),
        Err(err) => json!({
            "ok": false,
            "code": error_code(err, text),
        })
        .to_string(),
    }
}

#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn pq_address_inspect(text: &str) -> String {
    inspect_pq_address_v2_json(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::note_format_v2::{derive_identity_key_24, owner_key_from_nullifier_key_24};
    use aspis_pq_notes::{derive_xwing_key_from_account_seed, AccountSeed};
    use aspis_statement::poseidon24::encode_digest24_canonical;
    use serde_json::Value;

    fn sample_address(byte: u8) -> PqAddressV2 {
        let seed = [byte; 32];
        let nk = derive_identity_key_24(&seed);
        let owner = encode_digest24_canonical(&owner_key_from_nullifier_key_24(&nk));
        let xwing = derive_xwing_key_from_account_seed(&AccountSeed::from_bytes(seed)).public_key();
        PqAddressV2::new(owner, xwing).unwrap()
    }

    fn encode_raw(raw: &[u8; PQ_ADDRESS_V2_RAW_BYTES]) -> String {
        let mut out = String::from(PQ_ADDRESS_V2_PREFIX);
        encode_base32_into(raw, CHARSET_LOWER, &mut out);
        out
    }

    fn recompute_cksum(raw: &mut [u8; PQ_ADDRESS_V2_RAW_BYTES]) {
        let owner: [u8; DIGEST24_BYTES] = raw[1..1 + DIGEST24_BYTES].try_into().unwrap();
        let xwing = &raw[1 + DIGEST24_BYTES..1 + DIGEST24_BYTES + XWING_PUBLIC_KEY_BYTES];
        let cksum = compute_checksum(raw[0], &owner, xwing);
        raw[PQ_ADDRESS_V2_RAW_BYTES - 4..].copy_from_slice(&cksum);
    }

    #[test]
    fn roundtrip_and_inspect_all_errors() {
        let addr = sample_address(0xA1);
        let canonical = addr.encode();
        let upper = addr.encode_qr_uppercase();
        let wrapped = format!("  {}\n\t{} ", &upper[..600], &upper[600..]);
        for s in [&canonical, &upper, &wrapped] {
            let v: Value = serde_json::from_str(&inspect_pq_address_v2_json(s)).unwrap();
            assert_eq!(v["ok"], true);
            assert_eq!(v["canonical"], canonical);
            assert_eq!(v["version"], 4);
        // PIN-7 (0x03) addresses must be rejected as unsupported_version.
        let mut raw_v3 = addr.to_raw_bytes();
        raw_v3[0] = 0x03;
        recompute_cksum(&mut raw_v3);
        assert!(matches!(PqAddressV2::decode(&encode_raw(&raw_v3)), Err(AddressV2Error::UnsupportedVersion(0x03))));
            assert_eq!(v["fingerprint"], addr.fingerprint_grouped());
            assert_eq!(v["owner"], hex(addr.owner_key()));
        }

        let code = |s: &str| -> String {
            let v: Value = serde_json::from_str(&inspect_pq_address_v2_json(s)).unwrap();
            assert_eq!(v["ok"], false);
            v["code"].as_str().unwrap().to_string()
        };

        assert_eq!(code(""), "empty");
        assert_eq!(code("solana123"), "invalid_prefix");
        assert_eq!(code(&canonical[..1000]), "truncated");
        assert_eq!(code(&format!("{canonical}q")), "too_long");

        // Invalid character
        let mut bad_char = canonical.clone().into_bytes();
        bad_char[20] = b'b';
        assert_eq!(code(&String::from_utf8(bad_char).unwrap()), "invalid_character");

        // Checksum mismatch
        let mut bad_cksum = canonical.clone().into_bytes();
        bad_cksum[500] = if bad_cksum[500] == b'q' { b'p' } else { b'q' };
        assert_eq!(code(&String::from_utf8(bad_cksum).unwrap()), "checksum_mismatch");

        // Non-canonical trailing padding bit (1261*8 = 10088 bits; 2018*5 = 10090 bits -> 2 trailing zero bits)
        let mut bad_pad = canonical.clone().into_bytes();
        let last = bad_pad.len() - 1;
        let idx = CHARSET_LOWER.iter().position(|&c| c == bad_pad[last]).unwrap();
        bad_pad[last] = CHARSET_LOWER[idx ^ 1];
        assert_eq!(code(&String::from_utf8(bad_pad).unwrap()), "non_canonical_padding");

        // Unsupported version
        let mut raw = addr.to_raw_bytes();
        raw[0] = 0x02;
        recompute_cksum(&mut raw);
        assert_eq!(code(&encode_raw(&raw)), "unsupported_version");

        // Non-canonical owner limb
        let mut raw = addr.to_raw_bytes();
        raw[1..5].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
        recompute_cksum(&mut raw);
        assert_eq!(code(&encode_raw(&raw)), "invalid_owner_key");

        // Invalid ML-KEM-768 coefficient
        let mut raw = addr.to_raw_bytes();
        raw[41] = 0x01;
        raw[42] = (raw[42] & 0xf0) | 0x0d; // 3329
        recompute_cksum(&mut raw);
        assert_eq!(code(&encode_raw(&raw)), "invalid_xwing_key");
    }
}
