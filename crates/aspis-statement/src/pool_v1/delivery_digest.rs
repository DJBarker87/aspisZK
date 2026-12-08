//! Delivery digest binding the exact encrypted-note carrier bytes into the statement.
//!
//! The statement's `delivery_digest` is `HASH(DOMAIN || ciphertexts)`, where `ciphertexts`
//! is exactly the byte range of the ASC8 carrier payload that holds the ciphertexts:
//! - v2 carrier (active Pool v2): `carrier[208..len]` for both private transfer
//!   (recipient ciphertext then change ciphertext, canonical length `1,576 B` under
//!   `scheme_id = 0x02`) and withdrawal (change ciphertext alone, canonical length
//!   `344 B`, eliminating the empty 144-byte withdrawal slot).
//! - v1 carrier (legacy read-only reference): `carrier[208..496]` for private transfer
//!   and `carrier[352..496]` for withdrawal.
//! The digest is always present; there is no canonical-zero case.
use aspis_core::HashFn;

/// Domain tag absorbed first.
pub const POOL_V1_DELIVERY_DIGEST_DOMAIN: &[u8] = b"aspis-delivery-digest-v1";
/// Legacy v1 encrypted note payload length (one ciphertext, read-only reference).
pub const POOL_V1_DELIVERY_CIPHERTEXT_BYTES: usize = 144;
/// Legacy v1 ASC8 carrier payload length, magic, version and transition-kind byte offset.
pub const POOL_V1_DELIVERY_CARRIER_BYTES: usize = 496;
pub const POOL_V1_DELIVERY_CARRIER_MAGIC: [u8; 4] = *b"ASC8";
pub const POOL_V1_DELIVERY_CARRIER_VERSION: u8 = 1;
pub const POOL_V1_DELIVERY_CARRIER_KIND_OFFSET: usize = 5;
/// Legacy v1 carrier byte ranges covered by the digest (read-only reference).
pub const POOL_V1_DELIVERY_TRANSFER_RANGE_START: usize = 208;
pub const POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START: usize = 352;
/// Active v2 ASC8 carrier constants (PQ notes, Owner Decisions of 6 December 2026).
/// `presence_mask` stays at byte 6; `scheme_id` lives at byte 12 (bytes 13..16 reserved zero).
pub const POOL_V2_DELIVERY_CARRIER_VERSION: u8 = 2;
pub const POOL_V2_DELIVERY_CARRIER_HEADER_BYTES: usize = 208;
pub const POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET: usize = 12;
pub const POOL_V2_DELIVERY_CARRIER_SCHEME_XWING_V2: u8 = 0x02;
pub const POOL_V2_DELIVERY_CARRIER_MIN_BYTES: usize = 320;
pub const POOL_V2_DELIVERY_CARRIER_MAX_BYTES: usize = 2700;
pub const POOL_V2_DELIVERY_RANGE_START: usize = 208;
/// Canonical v2 (`scheme_id = 0x02`) ciphertext and carrier lengths.
pub const POOL_V2_DELIVERY_RECIPIENT_CIPHERTEXT_BYTES: usize = 1232;
pub const POOL_V2_DELIVERY_CHANGE_CIPHERTEXT_BYTES: usize = 136;
pub const POOL_V2_DELIVERY_TRANSFER_CARRIER_BYTES: usize =
    POOL_V2_DELIVERY_CARRIER_HEADER_BYTES
        + POOL_V2_DELIVERY_RECIPIENT_CIPHERTEXT_BYTES
        + POOL_V2_DELIVERY_CHANGE_CIPHERTEXT_BYTES;
pub const POOL_V2_DELIVERY_WITHDRAWAL_CARRIER_BYTES: usize =
    POOL_V2_DELIVERY_CARRIER_HEADER_BYTES + POOL_V2_DELIVERY_CHANGE_CIPHERTEXT_BYTES;
/// Immutable SPL Noop program id (`noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV`).
pub const POOL_V1_DELIVERY_CARRIER_PROGRAM: [u8; 32] = [
    11, 188, 15, 192, 187, 71, 202, 47, 116, 196, 17, 46, 148, 171, 19, 207, 163, 198, 52, 229,
    220, 23, 234, 203, 3, 205, 26, 35, 205, 126, 120, 124,
];

/// `HASH(DOMAIN || ciphertexts)`.
pub fn pool_v1_delivery_digest_v1(hash: HashFn, ciphertexts: &[u8]) -> [u8; 32] {
    hash(&[POOL_V1_DELIVERY_DIGEST_DOMAIN, ciphertexts])
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};
    fn sha256(parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
    #[test]
    fn digest_is_domain_then_ciphertexts() {
        let bytes = [7u8; 288];
        let mut preimage = POOL_V1_DELIVERY_DIGEST_DOMAIN.to_vec();
        preimage.extend_from_slice(&bytes);
        assert_eq!(pool_v1_delivery_digest_v1(sha256, &bytes), sha256(&[&preimage]));
        assert_eq!(POOL_V1_DELIVERY_DIGEST_DOMAIN, b"aspis-delivery-digest-v1");
        assert_ne!(pool_v1_delivery_digest_v1(sha256, &bytes), pool_v1_delivery_digest_v1(sha256, &bytes[..144]));
        assert_eq!(POOL_V1_DELIVERY_TRANSFER_RANGE_START + 2 * POOL_V1_DELIVERY_CIPHERTEXT_BYTES, POOL_V1_DELIVERY_CARRIER_BYTES);
        assert_eq!(POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START + POOL_V1_DELIVERY_CIPHERTEXT_BYTES, POOL_V1_DELIVERY_CARRIER_BYTES);
    }

    #[test]
    fn v2_carrier_bounds_cover_canonical_pq_sizes() {
        assert_eq!(POOL_V2_DELIVERY_CARRIER_VERSION, 2);
        assert_eq!(POOL_V2_DELIVERY_CARRIER_SCHEME_OFFSET, 12);
        assert_eq!(POOL_V2_DELIVERY_CARRIER_SCHEME_XWING_V2, 0x02);
        assert_eq!(POOL_V2_DELIVERY_RANGE_START, 208);
        assert_eq!(POOL_V2_DELIVERY_CARRIER_HEADER_BYTES, 208);
        assert_eq!(POOL_V2_DELIVERY_WITHDRAWAL_CARRIER_BYTES, 344);
        assert_eq!(POOL_V2_DELIVERY_TRANSFER_CARRIER_BYTES, 1576);
        assert!(POOL_V2_DELIVERY_CARRIER_MIN_BYTES > POOL_V2_DELIVERY_RANGE_START);
        assert!(POOL_V2_DELIVERY_CARRIER_MIN_BYTES <= POOL_V2_DELIVERY_WITHDRAWAL_CARRIER_BYTES);
        assert!(POOL_V2_DELIVERY_TRANSFER_CARRIER_BYTES <= POOL_V2_DELIVERY_CARRIER_MAX_BYTES);
        let transfer_ct = [0x5au8; POOL_V2_DELIVERY_RECIPIENT_CIPHERTEXT_BYTES + POOL_V2_DELIVERY_CHANGE_CIPHERTEXT_BYTES];
        let withdrawal_ct = [0x5au8; POOL_V2_DELIVERY_CHANGE_CIPHERTEXT_BYTES];
        assert_ne!(
            pool_v1_delivery_digest_v1(sha256, &transfer_ct),
            pool_v1_delivery_digest_v1(sha256, &withdrawal_ct)
        );
    }
}
