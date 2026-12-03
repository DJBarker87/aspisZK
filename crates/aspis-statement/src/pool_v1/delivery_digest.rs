//! Delivery digest binding the exact encrypted-note carrier bytes into the statement.
//!
//! The statement's `delivery_digest` is `HASH(DOMAIN || ciphertexts)`, where `ciphertexts`
//! is exactly the byte range of the ASC8 carrier payload that holds the ciphertexts:
//! recipient ciphertext then change ciphertext for a private transfer (carrier bytes
//! 208..496), and the change ciphertext alone for a withdrawal (carrier bytes 352..496).
//! The digest is always present; there is no canonical-zero case.
use aspis_core::HashFn;

/// Domain tag absorbed first.
pub const POOL_V1_DELIVERY_DIGEST_DOMAIN: &[u8] = b"aspis-delivery-digest-v1";
/// Encrypted note payload length (one ciphertext).
pub const POOL_V1_DELIVERY_CIPHERTEXT_BYTES: usize = 144;
/// ASC8 carrier payload length, magic, version and the transition-kind byte offset.
pub const POOL_V1_DELIVERY_CARRIER_BYTES: usize = 496;
pub const POOL_V1_DELIVERY_CARRIER_MAGIC: [u8; 4] = *b"ASC8";
pub const POOL_V1_DELIVERY_CARRIER_VERSION: u8 = 1;
pub const POOL_V1_DELIVERY_CARRIER_KIND_OFFSET: usize = 5;
/// Carrier byte ranges covered by the digest.
pub const POOL_V1_DELIVERY_TRANSFER_RANGE_START: usize = 208;
pub const POOL_V1_DELIVERY_WITHDRAWAL_RANGE_START: usize = 352;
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
}
