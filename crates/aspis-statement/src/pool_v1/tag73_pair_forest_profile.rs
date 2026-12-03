//! Shared bindings for the production-inactive eight-lane Pool Tag-73 profile.
//!
//! The release string commits the exact compiled terminal/masking inventories
//! as well as the ASQ8 -> ASF8 -> ASR8 transport.  Merely exposing these
//! constants does not activate a verifier or registry entry.

use aspis_core::HashFn;

use super::POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES;

pub const V7_POOL_PAIR_FOREST_TAG73_STATEMENT_DIGEST_DOMAIN: &[u8] =
    b"aspis/pool-v1/pair-forest8/asf8-statement-digest/v2";

pub const V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING_PREIMAGE: &[u8] =
    b"aspis:pool-v1:verifier-profile:tag73-pair-forest8-fee-v2:asq8-asf8-asr8-v2";
pub const V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING: [u8; 32] = [
    0x86, 0x07, 0x53, 0x1e, 0x7e, 0xfe, 0xcc, 0x66, 0x6d, 0x5a, 0x33, 0x1e, 0x9a, 0x88, 0x6c, 0xd7,
    0x72, 0xed, 0x85, 0xb7, 0x5b, 0x48, 0xf0, 0x9f, 0x3f, 0xe3, 0xb7, 0x23, 0xe4, 0x93, 0x68, 0xfb,
];

pub const V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING_PREIMAGE: &[u8] =
    b"aspis:v7:pool-v1-pair-forest8:tag73:26c1-3c2:b10:q16:digest208:cap203:work35-31-34:asq8-asf8-asr8:active-df394a5a8554d09c:schedule-480809b836778dc6:mask-e07edb1abe0dbb6e:fee-v2:release-v2";
pub const V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING: [u8; 32] = [
    0x38, 0xc3, 0x1e, 0xe0, 0xbe, 0x81, 0xe9, 0x54, 0xcb, 0xae, 0x93, 0xeb, 0xf6, 0x23, 0x03, 0xf6,
    0xe5, 0xde, 0x0d, 0x27, 0xcc, 0x47, 0x84, 0x16, 0xdb, 0xa5, 0xaa, 0xd8, 0x0b, 0xea, 0x36, 0xd4,
];

/// Exact transcript statement digest for the fixed-size canonical ASF8 wire.
/// The generic ASVQ digest is intentionally limited to 640-byte payloads and
/// therefore is not reused for this distinct 1,916-byte profile.
pub fn v7_pool_pair_forest_tag73_statement_digest_v1(
    statement: &[u8; POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES],
    hash: HashFn,
) -> [u8; 32] {
    let version = [1u8];
    let length = (POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as u32).to_le_bytes();
    hash(&[
        V7_POOL_PAIR_FOREST_TAG73_STATEMENT_DIGEST_DOMAIN,
        &version,
        &V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING,
        &V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING,
        &length,
        statement,
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    fn sha256(parts: &[&[u8]]) -> [u8; 32] {
        let mut hash = Sha256::new();
        for part in parts {
            hash.update(part);
        }
        hash.finalize().into()
    }

    #[test]
    fn bindings_are_exact_sha256_preimages() {
        assert_eq!(
            sha256(&[V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING_PREIMAGE]),
            V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING,
        );
        assert_eq!(
            sha256(&[V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING_PREIMAGE]),
            V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING,
        );
        let zero = [0u8; POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES];
        assert_eq!(
            v7_pool_pair_forest_tag73_statement_digest_v1(&zero, sha256),
            sha256(&[
                V7_POOL_PAIR_FOREST_TAG73_STATEMENT_DIGEST_DOMAIN,
                &[1],
                &V7_POOL_PAIR_FOREST_TAG73_PROFILE_BINDING,
                &V7_POOL_PAIR_FOREST_TAG73_RELEASE_BINDING,
                &(POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as u32).to_le_bytes(),
                &zero,
            ]),
        );
    }
}
