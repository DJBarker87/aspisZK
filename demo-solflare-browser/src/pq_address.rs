//! Single-source-of-truth Aspis v2 PQ address inspection for the browser page.
//!
//! Calls `aspis_pq_notes::PqAddress::decode`, `PqAddress::encode`, and
//! `PqAddress::fingerprint` / `PqAddress::fingerprint_grouped` directly via the
//! `aspis_wallet::pq_notes` re-export, with no second copy of any validation or
//! fingerprint rule.

use crate::local_payment::hex;
use aspis_wallet::pq_notes::{AddressError, PqAddress, PQ_ADDRESS_ENCODED_CHARS};
use serde_json::json;

/// Map an `AddressError` returned by `PqAddress::decode` to a stable error code.
fn error_code(err: AddressError, input: &str) -> &'static str {
    match err {
        AddressError::InvalidPrefix => {
            if input.trim().is_empty() {
                "empty"
            } else {
                "invalid_prefix"
            }
        }
        AddressError::InvalidLength => {
            let cleaned_len: usize = input
                .chars()
                .filter(|c| !c.is_ascii_whitespace())
                .map(char::len_utf8)
                .sum();
            if cleaned_len < PQ_ADDRESS_ENCODED_CHARS {
                "truncated"
            } else if cleaned_len > PQ_ADDRESS_ENCODED_CHARS {
                "too_long"
            } else {
                "invalid_length"
            }
        }
        AddressError::InvalidCharacter => "invalid_character",
        AddressError::NonCanonicalPadding => "non_canonical_padding",
        AddressError::ChecksumMismatch => "checksum_mismatch",
        AddressError::UnsupportedVersion(_) => "unsupported_version",
        AddressError::NonCanonicalOwnerKey => "invalid_owner_key",
        AddressError::InvalidXWingPublicKey => "invalid_xwing_key",
    }
}

/// Inspect an Aspis v2 direct payment address using `aspis_pq_notes::PqAddress::decode`
/// and `PqAddress::fingerprint_grouped` / `PqAddress::fingerprint`.
///
/// Returns JSON:
/// - success: `{"ok":true,"canonical":"aspis1...","version":2,"fingerprint":"XXXX-XXXX","fingerprint_raw":"XXXXXXXX","owner":"<64 hex>","xwing_public":"<2432 hex>"}`
/// - error:   `{"ok":false,"code":"<error_code>"}`
pub fn inspect_pq_address_json(text: &str) -> String {
    match PqAddress::decode(text) {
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

/// Single WASM export used by the page to validate, canonicalise, and fingerprint
/// an Aspis PQ address via `aspis_pq_notes::PqAddress::decode`.
#[cfg(target_arch = "wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn pq_address_inspect(text: &str) -> String {
    inspect_pq_address_json(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_wallet::pq_notes::{
        derive_pq_wallet_keys_from_solflare_signature, PQ_ADDRESS_RAW_BYTES,
    };
    use serde_json::Value;

    const CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";

    fn encode_raw_for_test(raw: &[u8; PQ_ADDRESS_RAW_BYTES]) -> String {
        let mut out = String::from("aspis1");
        let mut acc: u32 = 0;
        let mut bits: u32 = 0;
        for &b in raw {
            acc = (acc << 8) | u32::from(b);
            bits += 8;
            while bits >= 5 {
                bits -= 5;
                out.push(CHARSET[((acc >> bits) & 0x1f) as usize] as char);
            }
        }
        if bits > 0 {
            out.push(CHARSET[((acc << (5 - bits)) & 0x1f) as usize] as char);
        }
        out
    }

    fn recompute_checksum_for_test(raw: &mut [u8; PQ_ADDRESS_RAW_BYTES]) {
        use aspis_wallet::pq_notes::PQ_ADDRESS_CHECKSUM_BYTES;
        let mut payload = Vec::with_capacity(28 + (PQ_ADDRESS_RAW_BYTES - PQ_ADDRESS_CHECKSUM_BYTES));
        payload.extend_from_slice(b"aspis:pq-address:checksum:v2");
        payload.extend_from_slice(&raw[..PQ_ADDRESS_RAW_BYTES - PQ_ADDRESS_CHECKSUM_BYTES]);
        let digest = solana_program::hash::hash(&payload).to_bytes();
        raw[PQ_ADDRESS_RAW_BYTES - PQ_ADDRESS_CHECKSUM_BYTES..].copy_from_slice(&digest[..4]);
    }

    #[test]
    fn inspect_matches_kit_addresses_and_fingerprints() {
        let cases = [
            ([0xA1u8; 64], 0u32, "QR8C-46ZE", "QR8C46ZE"),
            ([0xB2u8; 64], 0u32, "PRUH-QQ9U", "PRUHQQ9U"),
            ([0xC3u8; 64], 1u32, "WYVM-Z352", "WYVMZ352"),
        ];
        for (sig, acct, expected_grouped, expected_raw) in cases {
            let keys = derive_pq_wallet_keys_from_solflare_signature(&sig, acct);
            let addr = keys.address();
            let canonical = addr.encode();
            let upper = addr.encode_qr_uppercase();
            let wrapped = format!(
                "  {}\n\t{} \r\n{} ",
                &upper[..500],
                &upper[500..1200],
                &upper[1200..]
            );

            for input in [canonical.as_str(), upper.as_str(), wrapped.as_str()] {
                let v: Value = serde_json::from_str(&inspect_pq_address_json(input)).unwrap();
                assert_eq!(v["ok"], true);
                assert_eq!(v["canonical"], canonical);
                assert_eq!(v["version"], 2);
                assert_eq!(v["fingerprint"], expected_grouped);
                assert_eq!(v["fingerprint_raw"], expected_raw);
                assert_eq!(v["owner"], hex(addr.owner_key()));
                assert_eq!(v["xwing_public"], hex(addr.xwing_public_key().as_bytes()));
            }
        }
    }

    #[test]
    fn inspect_rejects_every_error_kind() {
        let alice = derive_pq_wallet_keys_from_solflare_signature(&[0xA1u8; 64], 0)
            .address()
            .encode();
        let alice_raw = PqAddress::decode(&alice).unwrap().to_raw_bytes();

        let code = |s: &str| -> String {
            let v: Value = serde_json::from_str(&inspect_pq_address_json(s)).unwrap();
            assert_eq!(v["ok"], false, "expected rejection for input len {}", s.len());
            v["code"].as_str().unwrap().to_string()
        };

        assert_eq!(code(""), "empty");
        assert_eq!(code("   \n\t "), "empty");
        assert_eq!(code("solana:9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin?amount=0.5"), "invalid_prefix");
        assert_eq!(code("9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin"), "invalid_prefix");
        assert_eq!(code("hello world"), "invalid_prefix");

        assert_eq!(code(&alice[..2010]), "truncated");
        assert_eq!(code("aspis1"), "truncated");
        assert_eq!(code(&format!("{alice}q")), "too_long");

        for bad in ['b', 'i', 'o', '1', '!'] {
            let mut mutated = alice.clone().into_bytes();
            mutated[20] = bad as u8;
            assert_eq!(code(&String::from_utf8(mutated).unwrap()), "invalid_character");
        }

        // Single-char flip in checksum-covered body
        {
            let mut mutated = alice.clone().into_bytes();
            mutated[500] = if mutated[500] == b'q' { b'p' } else { b'q' };
            assert_eq!(code(&String::from_utf8(mutated).unwrap()), "checksum_mismatch");
        }

        // Non-canonical trailing padding bit
        {
            let mut mutated = alice.clone().into_bytes();
            let last_idx = CHARSET.iter().position(|&c| c == mutated[2010]).unwrap();
            mutated[2010] = CHARSET[last_idx ^ 1];
            assert_eq!(code(&String::from_utf8(mutated).unwrap()), "non_canonical_padding");
        }

        // Unsupported version with valid recomputed checksum
        {
            let mut raw = alice_raw;
            raw[0] = 0x01;
            recompute_checksum_for_test(&mut raw);
            assert_eq!(code(&encode_raw_for_test(&raw)), "unsupported_version");
        }

        // Non-canonical M31 owner_key limb (0x7fffffff) with valid recomputed checksum
        {
            let mut raw = alice_raw;
            raw[1..5].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
            recompute_checksum_for_test(&mut raw);
            assert_eq!(code(&encode_raw_for_test(&raw)), "invalid_owner_key");
        }

        // Invalid FIPS 203 ML-KEM-768 coefficient (>= 3329) with valid recomputed checksum
        {
            let mut raw = alice_raw;
            raw[33] = 0x01;
            raw[34] = (raw[34] & 0xf0) | 0x0d; // 0x0d01 = 3329
            recompute_checksum_for_test(&mut raw);
            assert_eq!(code(&encode_raw_for_test(&raw)), "invalid_xwing_key");
        }
    }
}
