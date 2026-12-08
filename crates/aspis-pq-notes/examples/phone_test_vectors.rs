//! Deterministic TEST-ONLY PQ address generator for the owner's Phone Test Kit.
//! WARNING: Uses fixed public test seeds (`[0xA1; 64]`, `[0xB2; 64]`, `[0xC3; 64]`).
//! NEVER send real funds to these addresses.
use aspis_pq_notes::{
    derive_pq_wallet_keys_from_solflare_signature, PqAddress, PQ_ADDRESS_ENCODED_CHARS,
};

fn main() {
    let cases = [
        ("test-1-alice", "Test Key 1 (Alice — TEST DATA ONLY)", [0xA1u8; 64], 0u32),
        ("test-2-bob", "Test Key 2 (Bob — TEST DATA ONLY)", [0xB2u8; 64], 0u32),
        ("test-3-carol", "Test Key 3 (Carol — TEST DATA ONLY)", [0xC3u8; 64], 1u32),
    ];

    println!("[");
    for (i, (slug, label, sig, account)) in cases.iter().enumerate() {
        let keys = derive_pq_wallet_keys_from_solflare_signature(sig, *account);
        let addr = keys.address();
        let lower = addr.encode();
        let upper = addr.encode_qr_uppercase();
        let fp = addr.fingerprint();
        let fp_grouped = addr.fingerprint_grouped();
        assert_eq!(lower.len(), PQ_ADDRESS_ENCODED_CHARS);
        assert_eq!(upper.len(), PQ_ADDRESS_ENCODED_CHARS);
        assert_eq!(PqAddress::decode(&lower).unwrap(), *addr);
        assert_eq!(PqAddress::decode(&upper).unwrap(), *addr);
        assert_eq!(PqAddress::decode(&upper).unwrap().fingerprint(), fp);

        let comma = if i + 1 < cases.len() { "," } else { "" };
        println!(
            "  {{\"slug\":\"{slug}\",\"label\":\"{label}\",\"test_seed_hex\":\"{:02x}x64\",\"account_index\":{account},\"length\":{},\"fingerprint\":\"{fp}\",\"fingerprint_grouped\":\"{fp_grouped}\",\"address\":\"{lower}\",\"qr_uppercase\":\"{upper}\"}}{comma}",
            sig[0],
            lower.len()
        );
    }
    println!("]");
}
