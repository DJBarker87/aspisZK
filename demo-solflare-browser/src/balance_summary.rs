//! Shared balance-aggregation and JSON formatting for `flow_balance`, compiled on both
//! native (for unit tests) and `wasm32` (for the browser page).
use crate::local_payment::hex;
use aspis_wallet::received::{ReceivedNoteBook, ReceivedNoteEntry};
use serde_json::{json, Value};
use std::collections::BTreeSet;

/// Apply the duplicate-nullifier grouping rule to recovered notes and build the exact
/// `{ "display": ..., "private": ... }` JSON payload returned by `flow_balance`.
pub fn summarize_balance(
    recovered: Vec<ReceivedNoteEntry<Value>>,
    spent: BTreeSet<[u8; 32]>,
    carriers: usize,
    transactions: usize,
) -> Result<Value, &'static str> {
    let book = ReceivedNoteBook::from_history(recovered, spent);
    let totals = book.totals().map_err(|_| "balance overflow")?;
    let warnings: Vec<Value> = book
        .warnings()
        .iter()
        .map(|w| {
            json!({
                "commitment": hex(&w.commitment),
                "value": w.value,
                "asset": w.asset_id,
                "reason": w.reason.as_str(),
                "shadowed": w.shadowed,
                "message": w.message(),
            })
        })
        .collect();
    let mut display = Vec::new();
    let mut private = Vec::new();
    for classified in book.into_classified_notes() {
        let status = classified.status.as_str();
        let spendable = classified.spendable();
        let mut n = classified.entry.meta;
        n["status"] = json!(status);
        n["spent"] = json!(!spendable);
        private.push(n.clone());
        for name in ["key", "owner", "salt", "nullifier"] {
            n.as_object_mut().unwrap().remove(name);
        }
        display.push(n);
    }
    Ok(json!({
        "display": {
            "totals": totals
                .into_iter()
                .map(|(asset, value)| json!({"asset": asset, "value": value.to_string()}))
                .collect::<Vec<_>>(),
            "notes": display,
            "warnings": warnings,
            "ciphertexts": carriers,
            "transactions": transactions,
        },
        "private": private,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use aspis_core::field::M31;
    use aspis_statement::{decode_digest_canonical, encode_digest_canonical, pool_v1::*};

    fn digest(seed: u32) -> [u8; 32] {
        encode_digest_canonical(&[
            M31(seed + 1),
            M31(seed + 2),
            M31(seed + 3),
            M31(seed + 4),
            M31(seed + 5),
            M31(seed + 6),
            M31(seed + 7),
            M31(seed + 8),
        ])
    }

    fn note_entry(key_seed: u32, salt_seed: u32, value: u32, slot: u64) -> ReceivedNoteEntry<Value> {
        let key_bytes = digest(key_seed);
        let key = decode_digest_canonical(&key_bytes).unwrap();
        let owner = aspis_statement::derive_owner_key(&key);
        let owner_bytes = encode_digest_canonical(&owner);
        let salt_bytes = digest(salt_seed);
        let salt = decode_digest_canonical(&salt_bytes).unwrap();
        let cm_bytes = encode_digest_canonical(&pool_v1_note_commitment(&owner, value, M31(77), &salt));
        let nf_bytes = encode_digest_canonical(&pool_v1_nullifier(&key, &salt));
        ReceivedNoteEntry {
            commitment: cm_bytes,
            nullifier: nf_bytes,
            value,
            asset_id: 77,
            meta: json!({
                "key": hex(&key_bytes),
                "owner": hex(&owner_bytes),
                "salt": hex(&salt_bytes),
                "value": value,
                "asset": 77,
                "commitment": hex(&cm_bytes),
                "nullifier": hex(&nf_bytes),
                "slot": slot,
                "received_at": slot,
            }),
        }
    }

    #[test]
    fn summarize_case1_spent_then_larger_duplicate() {
        let n1 = note_entry(1, 10, 100, 1);
        let n2 = note_entry(1, 10, 500, 2);
        let spent = BTreeSet::from([n1.nullifier]);
        let out = summarize_balance(vec![n1, n2], spent, 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 77, "value": "0"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "spent");
        assert_eq!(out["display"]["notes"][0]["spent"], true);
        assert_eq!(out["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out["display"]["notes"][1]["spent"], true);
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);
        assert_eq!(out["display"]["warnings"][0]["reason"], "already_spent_on_chain");
        assert!(out["display"]["notes"][0].get("nullifier").is_none());
        assert!(out["display"]["warnings"][0].get("nullifier").is_none());
        assert!(out["private"][0].get("nullifier").is_some());
    }

    #[test]
    fn summarize_case2_and_case4_unspent_different_values_both_orders() {
        // Smaller first, larger second (Case 4)
        let small = note_entry(2, 20, 150, 1);
        let large = note_entry(2, 20, 600, 2);
        let out = summarize_balance(vec![small, large], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 77, "value": "600"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "shadowed");
        assert_eq!(out["display"]["notes"][0]["spent"], true);
        assert_eq!(out["display"]["notes"][1]["status"], "unspent");
        assert_eq!(out["display"]["notes"][1]["spent"], false);
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);

        // Larger first, smaller second (Case 2)
        let large2 = note_entry(2, 21, 600, 1);
        let small2 = note_entry(2, 21, 150, 2);
        let out2 = summarize_balance(vec![large2, small2], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out2["display"]["totals"], json!([{"asset": 77, "value": "600"}]));
        assert_eq!(out2["display"]["notes"][0]["status"], "unspent");
        assert_eq!(out2["display"]["notes"][0]["spent"], false);
        assert_eq!(out2["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out2["display"]["notes"][1]["spent"], true);
        assert_eq!(out2["display"]["warnings"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn summarize_case3_same_nullifier_same_value_counted_once() {
        let a = note_entry(3, 30, 300, 1);
        let b = note_entry(3, 30, 300, 2);
        let out = summarize_balance(vec![a, b], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 77, "value": "300"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "unspent");
        assert_eq!(out["display"]["notes"][0]["spent"], false);
        assert_eq!(out["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out["display"]["notes"][1]["spent"], true);
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn summarize_case6_distinct_nullifiers_unaffected() {
        let a = note_entry(4, 40, 100, 1);
        let b = note_entry(4, 41, 250, 2);
        let c = note_entry(4, 42, 75, 3);
        let spent = BTreeSet::from([c.nullifier]);
        let out = summarize_balance(vec![a, b, c], spent, 3, 3).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 77, "value": "350"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "unspent");
        assert_eq!(out["display"]["notes"][1]["status"], "unspent");
        assert_eq!(out["display"]["notes"][2]["status"], "spent");
        assert!(out["display"]["warnings"].as_array().unwrap().is_empty());
    }
}
