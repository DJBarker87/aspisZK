//! Shared width-24 balance aggregation and JSON formatting for `flow_balance`,
//! compiled on both native (unit tests) and `wasm32` (browser worker).

use crate::note_format_v2::DIGEST24_BYTES;
use crate::received_v2::{ReceivedNoteBook24, ReceivedNoteEntry24};
use serde_json::{json, Value};
use std::collections::BTreeSet;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Apply the duplicate-nullifier grouping rule to recovered width-24 notes and build the
/// `{ "display": ..., "private": ... }` JSON payload returned by `flow_balance`.
pub fn summarize_balance_24(
    recovered: Vec<ReceivedNoteEntry24<Value>>,
    spent: BTreeSet<[u8; DIGEST24_BYTES]>,
    carriers: usize,
    transactions: usize,
) -> Result<Value, &'static str> {
    summarize_balance_24_with_skipped(recovered, spent, carriers, transactions, Vec::new())
}

/// Same as [`summarize_balance_24`] while also reporting non-secret records of any
/// malformed or commitment-mismatched payloads skipped during scanning (Defect D2).
pub fn summarize_balance_24_with_skipped(
    recovered: Vec<ReceivedNoteEntry24<Value>>,
    spent: BTreeSet<[u8; DIGEST24_BYTES]>,
    carriers: usize,
    transactions: usize,
    skipped_payloads: Vec<Value>,
) -> Result<Value, &'static str> {
    let book = ReceivedNoteBook24::from_history(recovered, spent);
    let totals = book.totals()?;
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
        // Never keep spending `key` (nullifier_key) in cached private notes (Defect D6).
        n.as_object_mut().unwrap().remove("key");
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
            "skipped_payloads": skipped_payloads.len(),
            "skipped_payload_records": skipped_payloads,
        },
        "private": private,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::note_format_v2::{
        compute_note_commitment_24, derive_identity_key_24, derive_note_nullifier_24,
        owner_key_from_nullifier_key_24,
    };
    use aspis_core::field::M31;
    use aspis_statement::poseidon24::{encode_digest24_canonical, Digest24};

    fn salt_digest(seed: u32) -> Digest24 {
        core::array::from_fn(|i| M31(seed + i as u32 + 1))
    }

    fn note_entry(
        key_seed: u8,
        salt_seed: u32,
        value: u32,
        asset_id: u32,
        slot: u64,
    ) -> ReceivedNoteEntry24<Value> {
        let nk = derive_identity_key_24(&[key_seed; 32]);
        let owner = owner_key_from_nullifier_key_24(&nk);
        let salt = salt_digest(salt_seed);
        let cm = compute_note_commitment_24(&owner, value, asset_id, &salt);
        let nf = derive_note_nullifier_24(&nk, &salt);
        let nk_bytes = encode_digest24_canonical(&nk);
        let owner_bytes = encode_digest24_canonical(&owner);
        let salt_bytes = encode_digest24_canonical(&salt);
        let cm_bytes = encode_digest24_canonical(&cm);
        let nf_bytes = encode_digest24_canonical(&nf);
        ReceivedNoteEntry24 {
            commitment: cm_bytes,
            nullifier: nf_bytes,
            value,
            asset_id,
            meta: json!({
                "key": hex(&nk_bytes),
                "owner": hex(&owner_bytes),
                "salt": hex(&salt_bytes),
                "value": value,
                "asset": asset_id,
                "commitment": hex(&cm_bytes),
                "nullifier": hex(&nf_bytes),
                "slot": slot,
                "received_at": slot,
            }),
        }
    }

    #[test]
    fn summarize_case1_spent_then_larger_duplicate() {
        let n1 = note_entry(1, 10, 100, 1, 1);
        let n2 = note_entry(1, 10, 500, 1, 2);
        let spent = BTreeSet::from([n1.nullifier]);
        let out = summarize_balance_24(vec![n1, n2], spent, 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([]));
        assert_eq!(out["display"]["notes"][0]["status"], "spent");
        assert_eq!(out["display"]["notes"][0]["spent"], true);
        assert_eq!(out["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out["display"]["notes"][1]["spent"], true);
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);
        assert_eq!(out["display"]["warnings"][0]["reason"], "already_spent_on_chain");
        assert!(out["display"]["notes"][0].get("nullifier").is_none());
        assert!(out["display"]["warnings"][0].get("nullifier").is_none());
        assert!(out["private"][0].get("nullifier").is_some());
        assert!(out["private"][0].get("key").is_none(), "nullifier_key must not be stored");
    }

    #[test]
    fn summarize_case2_and_case4_unspent_different_values_both_orders() {
        let small = note_entry(2, 20, 150, 77, 1);
        let large = note_entry(2, 20, 600, 77, 2);
        let out = summarize_balance_24(vec![small, large], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 77, "value": "600"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "shadowed");
        assert_eq!(out["display"]["notes"][1]["status"], "unspent");
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);

        let large2 = note_entry(2, 21, 600, 77, 1);
        let small2 = note_entry(2, 21, 150, 77, 2);
        let out2 = summarize_balance_24(vec![large2, small2], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out2["display"]["totals"], json!([{"asset": 77, "value": "600"}]));
        assert_eq!(out2["display"]["notes"][0]["status"], "unspent");
        assert_eq!(out2["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out2["display"]["warnings"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn summarize_case3_same_nullifier_same_value_counted_once() {
        let a = note_entry(3, 30, 300, 1, 1);
        let b = note_entry(3, 30, 300, 1, 2);
        let out = summarize_balance_24(vec![a, b], BTreeSet::new(), 2, 2).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 1, "value": "300"}]));
        assert_eq!(out["display"]["notes"][0]["status"], "unspent");
        assert_eq!(out["display"]["notes"][1]["status"], "shadowed");
        assert_eq!(out["display"]["warnings"].as_array().unwrap().len(), 1);
    }

    #[test]
    fn summarize_case6_distinct_nullifiers_unaffected_and_skipped_recorded() {
        let a = note_entry(4, 40, 100, 1, 1);
        let b = note_entry(4, 41, 250, 1, 2);
        let c = note_entry(4, 42, 75, 1, 3);
        let spent = BTreeSet::from([c.nullifier]);
        let skipped = vec![json!({"signature": "sig1", "lane": 0, "note_index": 2, "reason": "WrongHeader"})];
        let out = summarize_balance_24_with_skipped(vec![a, b, c], spent, 4, 4, skipped).unwrap();
        assert_eq!(out["display"]["totals"], json!([{"asset": 1, "value": "350"}]));
        assert_eq!(out["display"]["skipped_payloads"], 1);
        assert_eq!(out["display"]["skipped_payload_records"][0]["reason"], "WrongHeader");
        assert!(out["display"]["warnings"].as_array().unwrap().is_empty());
    }
}
