//! Outgoing history for wallets without spend tags (split-key wallets, including restored ones).

use std::collections::BTreeMap;

use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use serde_json::{json, Value};
use v2_browser_wallet::history_v2::{Candidate, SpendEvent};
use v2_browser_wallet::local_payment_v2::{hex, unhex_fixed};
use v2_browser_wallet::note_format_v2::{
    compute_note_commitment_24, derive_output_salts_24, NoteOpening24, DIGEST24_BYTES,
};

fn opening_of(n: &Value) -> Option<NoteOpening24> {
    NoteOpening24::new(
        unhex_fixed(n["owner"].as_str()?).ok()?,
        n["value"].as_u64()? as u32,
        n["asset"].as_u64()? as u32,
        unhex_fixed(n["salt"].as_str()?).ok()?,
    )
    .ok()
}

/// The same records as `history_v2::outgoing_history`, with each spend event matched to the
/// wallet's note by nullifier instead of by spend tag.
pub(crate) fn outgoing_by_nullifier(
    events: &[SpendEvent],
    notes: &[Value],
    nk_of: &dyn Fn(&Value) -> Option<Digest24>,
    candidates: &[Candidate],
    local: &BTreeMap<String, String>,
) -> Vec<Value> {
    let by_nf: BTreeMap<String, &Value> = notes
        .iter()
        .filter_map(|n| Some((n["nullifier"].as_str()?.to_string(), n)))
        .collect();
    let note_by_cm = |cm: &[u8; DIGEST24_BYTES]| {
        let h = hex(cm);
        notes.iter().find(|n| n["commitment"].as_str() == Some(h.as_str()))
    };
    let mut out = Vec::new();
    for ev in events {
        let Some(inp) = by_nf.get(&hex(&ev.nullifier)) else { continue };
        let Some(in_open) = opening_of(inp) else { continue };
        let Some(in_cm_hex) = inp["commitment"].as_str() else { continue };
        let in_value = in_open.value();
        let change_value = note_by_cm(&ev.change_cm).and_then(|n| n["value"].as_u64()).map(|v| v as u32);
        let amount = if ev.withdrawal {
            ev.amount
        } else {
            change_value.and_then(|c| in_value.checked_sub(c)).and_then(|x| x.checked_sub(ev.fee))
        };
        let mut rec = json!({
            "signature": ev.signature,
            "slot": ev.slot,
            "kind": if ev.withdrawal { "withdrawal" } else { "transfer" },
            "input_commitment": in_cm_hex,
            "input_value": in_value,
            "change_value": change_value,
            "fee": ev.fee,
            "amount": amount,
            "asset": in_open.asset_id(),
        });
        if ev.withdrawal {
            rec["destination"] = json!(ev.destination.map(|d| hex(&d)));
        } else if let (Some(rcm), Some(amount)) = (ev.recipient_cm, amount) {
            rec["recipient_commitment"] = json!(hex(&rcm));
            if let Some(nk) = nk_of(inp) {
                let (_, rec_salt) = derive_output_salts_24(&nk, &in_open.salt());
                rec["recipient_salt"] = json!(hex(&encode_digest24_canonical(&rec_salt)));
                for c in candidates {
                    let Ok(o) = decode_digest24_canonical(&c.owner) else { continue };
                    let cm = compute_note_commitment_24(&o, amount, in_open.asset_id(), &rec_salt);
                    if encode_digest24_canonical(&cm) == rcm {
                        rec["payee_owner"] = json!(hex(&c.owner));
                        rec["payee"] = json!(c.label);
                        rec["payee_source"] = json!("candidate");
                        break;
                    }
                }
            }
            if rec["payee"].is_null() {
                if let Some(l) = local.get(in_cm_hex) {
                    rec["payee"] = json!(l);
                    rec["payee_source"] = json!("local-record");
                }
            }
        }
        out.push(rec);
    }
    out.sort_by_key(|r| r["slot"].as_u64().unwrap_or(0));
    out
}
