//! Spend history, outgoing-payment recovery and payment disclosure for the V2 wallets.
//!
//! Wallet-only code: no pool instruction, envelope length or circuit relation changes.
//!
//! * **Spend tag.** The 24-byte KDF salt of a change envelope (`salt24`) is public, carries no
//!   structure the format needs, and was previously `getrandom`. A key-tree wallet now fills it
//!   with `spent_tag(tag_key, input_commitment)`, a 24-byte HKDF-SHA256 output keyed by the
//!   spend-visibility key. Observers see 24 uniform-looking bytes exactly as before. A holder of
//!   `tag_key` (the spending wallet, or a holder of a full viewing key) that knows its notes'
//!   commitments recognises which note a transaction consumed.
//! * **Outgoing recovery.** From the public terminal request (fee, commitments, withdrawal
//!   amount and destination), the spent note found through the tag, and the decrypted change
//!   note, the amount of a transfer is `input - change - fee`. The spending wallet re-derives the
//!   recipient salt with `derive_output_salts_24(nk_in, salt_in)` and confirms a payee by
//!   recomputing the recipient commitment for each candidate owner key.
//! * **Disclosure.** A package holds one note opening and the settlement signature; the verifier
//!   recomputes the commitment and checks it against the pool instruction of that transaction.

use crate::keys_v2::spent_tag_bytes;
use crate::local_payment_v2::{hex, unhex_fixed};
use crate::note_format_v2::{
    compute_note_commitment_24, derive_output_salts_24, NoteOpening24, DIGEST24_BYTES,
};
use aspis_pool::pair_forest_w24::{
    decode_pair_forest_deposit_w24_instruction, POOL_V24_DEPOSIT_MAGIC, W24_BUMP_HINTS_BYTES,
};
use aspis_statement::pool_v1::f5w24_types::{
    PairForestTerminalRequest24, PaymentPublic24, MAGIC_REQUEST_24, TERMINAL_REQUEST_24_BYTES,
};
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const SPENT_TAG_BYTES: usize = 24;
pub const DISCLOSURE_FORMAT: &str = "aspis-disclosure-v1";

/// Tag a wallet writes into the change envelope of a spend of `input_commitment`.
pub fn spent_tag(tag_key: &[u8; 32], input_commitment: &[u8; DIGEST24_BYTES]) -> [u8; SPENT_TAG_BYTES] {
    spent_tag_bytes(tag_key, input_commitment)
}

/// The 24-byte KDF salt field of a change envelope.
pub fn change_salt24(payload: &[u8]) -> Option<[u8; SPENT_TAG_BYTES]> {
    if payload.len() != crate::envelope_v2::CHANGE_ENVELOPE_24_BYTES {
        return None;
    }
    payload[16..16 + SPENT_TAG_BYTES].try_into().ok()
}

/// Public fields of one finalized spend, as parsed from its terminal request and carrier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpendEvent {
    pub signature: String,
    pub slot: u64,
    pub withdrawal: bool,
    pub nullifier: [u8; DIGEST24_BYTES],
    pub recipient_cm: Option<[u8; DIGEST24_BYTES]>,
    pub change_cm: [u8; DIGEST24_BYTES],
    pub fee: u32,
    /// Withdrawals: amount and destination are public instruction fields.
    pub amount: Option<u32>,
    pub destination: Option<[u8; 32]>,
    /// `salt24` of the change envelope, when the carrier was present and well formed.
    pub tag: Option<[u8; SPENT_TAG_BYTES]>,
}

impl SpendEvent {
    pub fn from_request(
        signature: &str,
        slot: u64,
        req: &PairForestTerminalRequest24,
        change_envelope: Option<&[u8]>,
    ) -> Self {
        let tag = change_envelope.and_then(change_salt24);
        match req.payment {
            PaymentPublic24::PrivateTransfer(p) => Self {
                signature: signature.to_owned(),
                slot,
                withdrawal: false,
                nullifier: encode_digest24_canonical(&p.nullifier),
                recipient_cm: Some(encode_digest24_canonical(&p.recipient_commitment)),
                change_cm: encode_digest24_canonical(&p.change_commitment),
                fee: p.fee_amount,
                amount: None,
                destination: None,
                tag,
            },
            PaymentPublic24::Withdrawal(p) => Self {
                signature: signature.to_owned(),
                slot,
                withdrawal: true,
                nullifier: encode_digest24_canonical(&p.nullifier),
                recipient_cm: None,
                change_cm: encode_digest24_canonical(&p.change_commitment),
                fee: p.fee_amount,
                amount: Some(p.amount),
                destination: Some(p.destination_token_account),
                tag,
            },
        }
    }

    pub fn to_json(&self) -> Value {
        json!({
            "signature": self.signature,
            "slot": self.slot,
            "withdrawal": self.withdrawal,
            "nullifier": hex(&self.nullifier),
            "recipient_cm": self.recipient_cm.map(|c| hex(&c)),
            "change_cm": hex(&self.change_cm),
            "fee": self.fee,
            "amount": self.amount,
            "destination": self.destination.map(|d| hex(&d)),
            "tag": self.tag.map(|t| hex(&t)),
        })
    }

    pub fn from_json(v: &Value) -> Result<Self, String> {
        let opt32 = |k: &str| -> Result<Option<[u8; 32]>, String> {
            v[k].as_str().map(unhex_fixed::<32>).transpose()
        };
        let opt40 = |k: &str| -> Result<Option<[u8; DIGEST24_BYTES]>, String> {
            v[k].as_str().map(unhex_fixed::<DIGEST24_BYTES>).transpose()
        };
        Ok(Self {
            signature: v["signature"].as_str().ok_or("signature")?.to_owned(),
            slot: v["slot"].as_u64().unwrap_or(0),
            withdrawal: v["withdrawal"].as_bool().unwrap_or(false),
            nullifier: opt40("nullifier")?.ok_or("nullifier")?,
            recipient_cm: opt40("recipient_cm")?,
            change_cm: opt40("change_cm")?.ok_or("change_cm")?,
            fee: v["fee"].as_u64().unwrap_or(0) as u32,
            amount: v["amount"].as_u64().map(|a| a as u32),
            destination: opt32("destination")?,
            tag: v["tag"].as_str().map(unhex_fixed::<SPENT_TAG_BYTES>).transpose()?,
        })
    }
}

/// A payee the wallet can test against a recipient commitment.
#[derive(Clone, Debug)]
pub struct Candidate {
    pub label: String,
    pub owner: [u8; DIGEST24_BYTES],
}

/// Which stored note each spend consumed, by spend tag. Keys are input commitments.
pub fn spent_inputs(
    events: &[SpendEvent],
    notes: &[Value],
    tag_key: &[u8; 32],
) -> BTreeMap<[u8; DIGEST24_BYTES], usize> {
    let mut by_tag: BTreeMap<[u8; SPENT_TAG_BYTES], [u8; DIGEST24_BYTES]> = BTreeMap::new();
    for n in notes {
        if let Some(Ok(cm)) = n["commitment"].as_str().map(unhex_fixed::<DIGEST24_BYTES>) {
            by_tag.insert(spent_tag(tag_key, &cm), cm);
        }
    }
    let mut out = BTreeMap::new();
    for (i, ev) in events.iter().enumerate() {
        if let Some(cm) = ev.tag.and_then(|t| by_tag.get(&t)) {
            out.insert(*cm, i);
        }
    }
    out
}

fn note_by_cm<'a>(notes: &'a [Value], cm: &[u8; DIGEST24_BYTES]) -> Option<&'a Value> {
    let h = hex(cm);
    notes.iter().find(|n| n["commitment"].as_str() == Some(h.as_str()))
}

fn opening_of(n: &Value) -> Result<NoteOpening24, String> {
    NoteOpening24::new(
        unhex_fixed(n["owner"].as_str().ok_or("owner")?)?,
        n["value"].as_u64().ok_or("value")? as u32,
        n["asset"].as_u64().ok_or("asset")? as u32,
        unhex_fixed(n["salt"].as_str().ok_or("salt")?)?,
    )
    .map_err(|e| format!("{e:?}"))
}

/// Outgoing payments recoverable from chain data plus keys.
///
/// `nk_of` returns the spending key of a stored note (spending wallets) or `None` (full viewing
/// keys: the payee and recipient salt then stay unknown, the amount does not).
/// `local` maps an input commitment (hex) to a payee label the wallet recorded when it sent.
pub fn outgoing_history(
    events: &[SpendEvent],
    notes: &[Value],
    tag_key: &[u8; 32],
    nk_of: &dyn Fn(&Value) -> Option<Digest24>,
    candidates: &[Candidate],
    local: &BTreeMap<String, String>,
) -> Vec<Value> {
    let inputs = spent_inputs(events, notes, tag_key);
    let mut out = Vec::new();
    for (in_cm, idx) in &inputs {
        let ev = &events[*idx];
        let Some(inp) = note_by_cm(notes, in_cm) else { continue };
        let Ok(in_open) = opening_of(inp) else { continue };
        let in_value = in_open.value();
        let change_value = note_by_cm(notes, &ev.change_cm).and_then(|n| n["value"].as_u64()).map(|v| v as u32);
        let amount = if ev.withdrawal {
            ev.amount
        } else {
            change_value.and_then(|c| in_value.checked_sub(c)).and_then(|x| x.checked_sub(ev.fee))
        };
        let mut rec = json!({
            "signature": ev.signature,
            "slot": ev.slot,
            "kind": if ev.withdrawal { "withdrawal" } else { "transfer" },
            "input_commitment": hex(in_cm),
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
                let rec_salt_b = encode_digest24_canonical(&rec_salt);
                rec["recipient_salt"] = json!(hex(&rec_salt_b));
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
                if let Some(l) = local.get(&hex(in_cm)) {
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

// ---------------------------------------------------------------------------
// Disclosure
// ---------------------------------------------------------------------------

/// Package for one transfer's recipient note, built from an `outgoing_history` record or from a
/// held note.
pub fn disclosure_package(
    pool_program: &str,
    pool_account: &str,
    domain_hex: &str,
    signature: &str,
    slot: u64,
    role: &str,
    opening: &NoteOpening24,
    payee_address: Option<&str>,
) -> Value {
    json!({
        "format": DISCLOSURE_FORMAT,
        "pool_program": pool_program,
        "pool_account": pool_account,
        "domain": domain_hex,
        "signature": signature,
        "slot": slot,
        "role": role,
        "note": {
            "owner": hex(opening.owner_key_bytes()),
            "value": opening.value(),
            "asset": opening.asset_id(),
            "salt": hex(opening.salt_bytes()),
        },
        "commitment": hex(&opening.commitment_bytes()),
        "payee_address": payee_address,
    })
}

fn un58(s: &str) -> Result<Vec<u8>, String> {
    let alphabet = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut digits = vec![0u32];
    for b in s.bytes() {
        let mut carry = alphabet.iter().position(|x| *x == b).ok_or("base58")? as u32;
        for d in &mut digits {
            carry += *d * 58;
            *d = carry % 256;
            carry /= 256;
        }
        while carry > 0 {
            digits.push(carry % 256);
            carry /= 256;
        }
    }
    while digits.last() == Some(&0) {
        digits.pop();
    }
    let mut out = vec![0u8; s.bytes().take_while(|b| *b == b'1').count()];
    out.extend(digits.into_iter().rev().map(|x| x as u8));
    Ok(out)
}

/// What a verifier learns, and only this.
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDisclosure {
    pub kind: String,
    pub signature: String,
    pub slot: u64,
    pub owner: Option<[u8; DIGEST24_BYTES]>,
    pub value: u32,
    pub asset: u32,
    pub payee_address_matches: Option<bool>,
}

/// Check a disclosure package against the finalized transaction `tx` (the `getTransaction`
/// JSON for `pkg.signature`). Passes when the opening reproduces `commitment` and that
/// commitment is a public field of a pool instruction in the transaction, addressed to the
/// package's pool account and domain. Withdrawal packages (`role = "withdrawal"`) carry no
/// opening: the amount and destination are read from the instruction.
pub fn verify_disclosure(
    pkg: &Value,
    tx: &Value,
    expect_pool_program: Option<&str>,
) -> Result<VerifiedDisclosure, String> {
    if pkg["format"].as_str() != Some(DISCLOSURE_FORMAT) {
        return Err("unknown disclosure format".into());
    }
    let signature = pkg["signature"].as_str().ok_or("signature")?;
    let pool_program = pkg["pool_program"].as_str().ok_or("pool_program")?;
    if let Some(e) = expect_pool_program {
        if e != pool_program {
            return Err("pool program differs from the one expected".into());
        }
    }
    let pool_account = pkg["pool_account"].as_str().ok_or("pool_account")?;
    let domain: [u8; 32] = unhex_fixed(pkg["domain"].as_str().ok_or("domain")?)?;
    let role = pkg["role"].as_str().ok_or("role")?;
    if tx.is_null() || tx["meta"].is_null() || !tx["meta"]["err"].is_null() {
        return Err("transaction is missing or failed".into());
    }
    if tx["transaction"]["signatures"][0].as_str() != Some(signature) {
        return Err("transaction signature differs from the package".into());
    }
    let slot = tx["slot"].as_u64().unwrap_or(0);
    let want_cm: Option<[u8; DIGEST24_BYTES]> = if role == "withdrawal" {
        None
    } else {
        let note = &pkg["note"];
        let owner: [u8; DIGEST24_BYTES] = unhex_fixed(note["owner"].as_str().ok_or("owner")?)?;
        let salt: [u8; DIGEST24_BYTES] = unhex_fixed(note["salt"].as_str().ok_or("salt")?)?;
        let op = NoteOpening24::new(
            owner,
            note["value"].as_u64().ok_or("value")? as u32,
            note["asset"].as_u64().ok_or("asset")? as u32,
            salt,
        )
        .map_err(|e| format!("note opening: {e:?}"))?;
        let cm = op.commitment_bytes();
        if pkg["commitment"].as_str() != Some(hex(&cm).as_str()) {
            return Err("opening does not reproduce the stated commitment".into());
        }
        Some(cm)
    };

    let msg = &tx["transaction"]["message"];
    let mut keys = msg["accountKeys"].as_array().ok_or("accountKeys")?.clone();
    for g in ["writable", "readonly"] {
        if let Some(extra) = tx["meta"]["loadedAddresses"][g].as_array() {
            keys.extend(extra.clone());
        }
    }
    for ix in msg["instructions"].as_array().ok_or("instructions")? {
        let pi = ix["programIdIndex"].as_u64().ok_or("programIdIndex")? as usize;
        if keys.get(pi).and_then(Value::as_str) != Some(pool_program) {
            continue;
        }
        let a0 = ix["accounts"][0].as_u64().ok_or("account")? as usize;
        if keys.get(a0).and_then(Value::as_str) != Some(pool_account) {
            continue;
        }
        let data = un58(ix["data"].as_str().ok_or("data")?)?;
        let matched = |kind: &str, cm: &[u8; DIGEST24_BYTES]| -> Option<VerifiedDisclosure> {
            (want_cm.as_ref() == Some(cm)).then(|| {
                let n = &pkg["note"];
                VerifiedDisclosure {
                    kind: kind.to_owned(),
                    signature: signature.to_owned(),
                    slot,
                    owner: unhex_fixed(n["owner"].as_str().unwrap_or("")).ok(),
                    value: n["value"].as_u64().unwrap_or(0) as u32,
                    asset: n["asset"].as_u64().unwrap_or(0) as u32,
                    payee_address_matches: None,
                }
            })
        };
        if data.len() == TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES
            && data.starts_with(MAGIC_REQUEST_24)
        {
            let Ok(req) = PairForestTerminalRequest24::decode(&data[..TERMINAL_REQUEST_24_BYTES]) else {
                continue;
            };
            let (domain_ok, rec, chg) = match req.payment {
                PaymentPublic24::PrivateTransfer(p) => (
                    p.deployment_domain == domain,
                    Some(encode_digest24_canonical(&p.recipient_commitment)),
                    encode_digest24_canonical(&p.change_commitment),
                ),
                PaymentPublic24::Withdrawal(p) => {
                    if role == "withdrawal" && p.deployment_domain == domain {
                        return Ok(VerifiedDisclosure {
                            kind: "withdrawal".into(),
                            signature: signature.to_owned(),
                            slot,
                            owner: None,
                            value: p.amount,
                            asset: p.asset_id.0,
                            payee_address_matches: None,
                        });
                    }
                    (p.deployment_domain == domain, None, encode_digest24_canonical(&p.change_commitment))
                }
            };
            if !domain_ok {
                continue;
            }
            if let Some(v) = rec.as_ref().and_then(|r| matched("transfer-recipient", r)) {
                return Ok(v);
            }
            if let Some(v) = matched("transfer-change", &chg) {
                return Ok(v);
            }
        } else if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {
            // Public deposit: the instruction carries owner, amount; the salt is pool-derived.
            let Ok(dep) = decode_pair_forest_deposit_w24_instruction(&data) else { continue };
            let n = &pkg["note"];
            let Ok(salt) = unhex_fixed::<DIGEST24_BYTES>(n["salt"].as_str().unwrap_or("")) else { continue };
            let Ok(sd) = decode_digest24_canonical(&salt) else { continue };
            let cm = encode_digest24_canonical(&compute_note_commitment_24(
                &dep.owner_key,
                dep.amount,
                n["asset"].as_u64().unwrap_or(0) as u32,
                &sd,
            ));
            if let Some(v) = matched("deposit", &cm) {
                return Ok(v);
            }
        }
    }
    Err("the commitment does not appear in a pool instruction of this transaction".into())
}

#[cfg(test)]
mod tests {
    use super::*;


    use crate::keys_v2::{KeyScheme, KeyTree};

    struct Scene {
        notes: Vec<Value>,
        ev: SpendEvent,
        payee_owner: [u8; 40],
        sender: KeyTree,
        table: crate::keys_v2::OwnerTable,
    }

    fn note_json(op: &NoteOpening24, key_ref: &str, slot: u64) -> Value {
        json!({
            "owner": hex(op.owner_key_bytes()), "salt": hex(op.salt_bytes()),
            "value": op.value(), "asset": op.asset_id(),
            "commitment": hex(&op.commitment_bytes()), "key_ref": key_ref, "slot": slot,
        })
    }

    /// A payment of 40 with fee 5 from a note of 100 held at address 1.
    fn scene() -> Scene {
        let sender = KeyTree::new(KeyScheme::TreeV1, &[21u8; 32]);
        let payee = KeyTree::new(KeyScheme::TreeV1, &[22u8; 32]);
        let table = sender.owner_table(crate::keys_v2::GAP_LIMIT + 1);
        let nk = sender.nk_addr(1).unwrap();
        let owner = sender.owner_addr(1).unwrap();
        // any canonical salt will do for the input
        let salt = encode_digest24_canonical(&sender.nk_addr(7).unwrap());
        let input = NoteOpening24::new(owner, 100, 1, salt).unwrap();
        let in_cm = input.commitment_bytes();
        let (chg_salt, rec_salt) = derive_output_salts_24(&nk, &input.salt());
        let (chg_nk, _) = sender.change_nk_for_spend(&nk, &input.salt());
        let chg_owner = crate::note_format_v2::owner_key_from_nullifier_key_24(&chg_nk);
        let change = NoteOpening24::from_digests(&chg_owner, 55, 1, &chg_salt).unwrap();
        let payee_owner = payee.owner_addr(0).unwrap();
        let rec = NoteOpening24::from_digests(
            &decode_digest24_canonical(&payee_owner).unwrap(), 40, 1, &rec_salt).unwrap();
        let ev = SpendEvent {
            signature: "sig1".into(), slot: 77, withdrawal: false,
            nullifier: [0u8; 40], recipient_cm: Some(rec.commitment_bytes()),
            change_cm: change.commitment_bytes(), fee: 5, amount: None, destination: None,
            tag: Some(sender.spent_tag_for(&in_cm)),
        };
        Scene {
            notes: vec![note_json(&input, "addr:1", 10), note_json(&change, "chg", 77)],
            ev, payee_owner, sender, table,
        }
    }

    #[test]
    fn restored_wallet_recovers_amount_and_confirmed_payee() {
        let sc = scene();
        let nk_of = |n: &Value| {
            let op = opening_of(n).ok()?;
            sc.sender.resolve(&op, &sc.table).map(|(_, nk)| nk)
        };
        let cands = vec![
            Candidate { label: "other".into(), owner: [1u8; 40] },
            Candidate { label: "alice".into(), owner: sc.payee_owner },
        ];
        let tk = *sc.sender.tag_key();
        let out = outgoing_history(&[sc.ev.clone()], &sc.notes, &tk, &nk_of, &cands, &BTreeMap::new());
        assert_eq!(out.len(), 1);
        assert_eq!(out[0]["amount"], 40);
        assert_eq!(out[0]["fee"], 5);
        assert_eq!(out[0]["change_value"], 55);
        assert_eq!(out[0]["payee"], "alice");
        assert_eq!(out[0]["payee_source"], "candidate");
        // no candidates: amount still known, payee not
        let none = outgoing_history(&[sc.ev.clone()], &sc.notes, &tk, &nk_of, &[], &BTreeMap::new());
        assert_eq!(none[0]["amount"], 40);
        assert!(none[0]["payee"].is_null());
        // a local record names the payee when no candidate matches
        let mut local = BTreeMap::new();
        local.insert(none[0]["input_commitment"].as_str().unwrap().to_string(), "bob".to_string());
        let named = outgoing_history(&[sc.ev.clone()], &sc.notes, &tk, &nk_of, &[], &local);
        assert_eq!(named[0]["payee"], "bob");
        assert_eq!(named[0]["payee_source"], "local-record");
    }

    #[test]
    fn full_viewing_key_sees_the_spend_and_amount_but_cannot_name_the_payee() {
        let sc = scene();
        let tk = *sc.sender.tag_key();
        let no_nk = |_: &Value| None;
        let cands = vec![Candidate { label: "alice".into(), owner: sc.payee_owner }];
        let out = outgoing_history(&[sc.ev.clone()], &sc.notes, &tk, &no_nk, &cands, &BTreeMap::new());
        assert_eq!(out[0]["amount"], 40);
        assert!(out[0]["payee"].is_null());
        let sp = spent_inputs(&[sc.ev.clone()], &sc.notes, &tk);
        assert_eq!(sp.len(), 1);
        // an incoming viewing key (no tag key) or the wrong key sees nothing
        assert!(spent_inputs(&[sc.ev.clone()], &sc.notes, &[0u8; 32]).is_empty());
    }

    #[test]
    fn spend_event_json_roundtrip() {
        let sc = scene();
        assert_eq!(SpendEvent::from_json(&sc.ev.to_json()).unwrap(), sc.ev);
    }

    #[test]
    fn disclosure_rejects_a_forged_opening_and_a_failed_transaction() {
        let sc = scene();
        let op = NoteOpening24::new(sc.payee_owner, 40, 1, [0u8; 40]).unwrap();
        let mut pkg = disclosure_package("Pool111", "Master111", &"00".repeat(32), "sig1", 77, "recipient", &op, None);
        let tx_failed = json!({"meta": {"err": {"x": 1}}, "transaction": {"signatures": ["sig1"]}});
        assert!(verify_disclosure(&pkg, &tx_failed, None).is_err());
        let tx_ok = json!({"slot": 77, "meta": {"err": null}, "transaction": {"signatures": ["sig1"],
            "message": {"accountKeys": [], "instructions": []}}});
        // honest opening, but the commitment is on no instruction of this transaction
        assert!(verify_disclosure(&pkg, &tx_ok, None).unwrap_err().contains("does not appear"));
        // a changed value no longer reproduces the stated commitment
        pkg["note"]["value"] = json!(41);
        assert!(verify_disclosure(&pkg, &tx_ok, None).unwrap_err().contains("reproduce"));
        // wrong signature on the transaction
        let tx_other = json!({"meta": {"err": null}, "transaction": {"signatures": ["other"]}});
        assert!(verify_disclosure(&pkg, &tx_other, None).is_err());
        // pool program expectation
        assert!(verify_disclosure(&pkg, &tx_ok, Some("Elsewhere")).is_err());
    }

    #[test]
    fn tag_is_deterministic_and_input_specific() {
        let k = [3u8; 32];
        let a = [1u8; 40];
        let mut b = [1u8; 40];
        b[0] = 2;
        assert_eq!(spent_tag(&k, &a), spent_tag(&k, &a));
        assert_ne!(spent_tag(&k, &a), spent_tag(&k, &b));
        assert_ne!(spent_tag(&[4u8; 32], &a), spent_tag(&k, &a));
    }
}
