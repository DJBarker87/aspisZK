//! Owner resolution for decrypted notes, shared by the browser balance scan and the CLI wallet.
//!
//! A scan first decrypts every payload addressed to the wallet's viewing keys (`Decoded24`),
//! then resolves each opening to a spending key here. Resolution runs to a fixpoint over the
//! receiving-address window: a note at address `d` extends the window to `d + GAP_LIMIT + 1`,
//! so a note at a high index is found even when it appears in the history before the note that
//! extends the window. Decrypted openings that no key explains are returned as `unresolved`
//! and are retried by the next scan (the caller stores them).

use crate::keys_v2::{
    KeyScheme, KeyTree, NoteKeyRef, OwnerTable, SplitKeyTree, SplitViewKeys, ViewKeys,
    IVK_DEFAULT_ISSUE,
};
use crate::local_payment_v2::{hex, unhex_fixed};
use crate::note_format_v2::{
    derive_note_nullifier_24, note_matches_spending_key_24, NoteOpening24, DIGEST24_BYTES,
};
use crate::received_v2::ReceivedNoteEntry24;
use aspis_statement::poseidon24::{decode_digest24_canonical, encode_digest24_canonical, Digest24};
use serde_json::{json, Value};
use std::collections::BTreeSet;

/// One decrypted (or public-deposit) candidate note of a scan.
#[derive(Clone, Debug)]
pub struct Decoded24 {
    /// Groups the payload candidates and the public-deposit candidate of one pool instruction.
    pub event_id: u64,
    pub cm: [u8; DIGEST24_BYTES],
    pub opening: NoteOpening24,
    /// Decrypted from an envelope (true) or built from a public deposit instruction (false).
    pub from_payload: bool,
    /// Envelope was a symmetric (change-key) one: authenticated by the wallet's own viewing key.
    pub change_kind: bool,
    /// Non-secret per-note metadata carried into the result (`lane`, `slot`, `received_at`, ...).
    pub meta: Value,
}

impl Decoded24 {
    pub fn to_json(&self) -> Value {
        let mut v = self.meta.clone();
        v["owner"] = json!(hex(self.opening.owner_key_bytes()));
        v["salt"] = json!(hex(self.opening.salt_bytes()));
        v["value"] = json!(self.opening.value());
        v["asset"] = json!(self.opening.asset_id());
        v["commitment"] = json!(hex(&self.cm));
        v["change_kind"] = json!(self.change_kind);
        v
    }

    pub fn from_json(event_id: u64, v: &Value) -> Result<Self, String> {
        let owner: [u8; DIGEST24_BYTES] = unhex_fixed(v["owner"].as_str().ok_or("owner")?)?;
        let salt: [u8; DIGEST24_BYTES] = unhex_fixed(v["salt"].as_str().ok_or("salt")?)?;
        let opening = NoteOpening24::new(
            owner,
            v["value"].as_u64().ok_or("value")? as u32,
            v["asset"].as_u64().ok_or("asset")? as u32,
            salt,
        )
        .map_err(|e| format!("{e:?}"))?;
        let mut meta = v.clone();
        for k in ["owner", "salt", "value", "asset", "commitment", "change_kind"] {
            meta.as_object_mut().map(|m| m.remove(k));
        }
        // Notes the wallet built itself (held deposits) carry no commitment: recompute it.
        let cm = match v["commitment"].as_str() {
            Some(c) => unhex_fixed(c)?,
            None => opening.commitment_bytes(),
        };
        Ok(Self {
            event_id,
            cm,
            opening,
            from_payload: true,
            change_kind: v["change_kind"].as_bool().unwrap_or(false),
            meta,
        })
    }
}

pub enum Resolver<'a> {
    /// Key tree (`tree-v1`) or the pre-tree single-seed scheme.
    Tree(&'a KeyTree),
    /// Incoming viewing key: recognises notes, computes no nullifiers.
    Watch(&'a ViewKeys),
    /// Explicit spending keys (version-2 identity files, legacy browser accounts).
    Fixed(Vec<Digest24>),
    /// V2-PIN-8 split-key spending wallet (`SplitKeyTree`).
    SplitTree(&'a SplitKeyTree),
    /// V2-PIN-8 split-key watch-only wallet (`aspisfvk2:` recomputes exact `nf`; `aspisivk2:` incoming only).
    SplitWatch(&'a SplitViewKeys),
}

pub struct Resolved {
    pub notes: Vec<ReceivedNoteEntry24<Value>>,
    pub unresolved: Vec<Decoded24>,
    /// Highest receiving-address index that matched, or the value passed in.
    pub high_water: u32,
}

fn note_meta(c: &Decoded24, nf: &[u8; DIGEST24_BYTES], key_ref: &str) -> Value {
    let mut m = c.meta.clone();
    m["owner"] = json!(hex(c.opening.owner_key_bytes()));
    m["salt"] = json!(hex(c.opening.salt_bytes()));
    m["value"] = json!(c.opening.value());
    m["asset"] = json!(c.opening.asset_id());
    m["commitment"] = json!(hex(&c.cm));
    m["nullifier"] = json!(hex(nf));
    m["key_ref"] = json!(key_ref);
    m
}

/// Resolve `decoded` to spendable-key-bearing notes. `high_water` is the highest matched
/// address index of earlier scans (0 for a fresh scan).
pub fn resolve_decoded(decoded: &[Decoded24], resolver: &Resolver, high_water: u32) -> Resolved {
    let mut high = high_water;
    let mut table = match resolver {
        Resolver::Tree(t) => t.owner_table(1),
        Resolver::Watch(v) => v.owner_table(),
        Resolver::Fixed(_) => OwnerTable::default(),
        Resolver::SplitTree(t) => t.owner_table(1),
        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(1, IVK_DEFAULT_ISSUE),
        Resolver::SplitWatch(SplitViewKeys::Incoming(i)) => i.owner_table(),
    };
    match resolver {
        Resolver::Tree(t) => table.extend_for(t, high),
        Resolver::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high),
        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high),
        _ => {}
    }
    loop {
        let before = table.total_len();
        let mut notes = Vec::new();
        let mut unresolved = Vec::new();
        let mut found_events: BTreeSet<u64> = BTreeSet::new();
        for c in decoded {
            if !c.from_payload && found_events.contains(&c.event_id) {
                continue;
            }
            let hit: Option<(String, [u8; DIGEST24_BYTES])> = match resolver {
                Resolver::Tree(t) => t.resolve(&c.opening, &table).map(|(r, nk)| {
                    let kr = match r {
                        NoteKeyRef::Address(d) => {
                            high = high.max(d);
                            table.extend_for(t, d);
                            format!("addr:{d}")
                        }
                        NoteKeyRef::Issue(k) => {
                            table.extend_issue_for(t, k);
                            format!("issue:{k}")
                        }
                        NoteKeyRef::Change => "chg".to_string(),
                        NoteKeyRef::Legacy => "legacy".to_string(),
                    };
                    let nf = derive_note_nullifier_24(&nk, &c.opening.salt());
                    (kr, encode_digest24_canonical(&nf))
                }),
                Resolver::Watch(_) => {
                    let idx = table.index_of(c.opening.owner_key_bytes());
                    let issued = table.issue_index_of(c.opening.owner_key_bytes());
                    if c.change_kind || idx.is_some() || issued.is_some() {
                        if let Some(i) = idx {
                            high = high.max(i);
                        }
                        // No nullifier without the spending key: the commitment stands in.
                        Some(("watch".to_string(), c.cm))
                    } else {
                        None
                    }
                }
                Resolver::Fixed(nks) => nks.iter().find_map(|nk| {
                    let nkb = encode_digest24_canonical(nk);
                    match note_matches_spending_key_24(&c.opening, &nkb) {
                        Ok(true) => {
                            let nf = derive_note_nullifier_24(nk, &c.opening.salt());
                            Some(("fixed".to_string(), encode_digest24_canonical(&nf)))
                        }
                        _ => None,
                    }
                }),
                Resolver::SplitTree(t) => {
                    let fvk = t.full_viewing_key();
                    fvk.resolve(&c.opening, &table).map(|(r, nk)| {
                        let kr = match r {
                            NoteKeyRef::Address(d) => {
                                high = high.max(d);
                                fvk.extend_deposit_table(&mut table, d);
                                format!("addr:{d}")
                            }
                            NoteKeyRef::Issue(k) => {
                                fvk.extend_issue_table(&mut table, k);
                                format!("issue:{k}")
                            }
                            NoteKeyRef::Change => "chg".to_string(),
                            NoteKeyRef::Legacy => "legacy".to_string(),
                        };
                        let nf = derive_note_nullifier_24(&nk, &c.opening.salt());
                        (kr, encode_digest24_canonical(&nf))
                    })
                }
                Resolver::SplitWatch(SplitViewKeys::Full(fvk)) => {
                    fvk.resolve(&c.opening, &table).map(|(r, nk)| {
                        let kr = match r {
                            NoteKeyRef::Address(d) => {
                                high = high.max(d);
                                fvk.extend_deposit_table(&mut table, d);
                                format!("addr:{d}")
                            }
                            NoteKeyRef::Issue(k) => {
                                fvk.extend_issue_table(&mut table, k);
                                format!("issue:{k}")
                            }
                            NoteKeyRef::Change => "chg".to_string(),
                            NoteKeyRef::Legacy => "legacy".to_string(),
                        };
                        let nf = derive_note_nullifier_24(&nk, &c.opening.salt());
                        (kr, encode_digest24_canonical(&nf))
                    })
                }
                Resolver::SplitWatch(SplitViewKeys::Incoming(_)) => {
                    let idx = table.index_of(c.opening.owner_key_bytes());
                    let issued = table.issue_index_of(c.opening.owner_key_bytes());
                    if idx.is_some() || issued.is_some() {
                        if let Some(i) = idx {
                            high = high.max(i);
                        }
                        Some(("watch-ivk".to_string(), c.cm))
                    } else {
                        None
                    }
                }
            };
            match hit {
                Some((kr, nf)) => {
                    if c.from_payload {
                        found_events.insert(c.event_id);
                    }
                    notes.push(ReceivedNoteEntry24 {
                        commitment: c.cm,
                        nullifier: nf,
                        value: c.opening.value(),
                        asset_id: c.opening.asset_id(),
                        meta: note_meta(c, &nf, &kr),
                    });
                }
                None => {
                    if c.from_payload {
                        unresolved.push(c.clone());
                    }
                }
            }
        }
        if table.total_len() == before {
            return Resolved { notes, unresolved, high_water: high };
        }
    }
}

/// Spending key for a stored note (re-derived from its opening, never stored).
pub fn nk_for_note_json(
    resolver: &Resolver,
    note: &Value,
    high_water: u32,
) -> Result<Digest24, String> {
    let d = Decoded24::from_json(0, note)?;
    let mut table = match resolver {
        Resolver::Tree(t) => t.owner_table(1),
        Resolver::SplitTree(t) => t.owner_table(1),
        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(1, IVK_DEFAULT_ISSUE),
        _ => OwnerTable::default(),
    };
    match resolver {
        Resolver::Tree(t) => table.extend_for(t, high_water),
        Resolver::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high_water),
        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high_water),
        _ => {}
    }
    match resolver {
        Resolver::Tree(t) => {
            if t.scheme() == KeyScheme::TreeV1 {
                if let Some(d_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("addr:")) {
                    let di: u32 = d_idx.parse().map_err(|_| "key_ref")?;
                    table.extend_for(t, di);
                }
                if let Some(k_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                    let ki: u32 = k_idx.parse().map_err(|_| "key_ref")?;
                    table.extend_issue_for(t, ki);
                }
            }
            t.resolve(&d.opening, &table)
                .map(|(_, nk)| nk)
                .ok_or_else(|| "no spending key for this note".to_string())
        }
        Resolver::Fixed(nks) => {
            for nk in nks {
                let nkb = encode_digest24_canonical(nk);
                if note_matches_spending_key_24(&d.opening, &nkb).unwrap_or(false) {
                    return Ok(decode_digest24_canonical(&nkb).map_err(|_| "nk")?);
                }
            }
            Err("no spending key for this note".into())
        }
        Resolver::SplitTree(t) => {
            let fvk = t.full_viewing_key();
            if let Some(d_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("addr:")) {
                let di: u32 = d_idx.parse().map_err(|_| "key_ref")?;
                fvk.extend_deposit_table(&mut table, di);
            }
            if let Some(k_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                let ki: u32 = k_idx.parse().map_err(|_| "key_ref")?;
                fvk.extend_issue_table(&mut table, ki);
            }
            fvk.resolve(&d.opening, &table)
                .map(|(_, nk)| nk)
                .ok_or_else(|| "no nullifier key for this note".to_string())
        }
        Resolver::SplitWatch(SplitViewKeys::Full(fvk)) => {
            if let Some(d_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("addr:")) {
                let di: u32 = d_idx.parse().map_err(|_| "key_ref")?;
                fvk.extend_deposit_table(&mut table, di);
            }
            if let Some(k_idx) = note["key_ref"].as_str().and_then(|k| k.strip_prefix("issue:")) {
                let ki: u32 = k_idx.parse().map_err(|_| "key_ref")?;
                fvk.extend_issue_table(&mut table, ki);
            }
            fvk.resolve(&d.opening, &table)
                .map(|(_, nk)| nk)
                .ok_or_else(|| "no nullifier key for this note".to_string())
        }
        Resolver::Watch(_) | Resolver::SplitWatch(SplitViewKeys::Incoming(_)) => {
            Err("watch-only identity has no nullifier key".into())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keys_v2::GAP_LIMIT;

    fn dec(tree: &KeyTree, owner: [u8; 40], salt: [u8; 40], ev: u64, payload: bool) -> Decoded24 {
        let _ = tree;
        let opening = NoteOpening24::new(owner, 7, 1, salt).unwrap();
        Decoded24 {
            event_id: ev,
            cm: opening.commitment_bytes(),
            opening,
            from_payload: payload,
            change_kind: false,
            meta: json!({"slot": ev}),
        }
    }

    fn salt(n: u8) -> [u8; 40] {
        let mut s = [0u8; 40];
        // canonical limbs: small values
        for i in 0..10 {
            s[i * 4] = n.wrapping_add(i as u8);
        }
        s
    }

    #[test]
    fn high_index_before_low_index_is_found() {
        let t = KeyTree::new(KeyScheme::TreeV1, &[9u8; 32]);
        // d = 30 is beyond the initial window (0..=GAP_LIMIT) and appears first in history.
        let far = t.owner_addr(GAP_LIMIT + 10).unwrap();
        let near = t.owner_addr(GAP_LIMIT - 1).unwrap();
        let ds = vec![dec(&t, far, salt(1), 1, true), dec(&t, near, salt(2), 2, true)];
        // A window anchored at 0 sees `near` (index 19) which extends it to 40 and so finds `far`.
        let r = resolve_decoded(&ds, &Resolver::Tree(&t), 0);
        assert_eq!(r.notes.len(), 2, "both notes resolve");
        assert!(r.unresolved.is_empty());
        assert_eq!(r.high_water, GAP_LIMIT + 10);
        // Without the near note, `far` is outside the window and is kept for the next scan.
        let r2 = resolve_decoded(&ds[..1], &Resolver::Tree(&t), 0);
        assert_eq!(r2.notes.len(), 0);
        assert_eq!(r2.unresolved.len(), 1);
        // The stored high-water mark brings it into the window later.
        let r3 = resolve_decoded(&r2.unresolved, &Resolver::Tree(&t), GAP_LIMIT + 5);
        assert_eq!(r3.notes.len(), 1);
    }

    #[test]
    fn payload_match_shadows_public_deposit_of_same_event() {
        let t = KeyTree::new(KeyScheme::TreeV1, &[3u8; 32]);
        let o = t.owner_addr(1).unwrap();
        let a = dec(&t, o, salt(5), 7, true);
        let mut b = a.clone();
        b.from_payload = false;
        let r = resolve_decoded(&[a, b], &Resolver::Tree(&t), 0);
        assert_eq!(r.notes.len(), 1);
    }

    #[test]
    fn watch_accepts_change_kind_and_listed_owners_only() {
        let t = KeyTree::new(KeyScheme::TreeV1, &[4u8; 32]);
        let ivk = crate::keys_v2::decode_ivk(&t.export_ivk(4).unwrap()).unwrap();
        let listed = t.owner_addr(2).unwrap();
        let foreign = KeyTree::new(KeyScheme::TreeV1, &[5u8; 32]).owner_addr(0).unwrap();
        let mut c = dec(&t, foreign, salt(9), 3, true);
        c.change_kind = true;
        let ds = vec![dec(&t, listed, salt(1), 1, true), dec(&t, foreign, salt(2), 2, true), c];
        let r = resolve_decoded(&ds, &Resolver::Watch(&ivk), 0);
        assert_eq!(r.notes.len(), 2); // listed owner + change-kind envelope
        assert_eq!(r.unresolved.len(), 1);
        assert_eq!(r.notes[0].nullifier, r.notes[0].commitment);
    }

    #[test]
    fn change_notes_resolve_through_their_salt() {
        let t = KeyTree::new(KeyScheme::TreeV1, &[6u8; 32]);
        let s = salt(3);
        let sd = decode_digest24_canonical(&s).unwrap();
        let nk = t.nk_chg(&sd);
        let owner = encode_digest24_canonical(&crate::note_format_v2::owner_key_from_nullifier_key_24(&nk));
        let r = resolve_decoded(&[dec(&t, owner, s, 1, true)], &Resolver::Tree(&t), 0);
        assert_eq!(r.notes[0].meta["key_ref"], "chg");
        let nk2 = nk_for_note_json(&Resolver::Tree(&t), &r.notes[0].meta, 0).unwrap();
        assert_eq!(encode_digest24_canonical(&nk2), encode_digest24_canonical(&nk));
    }

    #[test]
    fn unresolved_roundtrips_through_json() {
        let t = KeyTree::new(KeyScheme::TreeV1, &[8u8; 32]);
        let foreign = KeyTree::new(KeyScheme::TreeV1, &[1u8; 32]).owner_addr(0).unwrap();
        let d = dec(&t, foreign, salt(4), 1, true);
        let back = Decoded24::from_json(5, &d.to_json()).unwrap();
        assert_eq!(back.cm, d.cm);
        assert_eq!(back.opening.owner_key_bytes(), d.opening.owner_key_bytes());
        assert_eq!(back.meta["slot"], 1);
    }

    #[test]
    fn fixed_keys_behave_like_the_pre_tree_scan() {
        let seed = [0x21u8; 32];
        let nk = crate::note_format_v2::derive_identity_key_24(&seed);
        let owner = encode_digest24_canonical(&crate::note_format_v2::owner_key_from_nullifier_key_24(&nk));
        let t = KeyTree::new(KeyScheme::TreeV1, &[0u8; 32]);
        let r = resolve_decoded(&[dec(&t, owner, salt(6), 1, true)], &Resolver::Fixed(vec![nk]), 0);
        assert_eq!(r.notes.len(), 1);
    }

    #[test]
    fn split_fvk_watch_only_recomputes_exact_nullifier_without_spend_tag() {
        use crate::keys_v2::{decode_split_vk, SplitKeyTree, SplitViewKeys};
        use crate::note_format_v2::derive_note_nullifier_24;
        use aspis_statement::poseidon24::encode_digest24_canonical;

        let pool = [0x41u8; 32];
        let domain = [0x88u8; 32];
        let tree = SplitKeyTree::new(&[0x5au8; 32], pool, domain);
        let fvk_str = tree.export_fvk().unwrap();
        let ivk_str = tree.export_ivk(4, 4).unwrap();
        let fvk_vk = decode_split_vk(&fvk_str).unwrap();
        let ivk_vk = decode_split_vk(&ivk_str).unwrap();
        assert!(matches!(fvk_vk, SplitViewKeys::Full(_)));
        assert!(matches!(ivk_vk, SplitViewKeys::Incoming(_)));

        // Deposit note at index 2, issued note at index 3, and change note from spending deposit 2.
        let dep_salt = [0x11u8; 40];
        let dep_owner = tree.owner_deposit(2).unwrap();
        let dep_op = NoteOpening24::new(dep_owner, 500, 1, dep_salt).unwrap();
        let dep_nk = tree.nk_deposit(2).unwrap();
        let dep_nf = encode_digest24_canonical(&derive_note_nullifier_24(&dep_nk, &dep_op.salt()));

        let iss_salt = [0x22u8; 40];
        let iss_owner = tree.owner_issue(3).unwrap();
        let iss_op = NoteOpening24::new(iss_owner, 300, 1, iss_salt).unwrap();
        let iss_nk = tree.nk_issue(3).unwrap();
        let iss_nf = encode_digest24_canonical(&derive_note_nullifier_24(&iss_nk, &iss_op.salt()));

        let (chg_nk, chg_salt_d) = tree.change_nk_for_spend(&dep_nk, &dep_op.salt());
        let chg_owner = tree.owner_change(&chg_salt_d);
        let chg_salt = encode_digest24_canonical(&chg_salt_d);
        let chg_op = NoteOpening24::new(chg_owner, 120, 1, chg_salt).unwrap();
        let chg_nf = encode_digest24_canonical(&derive_note_nullifier_24(&chg_nk, &chg_salt_d));

        let decoded = vec![
            Decoded24 {
                event_id: 1,
                cm: dep_op.commitment_bytes(),
                opening: dep_op,
                from_payload: true,
                change_kind: false,
                meta: json!({}),
            },
            Decoded24 {
                event_id: 2,
                cm: iss_op.commitment_bytes(),
                opening: iss_op,
                from_payload: true,
                change_kind: false,
                meta: json!({}),
            },
            Decoded24 {
                event_id: 3,
                cm: chg_op.commitment_bytes(),
                opening: chg_op,
                from_payload: true,
                change_kind: true,
                meta: json!({}),
            },
        ];

        let r_spend = resolve_decoded(&decoded, &Resolver::SplitTree(&tree), 0);
        let r_fvk = resolve_decoded(&decoded, &Resolver::SplitWatch(&fvk_vk), 0);
        let r_ivk = resolve_decoded(&decoded, &Resolver::SplitWatch(&ivk_vk), 0);

        assert_eq!(r_spend.notes.len(), 3);
        assert_eq!(r_fvk.notes.len(), 3);
        // FVK watch-only recomputes the EXACT same on-chain nullifier as the spending wallet
        // for deposit, issued, and change notes (detects every spend via nullifier markers alone).
        assert_eq!(r_fvk.notes[0].nullifier, dep_nf);
        assert_eq!(r_fvk.notes[1].nullifier, iss_nf);
        assert_eq!(r_fvk.notes[2].nullifier, chg_nf);
        for i in 0..3 {
            assert_eq!(r_fvk.notes[i].nullifier, r_spend.notes[i].nullifier);
        }

        // IVK watch-only recognises deposit + issued notes only, does not recognise change,
        // and cannot compute real nullifiers (commitment stands in).
        assert_eq!(r_ivk.notes.len(), 2);
        assert_ne!(r_ivk.notes[0].nullifier, dep_nf);
        assert_eq!(r_ivk.notes[0].nullifier, r_ivk.notes[0].commitment);
    }

}
