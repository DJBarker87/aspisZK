#!/usr/bin/env python3
"""V2-PIN-8 (Client R16) wallet overlay on top of Client R15 + PIN-7.

Applies cleanly to a reconstructed Client R15 + PIN-7 tree:
  1. Applies `pin24/overlay.py TREE client-closure` (419-file client-proof closure:
     split-key circuit, copy link 139, 215 active rows, transcript `b21-q21-nk1`,
     PIN-8 adapter bindings, `PairInputNoteWitness24.auth_secret`, `prepare_24`).
  2. Versions the PQ address format (`PQ_ADDRESS_V2_VERSION = 0x04`) so PIN-8
     addresses are mutually incompatible with PIN-7 (`0x03`).
  3. Adds the NKSPLIT HKDF key hierarchy (`SplitKeyTree`, `SplitFvk` `aspisfvk2:`,
     `SplitIvk` `aspisivk2:`, `SplitViewKeys`, `decode_split_vk`) to `keys_v2.rs`
     and exports all split-key WASM entry points in `browser_keys_v2.rs`.
  4. Adds `construct_transfer_outputs_split_24` / `construct_withdrawal_change_split_24`
     and `note_matches_split_key_24` in `note_format_v2.rs`.
  5. Wires `Resolver::SplitTree` and `Resolver::SplitWatch` in `scan_resolve_v2.rs`
     and `balance_v2.rs`: an FVK watch-only wallet (`aspisfvk2:`) recomputes the exact
     on-chain nullifier `nf = H(0x41530002, nk || salt)` for every recovered deposit,
     issued, and change note and detects every spend via on-chain nullifier markers
     without relying on spend tags or change envelopes.
  6. Wires `auth_secret` and PIN-8 default bindings/domain into `local_payment_v2.rs`,
     `browser_payment_v2.rs` (plus optional `bench-split` feature for 1T/8T Chrome
     matrix benchmarks), `wallet_v2.rs`, `setup_v2.rs`, browser JS (`modes.js`,
     `page.js`, `flow-worker.js`, `balance.js`), and `cli-wallet/src/main.rs`.
  7. Keeps R13 seed modes (recovery phrase + Solflare+password), R14 parallel proof
     staging (`relayer_v2.rs`), and R15 fastpay (`relayer_v2.rs`, `v2-wallet-service/src/lib.rs`,
     `flow-worker.js`, `relayer-poll.js`, `rpc_bridge.js`, `demo_server_v2.py`) intact.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import overlay as pin8_ov

once = pin8_ov.once


NOTE_FORMAT_SPLIT_ADD = """
/// Check whether `opening` belongs to split-key `(ak, nk)` (`split_owner(ak, nk) == owner_key`).
pub fn note_matches_split_key_24(
    opening: &NoteOpening24,
    ak: &Digest24,
    nk: &Digest24,
) -> bool {
    let expected = encode_digest24_canonical(&aspis_statement::poseidon24::split_owner(ak, nk));
    expected == *opening.owner_key_bytes()
}

/// Construct the `(recipient, change)` output notes for a V2-PIN-8 split-key transfer.
pub fn construct_transfer_outputs_split_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    if recipient_value == 0 {
        return Err(NoteFormatError::ZeroValueNotAllowed);
    }
    if recipient_value >= VALUE_LIMIT || change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, recipient_salt) = derive_output_salts_24(input_nullifier_key, input_salt);
    let recipient =
        NoteOpening24::from_digests(recipient_owner_key, recipient_value, asset_id, &recipient_salt)?;

    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = aspis_statement::poseidon24::split_owner(change_auth_key, &nk);
        (nk, owner)
    } else {
        (
            *change_nullifier_key,
            aspis_statement::poseidon24::split_owner(change_auth_key, change_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok((
        recipient,
        OwnedNote24 {
            nullifier_key: change_nk,
            opening: change_opening,
        },
    ))
}

pub fn construct_transfer_outputs_split_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    recipient_owner_key: &Digest24,
    recipient_value: u32,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<(NoteOpening24, OwnedNote24), NoteFormatError> {
    construct_transfer_outputs_split_24_with_digest(
        input_nullifier_key,
        input_salt,
        recipient_owner_key,
        recipient_value,
        change_auth_key,
        change_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}

/// Construct the change note (`value >= 0`) for a V2-PIN-8 split-key withdrawal.
pub fn construct_withdrawal_change_split_24_with_digest<D: Digest32>(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
    digest: D,
) -> Result<OwnedNote24, NoteFormatError> {
    if change_value >= VALUE_LIMIT {
        return Err(NoteFormatError::InvalidValue);
    }
    if asset_id >= P {
        return Err(NoteFormatError::InvalidAssetId);
    }
    let (change_salt, _) = derive_output_salts_24(input_nullifier_key, input_salt);
    let (change_nk, change_owner) = if change_value == 0 {
        let nk = sample_uniform_key_24_with_digest(digest)?;
        let owner = aspis_statement::poseidon24::split_owner(change_auth_key, &nk);
        (nk, owner)
    } else {
        (
            *change_nullifier_key,
            aspis_statement::poseidon24::split_owner(change_auth_key, change_nullifier_key),
        )
    };
    let change_opening =
        NoteOpening24::from_digests(&change_owner, change_value, asset_id, &change_salt)?;
    Ok(OwnedNote24 {
        nullifier_key: change_nk,
        opening: change_opening,
    })
}

pub fn construct_withdrawal_change_split_24(
    input_nullifier_key: &Digest24,
    input_salt: &Digest24,
    change_auth_key: &Digest24,
    change_nullifier_key: &Digest24,
    change_value: u32,
    asset_id: u32,
) -> Result<OwnedNote24, NoteFormatError> {
    construct_withdrawal_change_split_24_with_digest(
        input_nullifier_key,
        input_salt,
        change_auth_key,
        change_nullifier_key,
        change_value,
        asset_id,
        HostDigest24,
    )
}
"""


SCAN_RESOLVE_SPLIT_TESTS = """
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
"""


BENCH_SPLIT_PROVE_RS = """
#[cfg(feature = "bench-split")]
#[wasm_bindgen]
pub fn bench_split_prove(data: &[u8], parallel: bool) -> Result<Vec<u8>, JsValue> {
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::f5w24_types::{
        IncrementalMerkleTree24, PairLatePublicStatement24, PairLiveSnapshot24,
        PairVerifiedAfterstate24, PaymentPublic24,
    };
    if data.len() != 2037 + 27 * 1024 * 4 {
        return Err(js("bad bench input length"));
    }
    let (b, raw) = data.split_at(2037);
    let payment = PaymentPublic24::decode(&b[8..324]).map_err(|_| js("payment decode"))?;
    let live = IncrementalMerkleTree24::decode(&b[341..1189]).map_err(|_| js("live decode"))?;
    let stmt = PairForestTerminalStatement24 {
        payment,
        transition: PairLatePublicStatement24 {
            output_lane: b[324],
            checkpoint_sequence: u64::from_le_bytes(b[325..333].try_into().unwrap()),
            live_snapshot: PairLiveSnapshot24 {
                pool: payment.pool(),
                deployment_domain: payment.deployment_domain(),
                sequence: u64::from_le_bytes(b[333..341].try_into().unwrap()),
                next_pair_index: live.next_leaf_index,
                current_root: live.root,
                frontier: live.frontier,
            },
            candidate_afterstate: PairVerifiedAfterstate24::decode(&b[1189..])
                .map_err(|_| js("afterstate decode"))?,
        },
    };
    if stmt.encode_public_bytes().map_err(|_| js("stmt encode"))? != b {
        return Err(js("statement public bytes mismatch"));
    }
    let mut trace = Trace24::zero();
    let mut words = raw.chunks_exact(4);
    for col in trace.state.iter_mut().chain(trace.aux.iter_mut()) {
        for x in col {
            *x = M31(u32::from_le_bytes(words.next().unwrap().try_into().unwrap()));
        }
    }
    thread_local! {
        static BENCH_USED: RefCell<std::collections::BTreeSet<([u8; 32], [u8; 32])>> =
            const { RefCell::new(std::collections::BTreeSet::new()) };
    }
    let (mut proof, _, attempt) = prove_f5w24_with_nonce_store(
        &stmt,
        &trace,
        Variant::S2,
        |a, b| BENCH_USED.with(|set| set.borrow_mut().insert((*a, *b))),
        if parallel { Some(sweep) } else { None },
    )
    .map_err(js)?;
    if proof.len() != PROOF_BYTES {
        return Err(js("unexpected proof length"));
    }
    proof.push(attempt);
    Ok(proof)
}
"""


def patch_pq_address(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/pq_address_v2.rs"
    s = p.read_text()
    s = once(
        s,
        "pub const PQ_ADDRESS_V2_VERSION: u8 = 0x03;",
        "pub const PQ_ADDRESS_V2_VERSION: u8 = 0x04;",
        "pq_address version",
    )
    s = once(
        s,
        'assert_eq!(v["version"], 3);',
        'assert_eq!(v["version"], 4);\n'
        '        // PIN-7 (0x03) addresses must be rejected as unsupported_version.\n'
        '        let mut raw_v3 = addr.to_raw_bytes();\n'
        '        raw_v3[0] = 0x03;\n'
        '        recompute_cksum(&mut raw_v3);\n'
        '        assert!(matches!(PqAddressV2::decode(&encode_raw(&raw_v3)), Err(AddressV2Error::UnsupportedVersion(0x03))));',
        "pq_address test version 4",
    )
    p.write_text(s)
    return p


def patch_note_format(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/note_format_v2.rs"
    s = p.read_text()
    s = once(
        s,
        'pub const NOTE_FORMAT_VERSION: &str = "v2-pin5";',
        'pub const NOTE_FORMAT_VERSION: &str = "v2-pin8";',
        "note_format version",
    )
    s = once(
        s,
        'assert_eq!(NOTE_FORMAT_VERSION, "v2-pin5");',
        'assert_eq!(NOTE_FORMAT_VERSION, "v2-pin8");',
        "note_format test version",
    )
    marker = "#[cfg(test)]\nmod tests {"
    s = once(s, marker, NOTE_FORMAT_SPLIT_ADD + "\n" + marker, "note_format split outputs")
    p.write_text(s)
    return p


def patch_keys_v2(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/keys_v2.rs"
    patch = (HERE / "split_keys_patch.rs").read_text()
    s = p.read_text()
    assert "pub struct SplitKeyTree" not in s
    p.write_text(s + "\n" + patch)
    return p


def patch_scan_resolve(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/scan_resolve_v2.rs"
    s = p.read_text()
    s = once(
        s,
        "use crate::keys_v2::{KeyScheme, KeyTree, NoteKeyRef, OwnerTable, ViewKeys};",
        "use crate::keys_v2::{\n    KeyScheme, KeyTree, NoteKeyRef, OwnerTable, SplitKeyTree, SplitViewKeys, ViewKeys,\n    IVK_DEFAULT_ISSUE,\n};",
        "scan_resolve imports",
    )
    s = once(
        s,
        "    /// Explicit spending keys (version-2 identity files, legacy browser accounts).\n"
        "    Fixed(Vec<Digest24>),\n"
        "}",
        "    /// Explicit spending keys (version-2 identity files, legacy browser accounts).\n"
        "    Fixed(Vec<Digest24>),\n"
        "    /// V2-PIN-8 split-key spending wallet (`SplitKeyTree`).\n"
        "    SplitTree(&'a SplitKeyTree),\n"
        "    /// V2-PIN-8 split-key watch-only wallet (`aspisfvk2:` recomputes exact `nf`; `aspisivk2:` incoming only).\n"
        "    SplitWatch(&'a SplitViewKeys),\n"
        "}",
        "scan_resolve Resolver enum",
    )
    s = once(
        s,
        "    let mut table = match resolver {\n"
        "        Resolver::Tree(t) => t.owner_table(1),\n"
        "        Resolver::Watch(v) => v.owner_table(),\n"
        "        Resolver::Fixed(_) => OwnerTable::default(),\n"
        "    };\n"
        "    if let Resolver::Tree(t) = resolver {\n"
        "        table.extend_for(t, high);\n"
        "    }",
        "    let mut table = match resolver {\n"
        "        Resolver::Tree(t) => t.owner_table(1),\n"
        "        Resolver::Watch(v) => v.owner_table(),\n"
        "        Resolver::Fixed(_) => OwnerTable::default(),\n"
        "        Resolver::SplitTree(t) => t.owner_table(1),\n"
        "        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(1, IVK_DEFAULT_ISSUE),\n"
        "        Resolver::SplitWatch(SplitViewKeys::Incoming(i)) => i.owner_table(),\n"
        "    };\n"
        "    match resolver {\n"
        "        Resolver::Tree(t) => table.extend_for(t, high),\n"
        "        Resolver::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high),\n"
        "        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high),\n"
        "        _ => {}\n"
        "    }",
        "scan_resolve table init",
    )
    s = once(
        s,
        "                Resolver::Fixed(nks) => nks.iter().find_map(|nk| {\n"
        "                    let nkb = encode_digest24_canonical(nk);\n"
        "                    match note_matches_spending_key_24(&c.opening, &nkb) {\n"
        "                        Ok(true) => {\n"
        "                            let nf = derive_note_nullifier_24(nk, &c.opening.salt());\n"
        "                            Some((\"fixed\".to_string(), encode_digest24_canonical(&nf)))\n"
        "                        }\n"
        "                        _ => None,\n"
        "                    }\n"
        "                }),\n"
        "            };",
        "                Resolver::Fixed(nks) => nks.iter().find_map(|nk| {\n"
        "                    let nkb = encode_digest24_canonical(nk);\n"
        "                    match note_matches_spending_key_24(&c.opening, &nkb) {\n"
        "                        Ok(true) => {\n"
        "                            let nf = derive_note_nullifier_24(nk, &c.opening.salt());\n"
        "                            Some((\"fixed\".to_string(), encode_digest24_canonical(&nf)))\n"
        "                        }\n"
        "                        _ => None,\n"
        "                    }\n"
        "                }),\n"
        "                Resolver::SplitTree(t) => {\n"
        "                    let fvk = t.full_viewing_key();\n"
        "                    fvk.resolve(&c.opening, &table).map(|(r, nk)| {\n"
        "                        let kr = match r {\n"
        "                            NoteKeyRef::Address(d) => {\n"
        "                                high = high.max(d);\n"
        "                                fvk.extend_deposit_table(&mut table, d);\n"
        "                                format!(\"addr:{d}\")\n"
        "                            }\n"
        "                            NoteKeyRef::Issue(k) => {\n"
        "                                fvk.extend_issue_table(&mut table, k);\n"
        "                                format!(\"issue:{k}\")\n"
        "                            }\n"
        "                            NoteKeyRef::Change => \"chg\".to_string(),\n"
        "                            NoteKeyRef::Legacy => \"legacy\".to_string(),\n"
        "                        };\n"
        "                        let nf = derive_note_nullifier_24(&nk, &c.opening.salt());\n"
        "                        (kr, encode_digest24_canonical(&nf))\n"
        "                    })\n"
        "                }\n"
        "                Resolver::SplitWatch(SplitViewKeys::Full(fvk)) => {\n"
        "                    fvk.resolve(&c.opening, &table).map(|(r, nk)| {\n"
        "                        let kr = match r {\n"
        "                            NoteKeyRef::Address(d) => {\n"
        "                                high = high.max(d);\n"
        "                                fvk.extend_deposit_table(&mut table, d);\n"
        "                                format!(\"addr:{d}\")\n"
        "                            }\n"
        "                            NoteKeyRef::Issue(k) => {\n"
        "                                fvk.extend_issue_table(&mut table, k);\n"
        "                                format!(\"issue:{k}\")\n"
        "                            }\n"
        "                            NoteKeyRef::Change => \"chg\".to_string(),\n"
        "                            NoteKeyRef::Legacy => \"legacy\".to_string(),\n"
        "                        };\n"
        "                        let nf = derive_note_nullifier_24(&nk, &c.opening.salt());\n"
        "                        (kr, encode_digest24_canonical(&nf))\n"
        "                    })\n"
        "                }\n"
        "                Resolver::SplitWatch(SplitViewKeys::Incoming(_)) => {\n"
        "                    let idx = table.index_of(c.opening.owner_key_bytes());\n"
        "                    let issued = table.issue_index_of(c.opening.owner_key_bytes());\n"
        "                    if idx.is_some() || issued.is_some() {\n"
        "                        if let Some(i) = idx {\n"
        "                            high = high.max(i);\n"
        "                        }\n"
        "                        Some((\"watch-ivk\".to_string(), c.cm))\n"
        "                    } else {\n"
        "                        None\n"
        "                    }\n"
        "                }\n"
        "            };",
        "scan_resolve resolve_decoded match",
    )
    s = once(
        s,
        "    let mut table = match resolver {\n"
        "        Resolver::Tree(t) => t.owner_table(1),\n"
        "        _ => OwnerTable::default(),\n"
        "    };\n"
        "    if let Resolver::Tree(t) = resolver {\n"
        "        table.extend_for(t, high_water);\n"
        "    }",
        "    let mut table = match resolver {\n"
        "        Resolver::Tree(t) => t.owner_table(1),\n"
        "        Resolver::SplitTree(t) => t.owner_table(1),\n"
        "        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(1, IVK_DEFAULT_ISSUE),\n"
        "        _ => OwnerTable::default(),\n"
        "    };\n"
        "    match resolver {\n"
        "        Resolver::Tree(t) => table.extend_for(t, high_water),\n"
        "        Resolver::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high_water),\n"
        "        Resolver::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high_water),\n"
        "        _ => {}\n"
        "    }",
        "scan_resolve nk_for_note_json table",
    )
    s = once(
        s,
        "        Resolver::Watch(_) => Err(\"watch-only identity has no spending key\".into()),\n"
        "    }",
        "        Resolver::SplitTree(t) => {\n"
        "            let fvk = t.full_viewing_key();\n"
        "            if let Some(d_idx) = note[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"addr:\")) {\n"
        "                let di: u32 = d_idx.parse().map_err(|_| \"key_ref\")?;\n"
        "                fvk.extend_deposit_table(&mut table, di);\n"
        "            }\n"
        "            if let Some(k_idx) = note[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                let ki: u32 = k_idx.parse().map_err(|_| \"key_ref\")?;\n"
        "                fvk.extend_issue_table(&mut table, ki);\n"
        "            }\n"
        "            fvk.resolve(&d.opening, &table)\n"
        "                .map(|(_, nk)| nk)\n"
        "                .ok_or_else(|| \"no nullifier key for this note\".to_string())\n"
        "        }\n"
        "        Resolver::SplitWatch(SplitViewKeys::Full(fvk)) => {\n"
        "            if let Some(d_idx) = note[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"addr:\")) {\n"
        "                let di: u32 = d_idx.parse().map_err(|_| \"key_ref\")?;\n"
        "                fvk.extend_deposit_table(&mut table, di);\n"
        "            }\n"
        "            if let Some(k_idx) = note[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                let ki: u32 = k_idx.parse().map_err(|_| \"key_ref\")?;\n"
        "                fvk.extend_issue_table(&mut table, ki);\n"
        "            }\n"
        "            fvk.resolve(&d.opening, &table)\n"
        "                .map(|(_, nk)| nk)\n"
        "                .ok_or_else(|| \"no nullifier key for this note\".to_string())\n"
        "        }\n"
        "        Resolver::Watch(_) | Resolver::SplitWatch(SplitViewKeys::Incoming(_)) => {\n"
        "            Err(\"watch-only identity has no nullifier key\".into())\n"
        "        }\n"
        "    }",
        "scan_resolve nk_for_note_json match",
    )
    # Append unit test inside `mod tests`
    idx = s.rindex("}")
    s = s[:idx] + SCAN_RESOLVE_SPLIT_TESTS + "\n}\n"
    p.write_text(s)
    return p


def patch_balance_v2(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/balance_v2.rs"
    s = p.read_text()
    s = once(
        s,
        "use crate::keys_v2::{decode_ivk, KeyScheme, KeyTree};",
        "use crate::keys_v2::{decode_ivk, decode_split_vk, KeyScheme, KeyTree, SplitKeyTree, FVK2_PREFIX, IVK2_PREFIX};",
        "balance_v2 imports",
    )
    s = once(
        s,
        "    let mut out = if let Some(ivk) = k[\"ivk\"].as_str() {\n"
        "        let vk = decode_ivk(ivk).map_err(err)?;\n"
        "        let out = balance_inner_with(\n"
        "            &v, Some(vk.xwing_sk()), Some(vk.change_note_key()), Resolver::Watch(&vk),\n"
        "            high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?;\n"
        "        out\n"
        "    } else {\n"
        "        let scheme = match k[\"scheme\"].as_str() {\n"
        "            Some(\"legacy\") => KeyScheme::Legacy,\n"
        "            Some(\"tree-v1\") => KeyScheme::TreeV1,\n"
        "            _ => return Err(err(\"scheme\")),\n"
        "        };\n"
        "        let master: [u8; 32] = unhex_fixed(k[\"master\"].as_str().ok_or_else(|| err(\"master\"))?).map_err(err)?;\n"
        "        let tree = KeyTree::new(scheme, &master);\n"
        "        let (xw, ck) = tree.viewing_keys();\n"
        "        balance_inner_with(\n"
        "            &v, Some(xw), Some(ck), Resolver::Tree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?\n"
        "    };",
        "    let mut out = if let Some(vk_str) = k[\"vk\"].as_str().or_else(|| {\n"
        "        k[\"ivk\"].as_str().filter(|s| s.starts_with(FVK2_PREFIX) || s.starts_with(IVK2_PREFIX))\n"
        "    }) {\n"
        "        let dep = deployment24(&v).map_err(err)?;\n"
        "        let vk = decode_split_vk(vk_str).map_err(err)?;\n"
        "        if *vk.pool() != dep.master().to_bytes() || *vk.domain() != dep.domain {\n"
        "            return Err(err(\"viewing key pool/domain scope mismatch\"));\n"
        "        }\n"
        "        balance_inner_with(\n"
        "            &v, Some(vk.xwing_sk()), vk.onchain_change_key(), Resolver::SplitWatch(&vk),\n"
        "            high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?\n"
        "    } else if let Some(ivk) = k[\"ivk\"].as_str() {\n"
        "        let vk = decode_ivk(ivk).map_err(err)?;\n"
        "        balance_inner_with(\n"
        "            &v, Some(vk.xwing_sk()), Some(vk.change_note_key()), Resolver::Watch(&vk),\n"
        "            high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?\n"
        "    } else if k[\"scheme\"].as_str() == Some(\"split-v1\") {\n"
        "        let dep = deployment24(&v).map_err(err)?;\n"
        "        let master: [u8; 32] = unhex_fixed(k[\"master\"].as_str().ok_or_else(|| err(\"master\"))?).map_err(err)?;\n"
        "        let tree = SplitKeyTree::new(&master, dep.master().to_bytes(), dep.domain);\n"
        "        let (xw, ck) = tree.viewing_keys();\n"
        "        balance_inner_with(\n"
        "            &v, Some(xw), Some(ck), Resolver::SplitTree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?\n"
        "    } else {\n"
        "        let scheme = match k[\"scheme\"].as_str() {\n"
        "            Some(\"legacy\") => KeyScheme::Legacy,\n"
        "            Some(\"tree-v1\") => KeyScheme::TreeV1,\n"
        "            _ => return Err(err(\"scheme\")),\n"
        "        };\n"
        "        let master: [u8; 32] = unhex_fixed(k[\"master\"].as_str().ok_or_else(|| err(\"master\"))?).map_err(err)?;\n"
        "        let tree = KeyTree::new(scheme, &master);\n"
        "        let (xw, ck) = tree.viewing_keys();\n"
        "        balance_inner_with(\n"
        "            &v, Some(xw), Some(ck), Resolver::Tree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,\n"
        "        )?\n"
        "    };",
        "balance_v2 flow_balance_tree dispatch",
    )
    p.write_text(s)
    return p


def patch_local_payment(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/local_payment_v2.rs"
    s = p.read_text()
    # Update DEFAULT_DOMAIN, DEFAULT_PROFILE, DEFAULT_RELEASE to V2-PIN-8 values.
    old_consts = (
        "pub const DEFAULT_DOMAIN: [u8; 32] = [0x55; 32];\n"
        f"pub const DEFAULT_PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_PROFILE)};\n"
        f"pub const DEFAULT_RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_RELEASE)};"
    )
    new_consts = (
        f"pub const DEFAULT_DOMAIN: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_DEPLOYMENT_DOMAIN)};\n"
        f"pub const DEFAULT_PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)};\n"
        f"pub const DEFAULT_RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)};"
    )
    s = once(s, old_consts, new_consts, "local_payment_v2 default PIN-8 constants")
    # PrepareInput24 adds auth_secret
    s = once(
        s,
        "    pub ckpt_seq: u64,\n    pub nk: Digest24,",
        "    pub ckpt_seq: u64,\n    pub auth_secret: Digest24,\n    pub nk: Digest24,",
        "PrepareInput24 auth_secret",
    )
    s = once(
        s,
        "    if !pure::owner_matches(&input.nk, input.owner) {",
        "    if !pure::owner_matches(&input.auth_secret, &input.nk, input.owner) {",
        "prepare_payment_core owner_matches",
    )
    s = once(
        s,
        "        input.nk,\n        input.in_val,",
        "        input.auth_secret,\n        input.nk,\n        input.in_val,",
        "prepare_payment_core prepare_24 call",
    )
    s = once(
        s,
        '    let nk = dg24(&input_v["key"])?;',
        '    let nk = dg24(&input_v["key"])?;\n    let auth_secret = dg24(&input_v["auth_secret"])?;',
        "parse_payment_24 auth_secret",
    )
    s = once(
        s,
        "        ckpt_seq,\n        nk,",
        "        ckpt_seq,\n        auth_secret,\n        nk,",
        "parse_payment_24 PrepareInput24 literal",
    )
    s = once(
        s,
        '    check_digest24_canonical(&input.nullifier_key, "input.nullifier_key")?;',
        '    check_digest24_canonical(&input.auth_secret, "input.auth_secret")?;\n'
        '    check_digest24_canonical(&input.nullifier_key, "input.nullifier_key")?;',
        "check_input_witness_canonical auth_secret",
    )
    # Update unit test in local_payment_v2.rs
    s = once(
        s,
        "        use aspis_statement::poseidon24::{derive_owner_key_24, note_commitment_24};\n"
        "        let mut nk = [M31(17); 10];\n"
        "        nk[0] = M31(nk0);\n"
        "        let salt = derive_deposit_salt_24(0, 0).unwrap();\n"
        "        let asset_id = M31(77);\n"
        "        let cm = note_commitment_24(&derive_owner_key_24(&nk), 1000, asset_id, &salt);",
        "        use aspis_statement::poseidon24::{derive_auth_key_24, note_commitment_24, split_owner};\n"
        "        let mut nk = [M31(17); 10];\n"
        "        nk[0] = M31(nk0);\n"
        "        let mut sk = [M31(29); 10];\n"
        "        sk[0] = M31((nk0.wrapping_add(7)) % aspis_core::field::P);\n"
        "        let ak = derive_auth_key_24(&sk);\n"
        "        let salt = derive_deposit_salt_24(0, 0).unwrap();\n"
        "        let asset_id = M31(77);\n"
        "        let cm = note_commitment_24(&split_owner(&ak, &nk), 1000, asset_id, &salt);",
        "local_payment_v2 test canonical_case owner",
    )
    s = once(
        s,
        "        let input = PairInputNoteWitness24 {\n"
        "            nullifier_key: nk,",
        "        let input = PairInputNoteWitness24 {\n"
        "            auth_secret: sk,\n"
        "            nullifier_key: nk,",
        "local_payment_v2 test input literal",
    )
    s = once(
        s,
        "        let chg = OutputNoteWitness24 {\n"
        "            owner_key: derive_owner_key_24(&nk),",
        "        let chg = OutputNoteWitness24 {\n"
        "            owner_key: split_owner(&ak, &nk),",
        "local_payment_v2 test chg owner",
    )
    p.write_text(s)
    return p


def patch_browser_keys(root: Path) -> Path:
    p = root / "v2-browser-wallet/src/browser_keys_v2.rs"
    patch = (HERE / "browser_keys_split_patch.rs").read_text()
    s = p.read_text()
    assert "pub fn keys_identity_split" not in s
    p.write_text(s + "\n" + patch)
    return p


def patch_browser_payment_and_cargo(root: Path) -> list[Path]:
    changed = []
    p = root / "v2-browser-wallet/src/browser_payment_v2.rs"
    s = p.read_text()
    assert "bench_split_prove" not in s
    p.write_text(s + "\n" + BENCH_SPLIT_PROVE_RS)
    changed.append(p)

    c = root / "v2-browser-wallet/Cargo.toml"
    cs = c.read_text()
    if "[features]" in cs:
        cs = once(cs, "[features]\n", "[features]\nbench-split = []\n", "v2-browser-wallet features")
    else:
        cs = cs + "\n[features]\nbench-split = []\n"
    c.write_text(cs)
    changed.append(c)
    return changed


def patch_wallet_v2_and_setup(root: Path) -> list[Path]:
    changed = []
    wp = root / "v2-browser-wallet/src/bin/wallet_v2.rs"
    if wp.is_file():
        s = wp.read_text()
        s = once(
            s,
            "compute_note_commitment_24, construct_transfer_outputs_24, construct_withdrawal_change_24,",
            "compute_note_commitment_24, construct_transfer_outputs_split_24, construct_withdrawal_change_split_24,",
            "wallet_v2 imports",
        )
        s = once(
            s,
            "let chg = construct_withdrawal_change_24(&nk_d, &input_salt_d, &nk_d, change_val, asset_id)",
            "let ak_d = aspis_statement::poseidon24::derive_auth_key_24(&nk_d);\n"
            "                let chg = construct_withdrawal_change_split_24(&nk_d, &input_salt_d, &ak_d, &nk_d, change_val, asset_id)",
            "wallet_v2 withdraw change",
        )
        s = once(
            s,
            "let (rcp, chg) = construct_transfer_outputs_24(&nk_d, &input_salt_d, &rcp_owner_d, amount, &nk_d, change_val, asset_id)",
            "let ak_d = aspis_statement::poseidon24::derive_auth_key_24(&nk_d);\n"
            "        let (rcp, chg) = construct_transfer_outputs_split_24(&nk_d, &input_salt_d, &rcp_owner_d, amount, &ak_d, &nk_d, change_val, asset_id)",
            "wallet_v2 transfer outputs",
        )
        s = once(
            s,
            '    cfg["input"] = input_note.clone();',
            '    let mut in_with_auth = input_note.clone();\n'
            '    in_with_auth["auth_secret"] = in_with_auth["key"].clone();\n'
            '    cfg["input"] = in_with_auth;',
            "wallet_v2 auth_secret",
        )
        wp.write_text(s)
        changed.append(wp)

    sp = root / "v2-wallet-service/src/bin/setup_v2.rs"
    if sp.is_file():
        s = sp.read_text()
        s = once(
            s,
            "const DOMAIN: [u8; 32] = [0x55; 32];\n"
            "const POLICY_BINDING: [u8; 32] = [7; 32];\n"
            "const MIN_DELAY_SLOTS: u64 = 10;\n"
            f"const PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_PROFILE)};\n"
            f"const RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_RELEASE)};",
            f"const DOMAIN: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_DEPLOYMENT_DOMAIN)};\n"
            "const POLICY_BINDING: [u8; 32] = [7; 32];\n"
            "const MIN_DELAY_SLOTS: u64 = 10;\n"
            f"const PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)};\n"
            f"const RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)};",
            "setup_v2 PIN-8 domain/profile/release",
        )
        s = once(
            s,
            "decode_digest24_canonical, derive_deposit_salt_24, derive_owner_key_24, note_commitment_24,",
            "decode_digest24_canonical, derive_auth_key_24, derive_deposit_salt_24, note_commitment_24, split_owner,",
            "setup_v2 imports",
        )
        s = once(
            s,
            "let owner = derive_owner_key_24(&nk);",
            "let sk = rng.digest24();\n        let owner = split_owner(&derive_auth_key_24(&sk), &nk);",
            "setup_v2 split owner",
        )
        sp.write_text(s)
        changed.append(sp)

    rp = root / "v2-wallet-service/src/bin/relayer_v2.rs"
    if rp.is_file():
        s = rp.read_text()
        s = once(
            s,
            "const DEFAULT_DOMAIN: [u8; 32] = [0x55; 32];\n"
            f"const DEFAULT_PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_PROFILE)};\n"
            f"const DEFAULT_RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN5_SALTED_RELEASE)};",
            f"const DEFAULT_DOMAIN: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_DEPLOYMENT_DOMAIN)};\n"
            f"const DEFAULT_PROFILE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_PROFILE)};\n"
            f"const DEFAULT_RELEASE: [u8; 32] = {pin8_ov.fmt_u8_32(pin8_ov.PIN8_SALTED_RELEASE)};",
            "relayer_v2 PIN-8 default domain/profile/release",
        )
        rp.write_text(s)
        changed.append(rp)
    return changed


def patch_browser_web(root: Path, wasm_integrity: str | None) -> list[Path]:
    changed = []

    # 1. modes.js: accept aspisfvk2: and aspisivk2: for watch-only mode.
    mp = root / "v2-browser-wallet/web/modes.js"
    ms = mp.read_text()
    ms = once(
        ms,
        "    const ta=el('textarea',{rows:3,autocomplete:'off',spellcheck:false,placeholder:'aspisivk1:…'}),msg=el('p',{className:'line',role:'status'});\n"
        "    panel.replaceChildren(el('h3',{textContent:'Watch-only'}),el('p',{className:'line',textContent:'Paste an incoming viewing key. This wallet shows payments received at the listed addresses. It cannot send, and it cannot tell which of them were already spent.'}),ta,msg,btn('Open',()=>{const v=ta.value.trim();if(!/^aspisivk1:/.test(v)){msg.textContent='That is not an incoming viewing key.';return;}resolve({mode:'watch',ivk:v});}));",
        "    const ta=el('textarea',{rows:3,autocomplete:'off',spellcheck:false,placeholder:'aspisfvk2:… or aspisivk2:…'}),msg=el('p',{className:'line',role:'status'});\n"
        "    panel.replaceChildren(el('h3',{textContent:'Watch-only'}),el('p',{className:'line',textContent:'Paste a full viewing key (aspisfvk2:) to track all incoming payments and spends by nullifier and issue addresses, or an incoming viewing key (aspisivk2:) to track incoming payments only. Watch-only wallets cannot send.'}),ta,msg,btn('Open',()=>{const v=ta.value.trim();if(!/^(aspisfvk2|aspisivk2):/.test(v)){msg.textContent='Enter a V2-PIN-8 viewing key (aspisfvk2: or aspisivk2:).';return;}resolve({mode:'watch',ivk:v});}));",
        "modes.js watchFlow",
    )
    mp.write_text(ms)
    changed.append(mp)

    # 2. balance.js: forward vk into flow_balance_tree
    bp = root / "v2-browser-wallet/web/balance.js"
    bs = bp.read_text()
    bs = once(
        bs,
        "const keys={...(scanState.ivk?{ivk:scanState.ivk}:{scheme:scanState.scheme,master:scanState.master}),high_water:scanState.high_water||0,unresolved:scanState.unresolved||[],payees:scanState.payees||[],sent:scanState.sent||{}};",
        "const keys={...(scanState.vk?{vk:scanState.vk}:scanState.ivk?{ivk:scanState.ivk}:{scheme:scanState.scheme,master:scanState.master}),high_water:scanState.high_water||0,unresolved:scanState.unresolved||[],payees:scanState.payees||[],sent:scanState.sent||{}};",
        "balance.js vk forward",
    )
    bp.write_text(bs)
    changed.append(bp)

    # 3. page.js: use split key tree (scoped to pool_account + domain), FVK/IVK export & issue
    pp = root / "v2-browser-wallet/web/page.js"
    ps = pp.read_text()
    ps = once(
        ps,
        "keys_identity,keys_identity_watch,keys_account_master,keys_export_ivk,keys_export_fvk,keys_issue_address,",
        "keys_identity_split,keys_identity_watch_split,keys_account_master,keys_export_ivk_split,keys_export_fvk_split,keys_issue_address_split,",
        "page.js imports",
    )
    ps = once(
        ps,
        " const am=keys_account_master(keyState.master,n);\n"
        " return {identity:JSON.parse(keys_identity(am,'tree-v1',0)),sol:n?bridge_public(unhex(keys_account_master(keyState.master,1000000+n))):null};",
        " const am=keys_account_master(keyState.master,n);\n"
        " const d=config.deployment;\n"
        " return {identity:JSON.parse(keys_identity_split(am,d.pool_account,d.domain,0)),sol:n?bridge_public(unhex(keys_account_master(keyState.master,1000000+n))):null};",
        "page.js deriveAccount",
    )
    ps = once(
        ps,
        " if(keyState.mode==='watch'){accounts.push(JSON.parse(keys_identity_watch(keyState.ivk,0)));sol.push(null);window.v2Accounts=publicAccounts();return;}",
        " if(keyState.mode==='watch'){const d=config.deployment;accounts.push(JSON.parse(keys_identity_watch_split(keyState.ivk,d.pool_account,d.domain,0)));sol.push(null);window.v2Accounts=publicAccounts();return;}",
        "page.js deriveAccounts watch",
    )
    ps = once(
        ps,
        " $('#export-ivk').onclick=()=>{out.value=keys_export_ivk(accounts[0].master,'tree-v1',64);out.hidden=false;note.textContent='This viewing key shows what this wallet receives. It cannot spend. Anyone who has it can see your incoming payments.';};\n"
        " $('#migrate').onclick=()=>migrateToNewWallet();\n"
        " $('#export-fvk').onclick=()=>{out.value=keys_export_fvk(accounts[0].master,'tree-v1',64);out.hidden=false;note.textContent='This full viewing key shows what this wallet receives and sends, with amounts. It cannot spend and does not show who was paid. Anyone who has it can see your balance and activity.';};\n"
        " $('#issue-address').onclick=()=>{\n"
        "  const slot='v2-issue-'+accounts[0].owner.slice(0,16);let k=Number(localStorage.getItem(slot)||0);\n"
        "  try{const a=JSON.parse(keys_issue_address(keyState.ivk,k));localStorage.setItem(slot,String(k+1));out.value=a.address;out.hidden=false;window.v2Issued=[...(window.v2Issued||[]),a];note.textContent=`Receiving address ${k+1} (${a.remaining} left in this viewing key). The wallet that owns this key finds payments sent to it.`;}\n"
        "  catch(e){note.textContent=String(e).replace(/^\"|\"$/g,'');}\n"
        " };",
        " $('#export-ivk').onclick=()=>{const d=config.deployment;out.value=keys_export_ivk_split(accounts[0].master,d.pool_account,d.domain,64,64);out.hidden=false;note.textContent='This incoming viewing key (aspisivk2:) shows incoming payments at the listed addresses. It cannot spend or detect spends.';};\n"
        " $('#migrate').onclick=()=>migrateToNewWallet();\n"
        " $('#export-fvk').onclick=()=>{const d=config.deployment;out.value=keys_export_fvk_split(accounts[0].master,d.pool_account,d.domain);out.hidden=false;note.textContent='This full viewing key (aspisfvk2:) detects every incoming payment and every spend by nullifier and can issue receiving addresses. It cannot spend.';};\n"
        " $('#issue-address').onclick=()=>{\n"
        "  const d=config.deployment,slot='v2-issue-'+accounts[0].owner.slice(0,16);let k=Number(localStorage.getItem(slot)||0);\n"
        "  try{const a=JSON.parse(keys_issue_address_split(keyState.ivk,d.pool_account,d.domain,k));localStorage.setItem(slot,String(k+1));out.value=a.address;out.hidden=false;window.v2Issued=[...(window.v2Issued||[]),a];note.textContent=`Receiving address ${k+1} (${a.remaining} left in this viewing key). The wallet that owns this key finds payments sent to it.`;}\n"
        "  catch(e){note.textContent=String(e).replace(/^\"|\"$/g,'');}\n"
        " };",
        "page.js export/issue",
    )
    ps = once(
        ps,
        " const idn=JSON.parse(keys_identity(master,'tree-v1',0));",
        " const idn=JSON.parse(keys_identity_split(master,config.deployment.pool_account,config.deployment.domain,0));",
        "page.js migrate",
    )
    pp.write_text(ps)
    changed.append(pp)

    # 4. flow-worker.js (R15 base preserved; only key/output/auth_secret calls updated to split-v1)
    fp = root / "v2-browser-wallet/web/flow-worker.js"
    fs_txt = fp.read_text()
    fs_txt = once(
        fs_txt,
        "  if(k==='key')continue;",
        "  if(k==='key'||k==='auth_secret')continue;",
        "flow-worker stripSpendingKey auth_secret",
    )
    fs_txt = once(
        fs_txt,
        "flow_notes_keyed,flow_change_keyed,flow_deposit,keys_note_nk,keys_tag_key,keys_change_nk,keys_pick_uniform,keys_owner_table,",
        "flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,",
        "flow-worker imports",
    )
    fs_txt = once(
        fs_txt,
        "    const nkFor=note=>tree?keys_note_nk(identity.master,identity.scheme,JSON.stringify(note),windowTop()):identity.key;\n"
        "    const changeNkFor=(nk,salt)=>tree?keys_change_nk(identity.master,identity.scheme,nk,salt):identity.key;",
        "    const splitPool=identity.pool_account||d.pool_account;\n"
        "    const splitDom=identity.domain||d.domain;\n"
        "    const authSecretFor=()=>keys_auth_secret_split(identity.master,splitPool,splitDom);\n"
        "    const nkFor=note=>keys_note_nk_split(identity.master,splitPool,splitDom,JSON.stringify(note),windowTop());\n"
        "    const changeNkFor=(nk,salt)=>JSON.parse(keys_change_nk_split(identity.master,splitPool,splitDom,nk,salt)).nk;",
        "flow-worker key helpers",
    )
    fs_txt = once(
        fs_txt,
        "      if(tree){const sv=scanSaved();scanState=identity.watch_only?{ivk:identity.ivk,high_water:sv.high_water,unresolved:sv.unresolved}:{scheme:identity.scheme,master:identity.master,high_water:sv.high_water,unresolved:sv.unresolved,payees:secretBridge.load(skey+'-payees')||[],sent:secretBridge.load(skey+'-sentlog')||{}};}",
        "      if(tree){const sv=scanSaved();scanState=identity.watch_only?{vk:identity.vk||identity.ivk,high_water:sv.high_water,unresolved:sv.unresolved}:{scheme:'split-v1',master:identity.master,high_water:sv.high_water,unresolved:sv.unresolved,payees:secretBridge.load(skey+'-payees')||[],sent:secretBridge.load(skey+'-sentlog')||{}};}",
        "flow-worker scanState",
    )
    fs_txt = once(
        fs_txt,
        "     if(tree&&!watch&&['payment','withdrawal'].includes(data.step)){const tk=keys_tag_key(identity.master,identity.scheme);if(tk)v.spent_tag_key=tk;}\n",
        "",
        "flow-worker drop legacy spend tag",
    )
    fs_txt = once(
        fs_txt,
        "       depOwner=JSON.parse(keys_owner_table(identity.master,identity.scheme,d+1))[d];",
        "       depOwner=JSON.parse(keys_owner_table_split(identity.master,splitPool,splitDom,d+1))[d];",
        "flow-worker deposit owner",
    )
    fs_txt = once(
        fs_txt,
        "       const nk=nkFor(own);\n"
        "       const fresh=JSON.parse(flow_notes_keyed((data.recipient||v.recipient_identity||identity).owner,own.value,data.amount,fee.amount,nk,own.salt,changeNkFor(nk,own.salt),assetId));\n"
        "       Object.assign(v,{input:{...own,key:nk},recipient:fresh.recipient,change:fresh.change});",
        "       const nk=nkFor(own);\n"
        "       const sk=authSecretFor();\n"
        "       const fresh=JSON.parse(flow_notes_split((data.recipient||v.recipient_identity||identity).owner,own.value,data.amount,fee.amount,nk,own.salt,identity.ak,changeNkFor(nk,own.salt),assetId));\n"
        "       Object.assign(v,{input:{...own,key:nk,auth_secret:sk},recipient:fresh.recipient,change:fresh.change});",
        "flow-worker payment split",
    )
    fs_txt = once(
        fs_txt,
        "       const wnk=nkFor(note);\n"
        "       const change=withdrawChangeFor(secretBridge,skey,note,changeValue,()=>JSON.parse(flow_change_keyed(changeValue,wnk,note.salt,changeNkFor(wnk,note.salt),assetId)));\n"
        "       Object.assign(v,{input:{...note,key:wnk},recipient:note,change,withdrawal:true,amount:data.amount});",
        "       const wnk=nkFor(note);\n"
        "       const wsk=authSecretFor();\n"
        "       const change=withdrawChangeFor(secretBridge,skey,note,changeValue,()=>JSON.parse(flow_change_split(changeValue,wnk,note.salt,identity.ak,changeNkFor(wnk,note.salt),assetId)));\n"
        "       Object.assign(v,{input:{...note,key:wnk,auth_secret:wsk},recipient:note,change,withdrawal:true,amount:data.amount});",
        "flow-worker withdrawal split",
    )
    if wasm_integrity is not None:
        import re
        m = re.search(r"WASM_INTEGRITY='sha256-[A-Za-z0-9+/=]+'", fs_txt)
        assert m, "missing WASM_INTEGRITY in flow-worker.js"
        fs_txt = fs_txt[: m.start()] + f"WASM_INTEGRITY='{wasm_integrity}'" + fs_txt[m.end() :]
    fp.write_text(fs_txt)
    changed.append(fp)
    return changed


def patch_cli_wallet(root: Path) -> Path:
    p = root / "docs/v2-128/cli-wallet/src/main.rs"
    s = p.read_text()
    # 1. Imports
    s = once(
        s,
        "        argon2_stretch, decode_ivk, encode_ivk, generate_passphrase, master_from_signature_and_password,\n"
        "        master_to_mnemonic, mnemonic_to_master, passphrase_acceptable, pick_uniform_sufficient,\n"
        "        random_master, KeyScheme, KeyTree, NoteKeyRef, OwnerTable, ViewKeys, GAP_LIMIT,\n"
        "        IVK_DEFAULT_OWNERS, IVK_DEFAULT_ISSUE,",
        "        argon2_stretch, decode_ivk, decode_split_vk, encode_ivk, generate_passphrase,\n"
        "        master_from_signature_and_password, master_to_mnemonic, mnemonic_to_master,\n"
        "        passphrase_acceptable, pick_uniform_sufficient, random_master, KeyScheme, KeyTree,\n"
        "        NoteKeyRef, OwnerTable, SplitKeyTree, SplitViewKeys, ViewKeys, FVK2_PREFIX, GAP_LIMIT,\n"
        "        IVK2_PREFIX, IVK_DEFAULT_OWNERS, IVK_DEFAULT_ISSUE,",
        "cli imports keys_v2",
    )
    s = once(
        s,
        "        compute_note_commitment_24, construct_transfer_outputs_24, construct_withdrawal_change_24,\n"
        "        derive_deposit_salt_24, derive_note_nullifier_24,\n"
        "        note_matches_spending_key_24, owner_key_from_nullifier_key_24, NoteOpening24,\n"
        "        DIGEST24_BYTES,",
        "        compute_note_commitment_24, construct_transfer_outputs_24,\n"
        "        construct_transfer_outputs_split_24, construct_withdrawal_change_24,\n"
        "        construct_withdrawal_change_split_24, derive_deposit_salt_24, derive_note_nullifier_24,\n"
        "        note_matches_spending_key_24, owner_key_from_nullifier_key_24, NoteOpening24,\n"
        "        DIGEST24_BYTES,",
        "cli imports note_format_v2",
    )
    # 2. Keys enum + WalletIdentity split support
    s = once(
        s,
        "    /// Incoming viewing key: decrypts and shows received notes, cannot spend.\n"
        "    Watch(ViewKeys),\n"
        "}",
        "    /// Incoming viewing key: decrypts and shows received notes, cannot spend.\n"
        "    Watch(ViewKeys),\n"
        "    /// V2-PIN-8 split-key spending tree scoped to `(pool_account, domain)`.\n"
        "    SplitTree(SplitKeyTree),\n"
        "    /// V2-PIN-8 split-key watch-only wallet (`aspisfvk2:` detects every spend by nullifier; `aspisivk2:` incoming only).\n"
        "    SplitWatch(SplitViewKeys),\n"
        "}",
        "cli Keys enum",
    )
    s = once(
        s,
        "            Keys::Watch(v) => (\n"
        "                v.xwing_sk(),\n"
        "                v.change_note_key(),\n"
        "                *v.owners.first().ok_or(\"viewing key carries no owners\")?,\n"
        "            ),\n"
        "        };",
        "            Keys::Watch(v) => (\n"
        "                v.xwing_sk(),\n"
        "                v.change_note_key(),\n"
        "                *v.owners.first().ok_or(\"viewing key carries no owners\")?,\n"
        "            ),\n"
        "            Keys::SplitTree(t) => {\n"
        "                let (x, c) = t.viewing_keys();\n"
        "                (x, c, t.owner_deposit(0).map_err(|e| format!(\"{e:?}\"))?)\n"
        "            }\n"
        "            Keys::SplitWatch(v) => {\n"
        "                let a0 = v.address_deposit(0).map_err(|e| format!(\"{e:?}\"))?;\n"
        "                (v.xwing_sk(), v.local_seal_key(), *a0.owner_key())\n"
        "            }\n"
        "        };",
        "cli from_keys",
    )
    s = once(
        s,
        "    fn is_watch_only(&self) -> bool {\n"
        "        matches!(self.keys, Keys::Watch(_))\n"
        "    }",
        "    fn from_split_master(\n"
        "        master_seed: &[u8; 32],\n"
        "        pool_account: [u8; 32],\n"
        "        domain: [u8; 32],\n"
        "        mode: &str,\n"
        "        pool: &str,\n"
        "        mint: &str,\n"
        "    ) -> Result<Self, String> {\n"
        "        Self::from_keys(\n"
        "            Keys::SplitTree(SplitKeyTree::new(master_seed, pool_account, domain)),\n"
        "            mode,\n"
        "            pool,\n"
        "            mint,\n"
        "        )\n"
        "    }\n\n"
        "    fn is_watch_only(&self) -> bool {\n"
        "        matches!(self.keys, Keys::Watch(_) | Keys::SplitWatch(_))\n"
        "    }\n\n"
        "    fn is_split_fvk_watch(&self) -> bool {\n"
        "        matches!(self.keys, Keys::SplitWatch(SplitViewKeys::Full(_)))\n"
        "    }\n\n"
        "    fn is_split_ivk_watch(&self) -> bool {\n"
        "        matches!(self.keys, Keys::SplitWatch(SplitViewKeys::Incoming(_)))\n"
        "    }\n\n"
        "    fn onchain_change_key(&self) -> Result<Option<ChangeNoteKey>, String> {\n"
        "        match &self.keys {\n"
        "            Keys::SplitWatch(v) => Ok(v.onchain_change_key()),\n"
        "            _ => Ok(Some(self.change_key()?)),\n"
        "        }\n"
        "    }\n\n"
        "    fn auth_secret(&self) -> Result<Digest24, String> {\n"
        "        match &self.keys {\n"
        "            Keys::SplitTree(t) => Ok(t.auth_secret()),\n"
        "            _ => Err(\"wallet does not hold a V2-PIN-8 split authentication secret\".into()),\n"
        "        }\n"
        "    }\n\n"
        "    fn auth_key(&self) -> Result<Digest24, String> {\n"
        "        match &self.keys {\n"
        "            Keys::SplitTree(t) => Ok(t.auth_key()),\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(f)) => Ok(f.ak_digest()),\n"
        "            _ => Err(\"wallet does not hold a V2-PIN-8 authentication key\".into()),\n"
        "        }\n"
        "    }",
        "cli WalletIdentity helpers",
    )
    s = once(
        s,
        "    fn scheme_tag(&self) -> &'static str {\n"
        "        match &self.keys {\n"
        "            Keys::Tree(t) => t.scheme_tag(),\n"
        "            Keys::LegacyFixed { .. } => \"legacy-keys\",\n"
        "            Keys::Watch(_) => \"watch\",\n"
        "        }\n"
        "    }",
        "    fn scheme_tag(&self) -> &'static str {\n"
        "        match &self.keys {\n"
        "            Keys::Tree(t) => t.scheme_tag(),\n"
        "            Keys::LegacyFixed { .. } => \"legacy-keys\",\n"
        "            Keys::Watch(_) => \"watch\",\n"
        "            Keys::SplitTree(_) => \"split-v1\",\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(_)) => \"split-watch-fvk\",\n"
        "            Keys::SplitWatch(SplitViewKeys::Incoming(_)) => \"split-watch-ivk\",\n"
        "        }\n"
        "    }",
        "cli scheme_tag",
    )
    s = once(
        s,
        '        let mut doc = json!({\n'
        '            "version": 3,\n'
        '            "note_format": "v2-pin5",\n'
        '            "scheme": self.scheme_tag(),\n'
        '            "mode": self.mode,\n'
        '            "pool": self.pool,\n'
        '            "mint": self.mint,\n'
        '        });\n'
        '        match &self.keys {\n'
        '            Keys::Tree(t) => doc["master"] = json!(hex(t.master_bytes())),\n'
        '            Keys::Watch(v) => {\n'
        '                doc["ivk"] = json!(encode_ivk(v).map_err(|e| format!("{e:?}"))?);\n'
        '            }\n'
        '            Keys::LegacyFixed { .. } => return Err("legacy fixed identity is read-only".into()),\n'
        '        }',
        '        let mut doc = json!({\n'
        '            "version": 4,\n'
        '            "note_format": "v2-pin8",\n'
        '            "scheme": self.scheme_tag(),\n'
        '            "mode": self.mode,\n'
        '            "pool": self.pool,\n'
        '            "mint": self.mint,\n'
        '        });\n'
        '        match &self.keys {\n'
        '            Keys::Tree(t) => doc["master"] = json!(hex(t.master_bytes())),\n'
        '            Keys::Watch(v) => {\n'
        '                doc["ivk"] = json!(encode_ivk(v).map_err(|e| format!("{e:?}"))?);\n'
        '            }\n'
        '            Keys::SplitTree(t) => {\n'
        '                doc["master"] = json!(hex(t.account_bytes()));\n'
        '                doc["pool_account"] = json!(hex(t.pool()));\n'
        '                doc["domain"] = json!(hex(t.domain()));\n'
        '            }\n'
        '            Keys::SplitWatch(v) => {\n'
        '                doc["vk"] = json!(v.encode().map_err(|e| format!("{e:?}"))?);\n'
        '            }\n'
        '            Keys::LegacyFixed { .. } => return Err("legacy fixed identity is read-only".into()),\n'
        '        }',
        "cli to_json_bytes",
    )
    s = once(
        s,
        "        match v.get(\"version\").and_then(Value::as_u64) {\n"
        "            Some(3) => {",
        "        match v.get(\"version\").and_then(Value::as_u64) {\n"
        "            Some(4) => {\n"
        "                let mode = s(\"mode\")?;\n"
        "                match s(\"scheme\")?.as_str() {\n"
        "                    \"split-v1\" => {\n"
        "                        let master: [u8; 32] = unhex_fixed(&s(\"master\")?)?;\n"
        "                        let pool_acct: [u8; 32] = unhex_fixed(&s(\"pool_account\")?)?;\n"
        "                        let domain: [u8; 32] = unhex_fixed(&s(\"domain\")?)?;\n"
        "                        Self::from_split_master(&master, pool_acct, domain, &mode, &pool, &mint)\n"
        "                    }\n"
        "                    \"split-watch-fvk\" | \"split-watch-ivk\" => {\n"
        "                        let vk = decode_split_vk(&s(\"vk\")?).map_err(|e| format!(\"{e:?}\"))?;\n"
        "                        Self::from_keys(Keys::SplitWatch(vk), &mode, &pool, &mint)\n"
        "                    }\n"
        "                    other => Err(format!(\"unsupported v4 identity scheme {other}\")),\n"
        "                }\n"
        "            }\n"
        "            Some(3) => {",
        "cli load_encrypted v4",
    )
    s = once(s, '"note_format": "v2-pin5",', '"note_format": "v2-pin8",', "cli public_json note_format")
    s = once(
        s,
        "            Keys::Watch(v) => v.address(d as usize).map_err(|e| format!(\"{e:?}\")),",
        "            Keys::Watch(v) => v.address(d as usize).map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::SplitTree(t) => t.address_deposit(d).map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::SplitWatch(v) => v.address_deposit(d).map_err(|e| format!(\"{e:?}\")),",
        "cli address_at",
    )
    s = once(
        s,
        "    fn can_derive_more_addresses(&self) -> bool {\n"
        "        matches!(&self.keys, Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1)\n"
        "    }",
        "    fn can_derive_more_addresses(&self) -> bool {\n"
        "        matches!(&self.keys, Keys::SplitTree(_)) || matches!(&self.keys, Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1)\n"
        "    }",
        "cli can_derive_more_addresses",
    )
    s = once(
        s,
        "            Keys::Watch(v) => v.owner_table(),",
        "            Keys::Watch(v) => v.owner_table(),\n"
        "            Keys::SplitTree(t) => t.owner_table(GAP_LIMIT + 1),\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.owner_table(GAP_LIMIT + 1, IVK_DEFAULT_ISSUE),\n"
        "            Keys::SplitWatch(SplitViewKeys::Incoming(i)) => i.owner_table(),",
        "cli owner_table",
    )
    s = once(
        s,
        "            Keys::Watch(_) => None,\n"
        "        }",
        "            Keys::SplitTree(t) => t.resolve(opening, table).map(|(r, nk)| (\n"
        "                match r {\n"
        "                    NoteKeyRef::Address(d) => format!(\"addr:{d}\"),\n"
        "                    NoteKeyRef::Issue(k) => format!(\"issue:{k}\"),\n"
        "                    NoteKeyRef::Change => \"chg\".to_string(),\n"
        "                    NoteKeyRef::Legacy => \"legacy\".to_string(),\n"
        "                },\n"
        "                nk,\n"
        "            )),\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.resolve(opening, table).map(|(r, nk)| (\n"
        "                match r {\n"
        "                    NoteKeyRef::Address(d) => format!(\"addr:{d}\"),\n"
        "                    NoteKeyRef::Issue(k) => format!(\"issue:{k}\"),\n"
        "                    NoteKeyRef::Change => \"chg\".to_string(),\n"
        "                    NoteKeyRef::Legacy => \"legacy\".to_string(),\n"
        "                },\n"
        "                nk,\n"
        "            )),\n"
        "            Keys::Watch(_) | Keys::SplitWatch(SplitViewKeys::Incoming(_)) => None,\n"
        "        }",
        "cli resolve_nk",
    )
    s = once(
        s,
        "            Keys::Watch(_) => Err(\"watch-only\".into()),",
        "            Keys::SplitTree(t) => Ok(t.change_nk_for_spend(input_nk, input_salt).0),\n"
        "            Keys::Watch(_) | Keys::SplitWatch(_) => Err(\"watch-only\".into()),",
        "cli change_nk",
    )
    s = once(
        s,
        "            Keys::Tree(t) => t.export_ivk(n_owners).map_err(|e| format!(\"{e:?}\")),",
        "            Keys::SplitTree(t) => t.export_ivk(n_owners, IVK_DEFAULT_ISSUE).map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.export_ivk(n_owners, IVK_DEFAULT_ISSUE).map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::SplitWatch(SplitViewKeys::Incoming(i)) => i.encode().map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::Tree(t) => t.export_ivk(n_owners).map_err(|e| format!(\"{e:?}\")),",
        "cli export_ivk",
    )
    s = once(
        s,
        "            Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1 => {\n"
        "                t.export_fvk(n_owners).map_err(|e| format!(\"{e:?}\"))\n"
        "            }",
        "            Keys::SplitTree(t) => t.export_fvk().map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::SplitWatch(SplitViewKeys::Full(f)) => f.encode().map_err(|e| format!(\"{e:?}\")),\n"
        "            Keys::Tree(t) if t.scheme() == KeyScheme::TreeV1 => {\n"
        "                t.export_fvk(n_owners).map_err(|e| format!(\"{e:?}\"))\n"
        "            }",
        "cli export_fvk",
    )
    # 3. cmd_scan_inner: change_key optional for IVK, and SplitWatch(Full) computes exact nullifier!
    s = once(
        s,
        "    let change_key = id.change_key()?;",
        "    let change_key = id.onchain_change_key()?;",
        "cli scan onchain_change_key",
    )
    s = once(
        s,
        "                match scan_note_24_resilient(Some(&xw_sk), Some(&change_key), &ctx, &payload) {",
        "                match scan_note_24_resilient(Some(&xw_sk), change_key.as_ref(), &ctx, &payload) {",
        "cli scan change_key as_ref",
    )
    s = once(
        s,
        "    if let Keys::Tree(t) = &id.keys {\n"
        "        table.extend_for(t, high_water);\n"
        "    }",
        "    match &id.keys {\n"
        "        Keys::Tree(t) => table.extend_for(t, high_water),\n"
        "        Keys::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, high_water),\n"
        "        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, high_water),\n"
        "        _ => {}\n"
        "    }",
        "cli scan extend high_water",
    )
    s = once(
        s,
        "            let (key_ref, nf_bytes): (String, [u8; DIGEST24_BYTES]) = if watch_only {\n"
        "                let ours = c.change_kind\n"
        "                    || table.index_of(c.opening.owner_key_bytes()).is_some()\n"
        "                    || table.issue_index_of(c.opening.owner_key_bytes()).is_some();\n"
        "                if !ours {\n"
        "                    continue;\n"
        "                }\n"
        "                if let Some(i) = table.index_of(c.opening.owner_key_bytes()) {\n"
        "                    high_water = high_water.max(i);\n"
        "                }\n"
        "                (\"watch\".to_string(), c.cm)\n"
        "            } else if let Some((kr, nk)) = id.resolve_nk(&c.opening, &table) {\n"
        "                if let Some(rest) = kr.strip_prefix(\"addr:\") {\n"
        "                    let dd: u32 = rest.parse().unwrap_or(0);\n"
        "                    high_water = high_water.max(dd);\n"
        "                    if let Keys::Tree(t) = &id.keys {\n"
        "                        table.extend_for(t, dd);\n"
        "                    }\n"
        "                }\n"
        "                if let Some(rest) = kr.strip_prefix(\"issue:\") {\n"
        "                    let kk: u32 = rest.parse().unwrap_or(0);\n"
        "                    if let Keys::Tree(t) = &id.keys {\n"
        "                        table.extend_issue_for(t, kk);\n"
        "                    }\n"
        "                }\n"
        "                let nf = derive_note_nullifier_24(&nk, &c.opening.salt());\n"
        "                (kr, encode_digest24_canonical(&nf))",
        "            let (key_ref, nf_bytes): (String, [u8; DIGEST24_BYTES]) = if watch_only && !id.is_split_fvk_watch() {\n"
        "                let ours = (!id.is_split_ivk_watch() && c.change_kind)\n"
        "                    || table.index_of(c.opening.owner_key_bytes()).is_some()\n"
        "                    || table.issue_index_of(c.opening.owner_key_bytes()).is_some();\n"
        "                if !ours {\n"
        "                    continue;\n"
        "                }\n"
        "                if let Some(i) = table.index_of(c.opening.owner_key_bytes()) {\n"
        "                    high_water = high_water.max(i);\n"
        "                }\n"
        "                (\"watch\".to_string(), c.cm)\n"
        "            } else if let Some((kr, nk)) = id.resolve_nk(&c.opening, &table) {\n"
        "                if let Some(rest) = kr.strip_prefix(\"addr:\") {\n"
        "                    let dd: u32 = rest.parse().unwrap_or(0);\n"
        "                    high_water = high_water.max(dd);\n"
        "                    match &id.keys {\n"
        "                        Keys::Tree(t) => table.extend_for(t, dd),\n"
        "                        Keys::SplitTree(t) => t.full_viewing_key().extend_deposit_table(&mut table, dd),\n"
        "                        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_deposit_table(&mut table, dd),\n"
        "                        _ => {}\n"
        "                    }\n"
        "                }\n"
        "                if let Some(rest) = kr.strip_prefix(\"issue:\") {\n"
        "                    let kk: u32 = rest.parse().unwrap_or(0);\n"
        "                    match &id.keys {\n"
        "                        Keys::Tree(t) => table.extend_issue_for(t, kk),\n"
        "                        Keys::SplitTree(t) => t.full_viewing_key().extend_issue_table(&mut table, kk),\n"
        "                        Keys::SplitWatch(SplitViewKeys::Full(f)) => f.extend_issue_table(&mut table, kk),\n"
        "                        _ => {}\n"
        "                    }\n"
        "                }\n"
        "                let nf = derive_note_nullifier_24(&nk, &c.opening.salt());\n"
        "                (kr, encode_digest24_canonical(&nf))",
        "cli scan split FVK nullifier recomputation",
    )
    s = once(
        s,
        '    if watch_only {\n'
        '        out["spent_status"] = json!(if id.tag_key().is_some() {\n'
        '            "tracked through spend tags (full viewing key)"\n'
        '        } else {\n'
        '            "unknown (incoming viewing key)"\n'
        '        });\n'
        '    }',
        '    if watch_only {\n'
        '        out["spent_status"] = json!(if id.is_split_fvk_watch() {\n'
        '            "tracked by nullifier (full viewing key)"\n'
        '        } else if id.tag_key().is_some() {\n'
        '            "tracked through spend tags (full viewing key)"\n'
        '        } else {\n'
        '            "unknown (incoming viewing key)"\n'
        '        });\n'
        '    }',
        "cli scan spent_status",
    )
    # 4. spend_table helper for SplitTree / SplitWatch
    s = once(
        s,
        "    if let Keys::Tree(tree) = &id.keys {\n"
        "        t.extend_for(tree, store[\"address_high_water\"].as_u64().unwrap_or(0) as u32);\n"
        "        for n in store[\"recovered_notes\"].as_array().into_iter().flatten() {\n"
        "            if let Some(k) = n[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                t.extend_issue_for(tree, k.parse().unwrap_or(0));\n"
        "            }\n"
        "        }\n"
        "    }",
        "    let hw = store[\"address_high_water\"].as_u64().unwrap_or(0) as u32;\n"
        "    match &id.keys {\n"
        "        Keys::Tree(tree) => {\n"
        "            t.extend_for(tree, hw);\n"
        "            for n in store[\"recovered_notes\"].as_array().into_iter().flatten() {\n"
        "                if let Some(k) = n[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                    t.extend_issue_for(tree, k.parse().unwrap_or(0));\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "        Keys::SplitTree(tree) => {\n"
        "            let fvk = tree.full_viewing_key();\n"
        "            fvk.extend_deposit_table(&mut t, hw);\n"
        "            for n in store[\"recovered_notes\"].as_array().into_iter().flatten() {\n"
        "                if let Some(k) = n[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                    fvk.extend_issue_table(&mut t, k.parse().unwrap_or(0));\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "        Keys::SplitWatch(SplitViewKeys::Full(fvk)) => {\n"
        "            fvk.extend_deposit_table(&mut t, hw);\n"
        "            for n in store[\"recovered_notes\"].as_array().into_iter().flatten() {\n"
        "                if let Some(k) = n[\"key_ref\"].as_str().and_then(|k| k.strip_prefix(\"issue:\")) {\n"
        "                    fvk.extend_issue_table(&mut t, k.parse().unwrap_or(0));\n"
        "                }\n"
        "            }\n"
        "        }\n"
        "        _ => {}\n"
        "    }",
        "cli spend_table",
    )
    # 5. build_identity + cmd_init: build SplitTree / SplitWatch scoped to (master, domain)
    s = once(
        s,
        "fn build_identity(args: &[String], pool: &str, mint: &str) -> Result<WalletIdentity, String> {\n"
        "    if let Some(f) = arg_val(args, \"--ivk-file\") {\n"
        "        let s = read_secret_file_trimmed(f)?;\n"
        "        let v = decode_ivk(&s).map_err(|e| format!(\"bad viewing key: {e:?}\"))?;\n"
        "        return WalletIdentity::from_keys(Keys::Watch(v), \"watch-only\", pool, mint);\n"
        "    }",
        "fn build_identity(\n"
        "    args: &[String],\n"
        "    pool: &str,\n"
        "    mint: &str,\n"
        "    pool_account: [u8; 32],\n"
        "    domain: [u8; 32],\n"
        ") -> Result<WalletIdentity, String> {\n"
        "    if let Some(f) = arg_val(args, \"--fvk-file\").or_else(|| arg_val(args, \"--ivk-file\")) {\n"
        "        let s = read_secret_file_trimmed(f)?;\n"
        "        if s.starts_with(FVK2_PREFIX) || s.starts_with(IVK2_PREFIX) {\n"
        "            let v = decode_split_vk(&s).map_err(|e| format!(\"bad split viewing key: {e:?}\"))?;\n"
        "            if *v.pool() != pool_account || *v.domain() != domain {\n"
        "                return Err(\"viewing key pool/domain scope mismatch\".into());\n"
        "            }\n"
        "            return WalletIdentity::from_keys(Keys::SplitWatch(v), \"watch-only\", pool, mint);\n"
        "        }\n"
        "        let v = decode_ivk(&s).map_err(|e| format!(\"bad viewing key: {e:?}\"))?;\n"
        "        return WalletIdentity::from_keys(Keys::Watch(v), \"watch-only\", pool, mint);\n"
        "    }",
        "cli build_identity sig and vk",
    )
    s = once(
        s,
        "                WalletIdentity::from_master(KeyScheme::TreeV1, &m, \"random\", pool, mint)\n"
        "            } else {\n"
        "                let m = random_master().map_err(|e| format!(\"{e:?}\"))?;\n"
        "                let phrase = Zeroizing::new(master_to_mnemonic(&m));\n"
        "                show_and_confirm_phrase(&phrase, args)?;\n"
        "                WalletIdentity::from_master(KeyScheme::TreeV1, &m, \"random\", pool, mint)\n"
        "            }\n"
        "        }\n"
        "        \"solflare-password\" => {\n"
        "            let kf = key_file.ok_or(\"solflare-password mode needs --key-file (the Solana key)\")?;\n"
        "            let pwf = req_arg(args, \"--wallet-password-file\")?;\n"
        "            let sk = load_keypair_seed(Path::new(kf))?;\n"
        "            let pw = read_secret_file_trimmed(pwf)?;\n"
        "            let sig = wallet_signature(&sk);\n"
        "            let m = master_from_signature_and_password(&sig, &pw, &sk.verifying_key().to_bytes())\n"
        "                .map_err(|e| format!(\"password mode: {e:?}\"))?;\n"
        "            WalletIdentity::from_master(KeyScheme::TreeV1, &m, \"solflare-password\", pool, mint)\n"
        "        }\n"
        "        \"signature-only\" => {\n"
        "            let kf = key_file.ok_or(\"signature-only mode needs --key-file\")?;\n"
        "            let sk = load_keypair_seed(Path::new(kf))?;\n"
        "            let mut seed = sk.to_bytes();\n"
        "            let id = WalletIdentity::from_master(KeyScheme::Legacy, &seed, \"signature-only\", pool, mint);",
        "                WalletIdentity::from_split_master(&m, pool_account, domain, \"random\", pool, mint)\n"
        "            } else {\n"
        "                let m = random_master().map_err(|e| format!(\"{e:?}\"))?;\n"
        "                let phrase = Zeroizing::new(master_to_mnemonic(&m));\n"
        "                show_and_confirm_phrase(&phrase, args)?;\n"
        "                WalletIdentity::from_split_master(&m, pool_account, domain, \"random\", pool, mint)\n"
        "            }\n"
        "        }\n"
        "        \"solflare-password\" => {\n"
        "            let kf = key_file.ok_or(\"solflare-password mode needs --key-file (the Solana key)\")?;\n"
        "            let pwf = req_arg(args, \"--wallet-password-file\")?;\n"
        "            let sk = load_keypair_seed(Path::new(kf))?;\n"
        "            let pw = read_secret_file_trimmed(pwf)?;\n"
        "            let sig = wallet_signature(&sk);\n"
        "            let m = master_from_signature_and_password(&sig, &pw, &sk.verifying_key().to_bytes())\n"
        "                .map_err(|e| format!(\"password mode: {e:?}\"))?;\n"
        "            WalletIdentity::from_split_master(&m, pool_account, domain, \"solflare-password\", pool, mint)\n"
        "        }\n"
        "        \"signature-only\" => {\n"
        "            let kf = key_file.ok_or(\"signature-only mode needs --key-file\")?;\n"
        "            let sk = load_keypair_seed(Path::new(kf))?;\n"
        "            let mut seed = sk.to_bytes();\n"
        "            let id = WalletIdentity::from_split_master(&seed, pool_account, domain, \"signature-only\", pool, mint);",
        "cli build_identity modes",
    )
    s = once(
        s,
        "let id = build_identity(args, &pool.to_string(), &mint.to_string())?;",
        "let id = build_identity(args, &pool.to_string(), &mint.to_string(), master.to_bytes(), domain)?;",
        "cli cmd_init build_identity call",
    )
    # 6. cmd_balance spent_status
    s = once(
        s,
        '"spent_status": if id.is_watch_only() { if id.tag_key().is_some() { "tracked through spend tags (full viewing key)" } else { "unknown (incoming viewing key)" } } else { "tracked" },',
        '"spent_status": if id.is_watch_only() { if id.is_split_fvk_watch() { "tracked by nullifier (full viewing key)" } else if id.tag_key().is_some() { "tracked through spend tags (full viewing key)" } else { "unknown (incoming viewing key)" } } else { "tracked" },',
        "cli cmd_balance spent_status",
    )
    # 7. cmd_spend_one_loaded: split auth_secret + split outputs
    s = once(
        s,
        "    let chg_nk = id.change_nk(&nk_d, &input_salt_d)?;\n"
        "    let chg_owner_default =\n"
        "        hex(&encode_digest24_canonical(&owner_key_from_nullifier_key_24(&chg_nk)));",
        "    let auth_secret_d = id.auth_secret()?;\n"
        "    let ak_d = id.auth_key()?;\n"
        "    let chg_nk = id.change_nk(&nk_d, &input_salt_d)?;\n"
        "    let chg_owner_default = hex(&encode_digest24_canonical(\n"
        "        &aspis_statement::poseidon24::split_owner(&ak_d, &chg_nk),\n"
        "    ));",
        "cli spend auth_secret and chg_owner",
    )
    s = once(
        s,
        '    cfg["input"] = input_note.clone();',
        '    let mut in_with_auth = input_note.clone();\n'
        '    in_with_auth["auth_secret"] = json!(hex(&encode_digest24_canonical(&auth_secret_d)));\n'
        '    cfg["input"] = in_with_auth;',
        "cli spend cfg input auth_secret",
    )
    s = once(
        s,
        "                    construct_withdrawal_change_24(&nk_d, &input_salt_d, &chg_nk, change_val, asset_id)",
        "                    construct_withdrawal_change_split_24(&nk_d, &input_salt_d, &ak_d, &chg_nk, change_val, asset_id)",
        "cli spend withdrawal change split",
    )
    s = once(
        s,
        "        let (rcp, chg) = construct_transfer_outputs_24(\n"
        "            &nk_d,\n"
        "            &input_salt_d,\n"
        "            &rcp_owner_d,\n"
        "            amount,\n"
        "            &chg_nk,\n"
        "            change_val,\n"
        "            asset_id,\n"
        "        )",
        "        let (rcp, chg) = construct_transfer_outputs_split_24(\n"
        "            &nk_d,\n"
        "            &input_salt_d,\n"
        "            &rcp_owner_d,\n"
        "            amount,\n"
        "            &ak_d,\n"
        "            &chg_nk,\n"
        "            change_val,\n"
        "            asset_id,\n"
        "        )",
        "cli spend transfer outputs split",
    )
    # 8. cmd_issue_address: works for both Keys::SplitWatch(Full/Incoming) and Keys::Watch
    s = once(
        s,
        "    let Keys::Watch(v) = &id.keys else {\n"
        "        return Err(\"issue-address is for watch-only wallets; a spending wallet uses new-address\".into());\n"
        "    };\n"
        "    let mut store_doc = load_store(&store_dir, &id)?;\n"
        "    let k = store_doc[\"next_issue\"].as_u64().unwrap_or(0) as usize;\n"
        "    let a = v\n"
        "        .issue_address(k)\n"
        "        .map_err(|_| format!(\"issue range exhausted after {k} addresses; export a fresh viewing key from the spending wallet\"))?;",
        "    let mut store_doc = load_store(&store_dir, &id)?;\n"
        "    let k = store_doc[\"next_issue\"].as_u64().unwrap_or(0) as u32;\n"
        "    let a = match &id.keys {\n"
        "        Keys::SplitWatch(v) => v\n"
        "            .address_issue(k)\n"
        "            .map_err(|_| format!(\"issue range exhausted after {k} addresses; export a fresh viewing key from the spending wallet\"))?,\n"
        "        Keys::Watch(v) => v\n"
        "            .issue_address(k as usize)\n"
        "            .map_err(|_| format!(\"issue range exhausted after {k} addresses; export a fresh viewing key from the spending wallet\"))?,\n"
        "        _ => return Err(\"issue-address is for watch-only wallets; a spending wallet uses new-address\".into()),\n"
        "    };",
        "cli cmd_issue_address",
    )
    # 9. cmd_migrate: also support migrating into SplitTree
    if 'WalletIdentity::from_master(KeyScheme::TreeV1, &m, "random", &old.pool, &old.mint)' in s:
        s = once(
            s,
            'WalletIdentity::from_master(KeyScheme::TreeV1, &m, "random", &old.pool, &old.mint)',
            'WalletIdentity::from_split_master(&m, aspis_pool::pool_v1_pair_forest_master_address(&Pubkey::from_str(&old.pool).unwrap(), &Pubkey::from_str(&old.mint).unwrap()).0.to_bytes(), unhex_fixed::<32>(store_doc["domain_hex"].as_str().unwrap_or("")).unwrap_or(DEFAULT_DOMAIN), "random", &old.pool, &old.mint)',
            "cli cmd_migrate",
        )
    p.write_text(s)
    return p


PIN8_WASM_INTEGRITY = "sha256-nGoSvFeL1+H0sCdaQY6h/x+LOlapYuMbOEvkkBmAEjE="


def apply(root: Path, wasm_integrity: str | None = PIN8_WASM_INTEGRITY) -> list[Path]:
    changed: list[Path] = []
    # 1. Apply client-closure circuit overlay (419-file closure crates)
    changed.extend(pin8_ov.apply(root, "client-closure"))
    # 2. Wallet Rust + JS + CLI + setup_v2
    changed.append(patch_pq_address(root))
    changed.append(patch_note_format(root))
    changed.append(patch_keys_v2(root))
    changed.append(patch_scan_resolve(root))
    changed.append(patch_balance_v2(root))
    changed.append(patch_local_payment(root))
    changed.append(patch_browser_keys(root))
    changed.extend(patch_browser_payment_and_cargo(root))
    changed.extend(patch_wallet_v2_and_setup(root))
    changed.extend(patch_browser_web(root, wasm_integrity))
    changed.append(patch_cli_wallet(root))
    print(f"V2-PIN-8 (Client R16) overlay applied: {len(changed)} files modified")
    return changed


def main() -> int:
    args = sys.argv[1:]
    if not args or len(args) > 3:
        print("usage: v2_wallet16.py TREE [--wasm-integrity SRI]", file=sys.stderr)
        return 2
    tree = Path(args[0]).resolve()
    sri = PIN8_WASM_INTEGRITY
    if len(args) == 3:
        assert args[1] == "--wasm-integrity"
        sri = args[2]
    apply(tree, sri)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
