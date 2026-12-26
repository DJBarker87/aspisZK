#!/usr/bin/env python3
"""Adapt scratch harness copies (`f5h_diff.rs`, `v2_record_fixture.rs`,
`f5w24_matrix.rs`, `v2_record_negative.rs`, `v2_worst_cu.rs`) for V2-PIN-3
(Faerie Gold fix on width-24 Poseidon2, `FAERIE-V2.md`):

- B1 `create_with_seed` nullifier marker + 4-byte bump hints (inherited from V2-PIN-2);
- canonical nullifier-derived `output_lane = pair_forest_output_lane_24(&nullifier)`;
- in-circuit derived output salts `(change_salt, recipient_salt) = derive_output_salts_24(&nk, &in_salt)`;
- explicit Faerie Gold negative tests in `f5h_diff.rs` (recipient-chosen salt,
  withdraw-change reuse, duplicate output salts, row-1019 sentinel perturbations,
  row-427/444/492/508 capacity/offset perturbations, and real zero-lane-9
  commitment rejection on both input and output sides);
- prover wall-time reporting in `v2_record_fixture.rs`.

Applies ONLY to copied harnesses inside a scratch build directory so that all
frozen V2-PIN-1 / V2-PIN-2 files remain byte-identical.
"""
from pathlib import Path
import sys


def rep_once(s: str, old: str, new: str, label: str) -> str:
    if new and new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def patch_f5h_diff(p: Path) -> None:
    s = p.read_text()
    s = rep_once(
        s,
        "    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,",
        "    derive_deposit_salt_24, derive_nullifier_24, derive_output_salts_24, derive_owner_key_24,\n"
        "    merkle_node_compress_24, note_commitment_24,",
        "f5h_diff imports",
    )
    s = rep_once(
        s,
        "    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,",
        "    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,\n"
        "    PairInputNoteWitness24, PairLeafWitness24,",
        "f5h_diff types imports",
    )
    s = rep_once(
        s,
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n",
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n"
        "        let (change_salt, recipient_salt) = derive_output_salts_24(&nk, &in_salt);\n"
        "        let output_lane = pair_forest_output_lane_24(&nullifier).unwrap();\n",
        "f5h_diff derive salts",
    )
    s = rep_once(
        s,
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363, salt: rng.digest24() };",
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600 };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363 };",
        "f5h_diff transfer salts",
    )
    s = rep_once(
        s,
        "            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &rec_w.salt),\n"
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),",
        "            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &recipient_salt),\n"
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),",
        "f5h_diff transfer cms",
    )
    s = rep_once(
        s,
        "            build_transfer_trace_24(&t_pub, &input_w, &rec_w, &chg_w, snapshot, 2, 1).expect(\"transfer trace\");",
        "            build_transfer_trace_24(&t_pub, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).expect(\"transfer trace\");",
        "f5h_diff transfer lane",
    )
    s = rep_once(
        s,
        "        let w_chg = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263, salt: rng.digest24() };",
        "        let w_chg = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263 };",
        "f5h_diff withdrawal salt",
    )
    s = rep_once(
        s,
        "            change_commitment: note_commitment_24(&w_chg.owner_key, w_chg.value, asset_id, &w_chg.salt),",
        "            change_commitment: note_commitment_24(&w_chg.owner_key, w_chg.value, asset_id, &change_salt),",
        "f5h_diff withdrawal cm",
    )
    s = rep_once(
        s,
        "            build_withdrawal_trace_24(&w_pub, &input_w, &w_chg, snapshot, 2, 1).expect(\"withdrawal trace\");",
        "            build_withdrawal_trace_24(&w_pub, &input_w, &w_chg, snapshot, output_lane, 1).expect(\"withdrawal trace\");",
        "f5h_diff withdrawal lane",
    )
    s = rep_once(
        s,
        '    }\n    println!("ALL HARDENED F5H STATEMENT DIFFERENTIAL AND AIR CHECKS PASSED.");\n}',
        """        // 6. Faerie Gold negative checks (witness rejection + AIR residual rejection)
        // 6a. Recipient-chosen salt rejected by trace builder
        {
            let mut bad_salt = recipient_salt;
            bad_salt[0] = M31((bad_salt[0].0 + 1) % P);
            let mut bad_pub = t_pub;
            bad_pub.recipient_commitment =
                note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &bad_salt);
            assert!(
                build_transfer_trace_24(&bad_pub, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).is_err(),
                "recipient-chosen salt must reject"
            );
        }
        // 6b. Duplicate output salt (recipient_salt == change_salt) rejected
        {
            let mut bad_pub = t_pub;
            bad_pub.recipient_commitment =
                note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &change_salt);
            assert!(
                build_transfer_trace_24(&bad_pub, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).is_err(),
                "duplicate output salt must reject"
            );
        }
        // 6c. V1 withdraw-change reuse scenario (change_salt == in_salt) rejected
        {
            let mut bad_pub = w_pub;
            bad_pub.change_commitment =
                note_commitment_24(&w_chg.owner_key, w_chg.value, asset_id, &in_salt);
            assert!(
                build_withdrawal_trace_24(&bad_pub, &input_w, &w_chg, snapshot, output_lane, 1).is_err(),
                "withdraw-change salt reuse must reject"
            );
        }
        // 6d. Forged trace cells on Faerie Gold salt and sentinel rows (427, 444, 460, 492, 508, 1019)
        // break AIR constraints (each cell addresses an active salt or sentinel lane, not zero-padded lanes).
        for (label, row, col) in [
            ("nullifier_cap_head_427", 427usize, 14usize),
            ("nullifier_cap_tail_427", 427usize, 18usize),
            ("change_salt_head_492", 492usize, 10usize),
            ("change_salt_tail_508", 508usize, 0usize),
            ("recipient_salt_head_444", 444usize, 10usize),
            ("recipient_salt_tail_460", 460usize, 0usize),
            ("sentinel_in_cm9_1019", 1019usize, 0usize),
            ("sentinel_in_inv_1019", 1019usize, 1usize),
            ("sentinel_out_cm9_1019", 1019usize, 2usize),
            ("sentinel_out_inv_1019", 1019usize, 3usize),
        ] {
            let mut bad_trace = t_trace.clone();
            bad_trace.state[col][row] = M31((bad_trace.state[col][row].0 + 1) % P);
            let t_ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut local_rng = Rng(0xfa3e_1e00u64 ^ (row as u64) ^ ((col as u64) << 16));
                check_full_trace(label, &bad_trace, &t_stmt, Variant24::PrivateTransfer, &mut local_rng);
            }));
            assert!(t_ok.is_err(), "forged cell {label} ({row},{col}) MUST fail AIR check");
        }
        // 6e. Real zero-lane-9 commitment preimage rejected on spent side
        {
            let z_owner: Digest24 = [
                M31(2), M31(11), M31(22), M31(33), M31(44),
                M31(55), M31(66), M31(77), M31(88), M31(99),
            ];
            let z_salt = derive_deposit_salt_24(0, 0);
            let z_val = 89_520_956u32;
            let z_cm = note_commitment_24(&z_owner, z_val, M31(77), &z_salt);
            assert_eq!(z_cm[9], M31(0), "real preimage must have cm[9] == 0");
            assert!(
                PairLeafWitness24::single_output(z_cm).is_err(),
                "PairLeafWitness24::single_output must reject cm[9] == 0"
            );
            // Output-side zero-lane-9 rejection: craft a transfer whose change_commitment has cm[9] == 0
            let mut bad_pub = t_pub;
            bad_pub.change_commitment = z_cm;
            let bad_chg = OutputNoteWitness24 { owner_key: z_owner, value: z_val };
            assert!(
                build_transfer_trace_24(&bad_pub, &input_w, &rec_w, &bad_chg, snapshot, output_lane, 1).is_err(),
                "zero-lane-9 output commitment must reject"
            );
            // Input-side zero-lane-9 rejection: bypass constructor to test build_withdrawal_trace_24 directly
            let mut z_input = input_w;
            z_input.value = z_val;
            z_input.salt = z_salt;
            z_input.pair_leaf = PairLeafWitness24 {
                first_commitment: z_cm,
                second_occupied: M31::ZERO,
                second_commitment: PAIR_EMPTY_ROOTS_24[0],
                second_occupancy_inverse: M31::ZERO,
            };
            let mut bad_w_pub = w_pub;
            bad_w_pub.amount = z_val - 263 - 37;
            assert!(
                build_withdrawal_trace_24(&bad_w_pub, &z_input, &w_chg, snapshot, output_lane, 1).is_err(),
                "zero-lane-9 input commitment must reject"
            );
        }
        println!("6. Faerie Gold negative tests (salts, reuse, forged cells 427..1019, zero-lane-9): passed");
    }
    println!("ALL HARDENED F5H+FAERIE STATEMENT DIFFERENTIAL AND AIR CHECKS PASSED.");
}""",
        "f5h_diff faerie negatives",
    )
    p.write_text(s)


def patch_record_fixture(p: Path) -> None:
    s = p.read_text()
    # Apply PIN-2 lane fix if not already applied
    if "pair_forest_output_lane_24" not in s:
        s = rep_once(
            s,
            "use aspis_statement::pool_v1::f5w24_types::{\n"
            "    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,\n"
            "    PairLiveSnapshot24, PaymentPublic24, PrivateTransferPublic24, WithdrawalPublic24,\n"
            "};",
            "use aspis_statement::pool_v1::f5w24_types::{\n"
            "    pair_forest_output_lane_24, IncrementalMerkleTree24, OutputNoteWitness24,\n"
            "    PairInputNoteWitness24, PairLeafWitness24, PairLiveSnapshot24, PaymentPublic24,\n"
            "    PrivateTransferPublic24, WithdrawalPublic24,\n"
            "};",
            "v2_record_fixture import",
        )
        s = rep_once(
            s,
            "    let nullifier = derive_nullifier_24(&nk, &in_salt);\n",
            "    let nullifier = derive_nullifier_24(&nk, &in_salt);\n"
            "    let output_lane = pair_forest_output_lane_24(&nullifier)\n"
            "        .expect(\"canonical nullifier output_lane\");\n",
            "v2_record_fixture derive output_lane",
        )
        s = rep_once(
            s,
            "        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, 2, 1).unwrap()",
            "        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, output_lane, 1).unwrap()",
            "v2_record_fixture transfer lane",
        )
        s = rep_once(
            s,
            "        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, 2, 1).unwrap()",
            "        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, output_lane, 1).unwrap()",
            "v2_record_fixture withdrawal lane",
        )
        s = rep_once(
            s,
            "    let hash = LegacyHashFn(HOST_HASH);\n    let (proof, joint_ranks, attempt) =",
            "    assert_eq!(stmt.transition.output_lane, output_lane);\n"
            "    stmt.validate().expect(\"PairForestTerminalStatement24::validate failed\");\n"
            "    println!(\n"
            "        \"v2_record_fixture({kind}): lane_check nullifier[0]={} output_lane={} anchor_sequence={} checkpoint_sequence={} stmt_validate=OK\",\n"
            "        nullifier[0].0, stmt.transition.output_lane, stmt.payment.anchor_sequence(), stmt.transition.checkpoint_sequence\n"
            "    );\n"
            "    let hash = LegacyHashFn(HOST_HASH);\n    let (proof, joint_ranks, attempt) =",
            "v2_record_fixture stmt.validate",
        )

    # Apply PIN-3 Faerie Gold derived output salts + prover timing
    s = rep_once(
        s,
        "    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,",
        "    derive_nullifier_24, derive_output_salts_24, derive_owner_key_24, merkle_node_compress_24,\n"
        "    note_commitment_24,",
        "v2_record_fixture derive_output_salts_24 import",
    )
    s = rep_once(
        s,
        "    let output_lane = pair_forest_output_lane_24(&nullifier)\n"
        "        .expect(\"canonical nullifier output_lane\");\n",
        "    let (change_salt, recipient_salt) = derive_output_salts_24(&nk, &in_salt);\n"
        "    let output_lane = pair_forest_output_lane_24(&nullifier)\n"
        "        .expect(\"canonical nullifier output_lane\");\n",
        "v2_record_fixture derive salts",
    )
    s = rep_once(
        s,
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363, salt: rng.digest24() };",
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600 };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 363 };",
        "v2_record_fixture transfer salts",
    )
    s = rep_once(
        s,
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263, salt: rng.digest24() };",
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 263 };",
        "v2_record_fixture withdrawal salt",
    )
    assert s.count("&chg_w.salt") == 2 and s.count("&rec_w.salt") == 1
    s = s.replace("&chg_w.salt", "&change_salt").replace("&rec_w.salt", "&recipient_salt")
    s = rep_once(
        s,
        "    let hash = LegacyHashFn(HOST_HASH);\n    let (proof, joint_ranks, attempt) =",
        "    let hash = LegacyHashFn(HOST_HASH);\n    let t_prove0 = std::time::Instant::now();\n    let (proof, joint_ranks, attempt) =",
        "v2_record_fixture t_prove0",
    )
    s = rep_once(
        s,
        "        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])\n"
        "            .expect(\"prove_f5w24_fixture_with_ranks failed\");",
        "        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32])\n"
        "            .expect(\"prove_f5w24_fixture_with_ranks failed\");\n"
        "    let prove_ms = t_prove0.elapsed().as_secs_f64() * 1000.0;\n"
        "    println!(\"v2_record_fixture({kind}): prove_ms={prove_ms:.2} proof_bytes={} attempt={attempt}\", proof.len());",
        "v2_record_fixture prove_ms",
    )
    p.write_text(s)


OLD_PROFILE_RELEASE = """const PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];"""

PIN3_PROFILE_RELEASE = """const PROFILE: [u8; 32] = [
    0xf4, 0x91, 0x38, 0x21, 0x94, 0x1e, 0x84, 0x94, 0x9f, 0xc4, 0xf7, 0x6d, 0x01, 0xea, 0x5c, 0x15,
    0xd5, 0x85, 0x5d, 0xb4, 0x6e, 0x77, 0xb0, 0x68, 0x2a, 0x15, 0x43, 0x89, 0x8c, 0x51, 0xd8, 0x69,
];
const RELEASE: [u8; 32] = [
    0x3a, 0x86, 0x5f, 0xe1, 0xa4, 0xc4, 0x65, 0xe8, 0x75, 0xaa, 0xd1, 0x01, 0x6b, 0x5a, 0xd2, 0xc7,
    0x8c, 0xe5, 0xd8, 0xd5, 0x9a, 0xb2, 0xfe, 0xfe, 0xe7, 0xc9, 0x50, 0xea, 0x13, 0xa1, 0x01, 0x4f,
];"""


def patch_matrix(p: Path) -> None:
    s = p.read_text()
    s = rep_once(s, OLD_PROFILE_RELEASE, PIN3_PROFILE_RELEASE, "f5w24_matrix PIN-3 bindings")
    if "_marker_seed" not in s:
        s = rep_once(
            s,
            "    let (marker_key, marker_bump) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);",
            "    let (marker_key, _marker_seed) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes).map_err(|e| anyhow!(\"{e:?}\"))?;",
            "f5w24_matrix marker",
        )
        s = rep_once(
            s,
            "    ix_data.extend_from_slice(&[page_bump, 0u8, marker_bump, hint_vault_auth, hint_vault]);",
            "    ix_data.extend_from_slice(&[page_bump, 0u8, hint_vault_auth, hint_vault]);",
            "f5w24_matrix hints",
        )
    s = rep_once(
        s,
        "    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,",
        "    derive_nullifier_24, derive_output_salts_24, derive_owner_key_24, encode_digest24_canonical,\n"
        "    merkle_node_compress_24,",
        "f5w24_matrix import",
    )
    s = rep_once(
        s,
        "    let nullifier = derive_nullifier_24(&nk, &in_salt);\n",
        "    let nullifier = derive_nullifier_24(&nk, &in_salt);\n"
        "    let (change_salt, recipient_salt) = derive_output_salts_24(&nk, &in_salt);\n",
        "f5w24_matrix derive salts",
    )
    s = rep_once(
        s,
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - wd_amount - fee, salt: rng.digest24() };",
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - wd_amount - fee };",
        "f5w24_matrix withdrawal salt",
    )
    s = rep_once(
        s,
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600, salt: rng.digest24() };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - 600 - fee, salt: rng.digest24() };",
        "        let rec_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: 600 };\n"
        "        let chg_w = OutputNoteWitness24 { owner_key: rng.digest24(), value: in_val - 600 - fee };",
        "f5w24_matrix transfer salts",
    )
    assert s.count("&chg_w.salt") == 2 and s.count("&rec_w.salt") == 1
    s = s.replace("&chg_w.salt", "&change_salt").replace("&rec_w.salt", "&recipient_salt")
    p.write_text(s)


def patch_record_negative(p: Path) -> None:
    s = p.read_text()
    s = rep_once(s, OLD_PROFILE_RELEASE, PIN3_PROFILE_RELEASE, "v2_record_negative PIN-3 bindings")
    if "_marker_seed" not in s:
        s = rep_once(
            s,
            "        let (marker_key, marker_bump) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);",
            "        let (marker_key, _marker_seed) = pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes).map_err(|e| anyhow!(\"{e:?}\"))?;",
            "v2_record_negative marker",
        )
        s = rep_once(
            s,
            "    marker_bump: u8,\n",
            "",
            "v2_record_negative struct field",
        )
        s = rep_once(
            s,
            "            marker_key, marker_bump, vault_key, vault_bump, auth_key, vault_auth_bump,",
            "            marker_key, vault_key, vault_bump, auth_key, vault_auth_bump,",
            "v2_record_negative init field",
        )
        s = rep_once(
            s,
            "    ix_data.extend_from_slice(&[fix.page0_bump, next_pb, fix.marker_bump, v_auth_b, fix.vault_bump]);",
            "    ix_data.extend_from_slice(&[fix.page0_bump, next_pb, v_auth_b, fix.vault_bump]);",
            "v2_record_negative hints",
        )
    s = rep_once(
        s,
        "    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,",
        "    derive_nullifier_24, derive_output_salts_24, derive_owner_key_24, encode_digest24_canonical,\n"
        "    merkle_node_compress_24,",
        "v2_record_negative import",
    )
    s = rep_once(
        s,
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n",
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n"
        "        let (change_salt, _recipient_salt) = derive_output_salts_24(&nk, &in_salt);\n",
        "v2_record_negative derive salts",
    )
    s = rep_once(
        s,
        "        let chg_w = OutputNoteWitness24 {\n"
        "            owner_key: rng.digest24(),\n"
        "            value: in_val - wd_amount - fee,\n"
        "            salt: rng.digest24(),\n"
        "        };",
        "        let chg_w = OutputNoteWitness24 {\n"
        "            owner_key: rng.digest24(),\n"
        "            value: in_val - wd_amount - fee,\n"
        "        };",
        "v2_record_negative chg salt",
    )
    s = rep_once(
        s,
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),",
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),",
        "v2_record_negative chg cm",
    )
    p.write_text(s)


def patch_worst_cu(p: Path) -> None:
    s = p.read_text()
    s = rep_once(s, OLD_PROFILE_RELEASE, PIN3_PROFILE_RELEASE, "v2_worst_cu PIN-3 bindings")
    if "_marker_seed" not in s:
        s = rep_once(
            s,
            "        let (marker_key, marker_bump) =\n            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes);",
            "        let (marker_key, _marker_seed) =\n            pool_v1_pair_forest_nullifier_marker_24_address(&POOL, &master_key, &nf_bytes)\n                .map_err(|e| anyhow!(\"{e:?}\"))?;",
            "v2_worst_cu marker",
        )
        s = rep_once(
            s,
            "    marker_bump: u8,\n",
            "",
            "v2_worst_cu struct field",
        )
        s = rep_once(
            s,
            "            marker_key, marker_bump, vault_key, vault_bump, auth_key, vault_auth_bump,",
            "            marker_key, vault_key, vault_bump, auth_key, vault_auth_bump,",
            "v2_worst_cu init field",
        )
        s = rep_once(
            s,
            "            ix_data.extend_from_slice(&[self.page0_bump, next_pb, self.marker_bump, self.vault_auth_bump, self.vault_bump]);",
            "            ix_data.extend_from_slice(&[self.page0_bump, next_pb, self.vault_auth_bump, self.vault_bump]);",
            "v2_worst_cu hints",
        )
    s = rep_once(
        s,
        "    derive_nullifier_24, derive_owner_key_24, encode_digest24_canonical, merkle_node_compress_24,",
        "    derive_nullifier_24, derive_output_salts_24, derive_owner_key_24, encode_digest24_canonical,\n"
        "    merkle_node_compress_24,",
        "v2_worst_cu import",
    )
    s = rep_once(
        s,
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n",
        "        let nullifier = derive_nullifier_24(&nk, &in_salt);\n"
        "        let (change_salt, _recipient_salt) = derive_output_salts_24(&nk, &in_salt);\n",
        "v2_worst_cu derive salts",
    )
    s = rep_once(
        s,
        "        let chg_w = OutputNoteWitness24 {\n"
        "            owner_key: rng.digest24(),\n"
        "            value: in_val - wd_amount - fee,\n"
        "            salt: rng.digest24(),\n"
        "        };",
        "        let chg_w = OutputNoteWitness24 {\n"
        "            owner_key: rng.digest24(),\n"
        "            value: in_val - wd_amount - fee,\n"
        "        };",
        "v2_worst_cu chg salt",
    )
    s = rep_once(
        s,
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),",
        "            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &change_salt),",
        "v2_worst_cu chg cm",
    )
    p.write_text(s)


DISPATCH = [
    ("f5h_diff.rs", patch_f5h_diff, "V2-PIN-3 Faerie Gold differential + negatives"),
    ("v2_record_fixture.rs", patch_record_fixture, "V2-PIN-3 Faerie Gold derived salts + prover timing"),
    ("f5w24_matrix.rs", patch_matrix, "V2-PIN-3 Faerie Gold derived salts + B1 marker"),
    ("v2_record_negative.rs", patch_record_negative, "V2-PIN-3 Faerie Gold derived salts + B1 marker"),
    ("v2_worst_cu.rs", patch_worst_cu, "V2-PIN-3 Faerie Gold derived salts + B1 marker"),
]


def main() -> None:
    targets = [Path(a) for a in sys.argv[1:]]
    assert targets, "usage: patch_harnesses_pin3.py <dir_or_file>..."
    for target in targets:
        if target.is_file():
            for name, fn, msg in DISPATCH:
                if target.name == name:
                    fn(target)
                    print(f"Patched {target} for {msg}")
            continue
        for name, fn, msg in DISPATCH:
            p = target / name
            if p.exists():
                fn(p)
                print(f"Patched {p} for {msg}")


if __name__ == "__main__":
    main()
