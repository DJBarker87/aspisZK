#!/usr/bin/env python3
"""Adapt scratch harness copies (`f5h_diff.rs`, `v2_record_fixture.rs`,
`f5w24_matrix.rs`, `v2_record_negative.rs`, `v2_worst_cu.rs`,
`v2_pin5_lifecycle_matrix.rs`, `v2_pin5_probes.rs`, `v2_pin5_chain_fixtures.rs`)
for V2-PIN-5-CANDIDATE (Option B3: domain-separated pair leaf with explicit
occupancy bit, delta = 0).

Applies ONLY to copied harnesses inside a scratch build directory so all frozen
V2-PIN-1..4 files remain byte-identical.
"""
from __future__ import annotations

from pathlib import Path
import sys

PIN4_PROFILE_RELEASE = """const PROFILE: [u8; 32] = [
    0xa7, 0x6c, 0x58, 0x25, 0x64, 0x31, 0xfa, 0x20, 0x9a, 0xfa, 0xf1, 0xd7, 0x48, 0xf7, 0x69, 0x35,
    0xb4, 0xad, 0x51, 0x1e, 0xb6, 0xbe, 0x68, 0x61, 0x8e, 0x31, 0xd5, 0xb9, 0xd8, 0x02, 0xac, 0x54,
];
const RELEASE: [u8; 32] = [
    0x24, 0xb8, 0x04, 0x57, 0xb2, 0x13, 0x0e, 0xc7, 0x78, 0xfa, 0x24, 0x9c, 0xd1, 0x76, 0xb7, 0x8b,
    0x9f, 0xe3, 0x2c, 0xb7, 0x76, 0xc2, 0x43, 0xf3, 0x04, 0x14, 0x92, 0xa8, 0x97, 0x31, 0x91, 0xe5,
];"""

PIN5_PROFILE_RELEASE = """const PROFILE: [u8; 32] = [
    0xdb, 0x47, 0xc8, 0xa2, 0x3d, 0x29, 0x1b, 0x4f, 0x0e, 0x32, 0x1a, 0xf8, 0x2f, 0xe5, 0x66, 0xee,
    0xe7, 0x98, 0x68, 0xe5, 0x79, 0x13, 0x55, 0xe6, 0x53, 0x78, 0x79, 0x52, 0x97, 0x05, 0x19, 0xef,
];
const RELEASE: [u8; 32] = [
    0x84, 0x7c, 0x81, 0xe2, 0xb6, 0xaa, 0xc3, 0xb1, 0x4f, 0x50, 0x58, 0xb7, 0xb9, 0x77, 0xf4, 0x44,
    0x43, 0x14, 0x62, 0xa4, 0xc2, 0xae, 0x07, 0xc5, 0x87, 0x62, 0xe8, 0x53, 0x76, 0xf1, 0x3b, 0x14,
];"""


def rep_once(s: str, old: str, new: str, label: str) -> str:
    if new and new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def patch_f5h_diff_pin5(p: Path) -> None:
    s = p.read_text()
    s = rep_once(
        s,
        '("occupancy", 1017, 0u8, 2usize),',
        '("occupancy", 1017, 0u8, 0usize),',
        "f5h_diff row 1017 occupancy col 0",
    )
    s = rep_once(
        s,
        """            ("sentinel_in_cm9_1019", 1019usize, 0usize),
            ("sentinel_in_inv_1019", 1019usize, 1usize),
            ("sentinel_out_cm9_1019", 1019usize, 2usize),
            ("sentinel_out_inv_1019", 1019usize, 3usize),""",
        """            ("in_leaf_occ_64", 64usize, 22usize),
            ("in_leaf_tweak_64", 64usize, 23usize),
            ("out_leaf_occ_528", 528usize, 22usize),
            ("out_leaf_tweak_528", 528usize, 23usize),
            ("occ_row_flag_1017", 1017usize, 0usize),
            ("occ_row_sel_1017", 1017usize, 1usize),""",
        "f5h_diff step 6d Option B3 pair-leaf/occupancy cells",
    )
    s = rep_once(
        s,
        """        // 6e. Real zero-lane-9 commitment preimage rejected on spent side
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
        println!("6. Faerie Gold negative tests (salts, reuse, forged cells 427..1019, zero-lane-9): passed");""",
        """        // 6e. Option B3 positive zero-lane-9 & all-zero commitment tests + negative slot-1 spend test
        {
            let z_owner: Digest24 = [
                M31(2), M31(11), M31(22), M31(33), M31(44),
                M31(55), M31(66), M31(77), M31(88), M31(99),
            ];
            let z_salt = derive_deposit_salt_24(0, 0);
            let z_val = 89_520_956u32;
            let z_cm = note_commitment_24(&z_owner, z_val, M31(77), &z_salt);
            assert_eq!(z_cm[9], M31(0), "real preimage must have cm[9] == 0");
            let z_single = PairLeafWitness24::single_output(z_cm)
                .expect("Option B3 single_output MUST accept cm[9] == 0");
            let z_double = PairLeafWitness24::two_outputs(z_cm, [M31::ZERO; 10])
                .expect("Option B3 two_outputs MUST accept cm[9] == 0 and all-zero digest");
            let all_zero_single = PairLeafWitness24::single_output([M31::ZERO; 10])
                .expect("Option B3 single_output MUST accept all-zero digest");
            let all_zero_double = PairLeafWitness24::two_outputs([M31::ZERO; 10], [M31::ZERO; 10])
                .expect("Option B3 two_outputs MUST accept all-zero digests");
            // Domain separation: single != double even on identical (first, second) = (0, 0), and neither equals empty leaf [0; 10].
            assert_ne!(z_single.leaf_digest(), z_double.leaf_digest());
            assert_ne!(all_zero_single.leaf_digest(), all_zero_double.leaf_digest());
            assert_ne!(all_zero_single.leaf_digest(), PAIR_EMPTY_ROOTS_24[0]);
            assert_ne!(all_zero_double.leaf_digest(), PAIR_EMPTY_ROOTS_24[0]);
            // Negative: spending slot 1 of a single-output leaf MUST fail both trace builder and AIR.
            let mut bad_sel = input_w.clone();
            bad_sel.selected_second = true;
            assert!(
                build_transfer_trace_24(&t_pub, &bad_sel, &rec_w, &chg_w, snapshot, output_lane, 1).is_err(),
                "spending slot 1 of single-output leaf must be rejected"
            );
            // Negative: forging withdrawal Block 33 lane 22 = 1 or nonzero Block 33 lane 10 must fail AIR.
            for (label, row, col) in [
                ("wd_out_leaf_occ_528", 528usize, 22usize),
                ("wd_out_leaf_right_528", 528usize, 10usize),
                ("wd_out_leaf_tweak_528", 528usize, 23usize),
            ] {
                let mut bad_w = w_trace.clone();
                bad_w.state[col][row] = M31((bad_w.state[col][row].0 + 1) % P);
                let ok = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let mut local_rng = Rng(0xb300_0000u64 ^ (row as u64) ^ ((col as u64) << 16));
                    check_full_trace(label, &bad_w, &w_stmt, Variant24::Withdrawal, &mut local_rng);
                }));
                assert!(ok.is_err(), "forged withdrawal cell {label} ({row},{col}) MUST fail AIR");
            }
            // Positive: zero-value dummy change (`change.value == 0`) on BOTH PrivateTransfer and Withdrawal
            // must build cleanly and satisfy the full AIR without refusal.
            {
                let dummy_chg_owner = rng.digest24();
                let z_tr_rec = OutputNoteWitness24 { owner_key: rec_w.owner_key, value: input_w.value - t_pub.fee_amount };
                let z_tr_chg = OutputNoteWitness24 { owner_key: dummy_chg_owner, value: 0 };
                let mut z_tr_pub = t_pub;
                let (d_chg_salt, d_rec_salt) = derive_output_salts_24(&input_w.nullifier_key, &input_w.salt);
                z_tr_pub.recipient_commitment = note_commitment_24(&z_tr_rec.owner_key, z_tr_rec.value, t_pub.asset_id, &d_rec_salt);
                z_tr_pub.change_commitment = note_commitment_24(&z_tr_chg.owner_key, 0, t_pub.asset_id, &d_chg_salt);
                let (mut z_tr_trace, z_tr_stmt) = build_transfer_trace_24(
                    &z_tr_pub, &input_w, &z_tr_rec, &z_tr_chg, snapshot, output_lane, 1,
                ).expect("Option B3 build_transfer_trace_24 MUST accept change.value == 0");
                apply_hiding_noise_24(&mut z_tr_trace, sha256, &[0x33; 32]);
                let mut local_rng = Rng(0xb300_cafe);
                check_full_trace("zero_change_transfer", &z_tr_trace, &z_tr_stmt, Variant24::PrivateTransfer, &mut local_rng);

                let z_wd_chg = OutputNoteWitness24 { owner_key: dummy_chg_owner, value: 0 };
                let mut z_wd_pub = w_pub;
                z_wd_pub.amount = input_w.value - w_pub.fee_amount;
                z_wd_pub.change_commitment = note_commitment_24(&z_wd_chg.owner_key, 0, w_pub.asset_id, &d_chg_salt);
                let (mut z_wd_trace, z_wd_stmt) = build_withdrawal_trace_24(
                    &z_wd_pub, &input_w, &z_wd_chg, snapshot, output_lane, 1,
                ).expect("Option B3 build_withdrawal_trace_24 MUST accept change.value == 0");
                apply_hiding_noise_24(&mut z_wd_trace, sha256, &[0x44; 32]);
                let mut local_rng2 = Rng(0xb300_beef);
                check_full_trace("zero_change_withdrawal", &z_wd_trace, &z_wd_stmt, Variant24::Withdrawal, &mut local_rng2);
            }
        }
        println!("6. Option B3 + Faerie Gold tests (salts, pair-leaf occ/tweak, zero-cm[9] & zero-change accepted): passed");""",
        "f5h_diff step 6e Option B3 positive zero-cm[9] and negative occ/tweak checks",
    )
    p.write_text(s)


def patch_bindings_pin5(p: Path) -> None:
    s = p.read_text()
    s = rep_once(s, PIN4_PROFILE_RELEASE, PIN5_PROFILE_RELEASE, f"{p.name} PIN-5 bindings")
    p.write_text(s)


def main() -> None:
    for arg in sys.argv[1:]:
        p = Path(arg)
        if p.name == "f5h_diff.rs":
            patch_f5h_diff_pin5(p)
            print(f"Patched {p} for PIN-5 f5h_diff")
        else:
            patch_bindings_pin5(p)
            print(f"Patched {p} for PIN-5 bindings")


if __name__ == "__main__":
    main()
