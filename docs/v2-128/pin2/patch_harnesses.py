#!/usr/bin/env python3
"""Adapt scratch harness copies (`f5w24_matrix.rs`, `v2_record_negative.rs`, `v2_worst_cu.rs`,
and `v2_record_fixture.rs`) for V2-PIN-2:
  - deterministic B1 `create_with_seed` nullifier marker and 4-byte bump hints
    (`[current_page_bump, next_page_bump, vault_auth_bump, vault_bump]`, no `marker_bump`);
  - canonical nullifier-derived `output_lane = pair_forest_output_lane_24(&nullifier)` and
    `stmt.validate()` in `v2_record_fixture.rs` (replacing the hardcoded lane `2`).

Applies ONLY to copied harnesses inside a scratch build directory so that all frozen
V2-PIN-1 files in `docs/v2-128/v2-pin1.sha256` remain byte-identical.
"""
from pathlib import Path
import sys


def rep_once(s: str, old: str, new: str, label: str) -> str:
    if new and new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def patch_matrix(p: Path) -> None:
    s = p.read_text()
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
    p.write_text(s)


def patch_record_negative(p: Path) -> None:
    s = p.read_text()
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
    p.write_text(s)


def patch_worst_cu(p: Path) -> None:
    s = p.read_text()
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
    p.write_text(s)


def patch_record_fixture(p: Path) -> None:
    s = p.read_text()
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
    p.write_text(s)


def main() -> None:
    targets = [Path(a) for a in sys.argv[1:]]
    assert targets, "usage: patch_harnesses.py <dir_or_file>..."
    for target in targets:
        if target.is_file():
            for name, fn, msg in [
                ("f5w24_matrix.rs", patch_matrix, "V2-PIN-2 B1 marker + 4-byte hints"),
                ("v2_record_negative.rs", patch_record_negative, "V2-PIN-2 B1 marker + 4-byte hints"),
                ("v2_worst_cu.rs", patch_worst_cu, "V2-PIN-2 B1 marker + 4-byte hints"),
                ("v2_record_fixture.rs", patch_record_fixture, "canonical nullifier-derived output_lane"),
            ]:
                if target.name == name:
                    fn(target)
                    print(f"Patched {target} for {msg}")
            continue
        for name, fn, msg in [
            ("f5w24_matrix.rs", patch_matrix, "V2-PIN-2 B1 marker + 4-byte hints"),
            ("v2_record_negative.rs", patch_record_negative, "V2-PIN-2 B1 marker + 4-byte hints"),
            ("v2_worst_cu.rs", patch_worst_cu, "V2-PIN-2 B1 marker + 4-byte hints"),
            ("v2_record_fixture.rs", patch_record_fixture, "canonical nullifier-derived output_lane"),
        ]:
            p = target / name
            if p.exists():
                fn(p)
                print(f"Patched {p} for {msg}")


if __name__ == "__main__":
    main()
