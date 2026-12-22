#!/usr/bin/env python3
"""Reproducible verification script for docs/v2-128/PARITY.md.

Checks git references, branch ancestry (Faerie Gold, withdraw-change fix,
e2e-sound, e2e-spl2), V2 replay manifest counts, V2 width-24 circuit
schedule/occupancy facts, and V2 pin integrity without modifying the tree.
"""

from __future__ import annotations

import csv
import json
import re
import subprocess
import sys
import textwrap
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[3]


def git(*args: str) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def is_ancestor(ancestor: str, descendant: str) -> bool:
    proc = subprocess.run(
        ["git", "merge-base", "--is-ancestor", ancestor, descendant],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
    )
    return proc.returncode == 0


def check_refs() -> dict:
    refs = {
        "origin_main": "origin/main",
        "archive_128_bit": "archive/128-bit",
        "v2_funds4ref": "archive/wip/privacy/v2-128-funds4ref",
        "v2_prover4": "archive/wip/privacy/v2-128-prover4",
        "v1_landspl": "archive/wip/privacy/land-e2e-spl",
        "v1_e2e_sound": "archive/e2e-sound",
        "v1_e2e_spl2": "archive/e2e-spl2",
        "v2_devnet_run": "archive/v2-128-devnet",
        "v1_withdraw_change_fix": "a323335c43d",
        "fg_design": "archive/codex/faerie-design-20261209",
        "fg_docs": "archive/codex/docs-faerie-20261209",
        "fg_deposit": "archive/codex/fg-deposit-20261211",
        "fg_integrate": "archive/codex/fg-integrate-20261211",
        "fg_links": "archive/codex/fg-links-20261211",
        "fg_proof": "archive/codex/fg-proof-20261211",
        "fg_residual": "archive/codex/fg-residual-20261211",
        "fg_salts": "archive/codex/fg-salts-20261211",
        "fg_wallet": "archive/codex/fg-wallet-20261211",
    }
    resolved = {}
    for key, ref in refs.items():
        sha = git("rev-parse", "--short=11", ref)
        resolved[key] = {
            "ref": ref,
            "sha": sha,
            "in_origin_main": is_ancestor(ref, "origin/main"),
            "in_archive_128_bit": is_ancestor(ref, "archive/128-bit"),
        }
    return resolved


def check_v2_replay_manifest() -> dict:
    replay_dir = REPO_ROOT / "docs/v2-128/replay"
    headlines_path = replay_dir / "HEADLINES.tsv"
    selection_path = replay_dir / "SELECTION-V2.tsv"

    groups: dict[str, int] = {}
    total_headlines = 0
    with headlines_path.open(newline="") as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        for row in reader:
            g = row["group"]
            groups[g] = groups.get(g, 0) + 1
            total_headlines += 1

    total_rows = 0
    compiled_modules = 0
    pinned_refs = 0
    fixtures = 0
    with selection_path.open(newline="") as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        for row in reader:
            total_rows += 1
            if row.get("order") != "0":
                compiled_modules += 1
            elif row.get("rule") in ("toolchain", "library"):
                pinned_refs += 1
            elif row.get("rule") == "fixture":
                fixtures += 1

    return {
        "headline_groups": dict(sorted(groups.items())),
        "total_headlines": total_headlines,
        "selection_total_rows": total_rows,
        "selection_compiled_modules": compiled_modules,
        "selection_pinned_refs": pinned_refs,
        "selection_fixtures": fixtures,
    }


def check_v2_circuit_faerie_gold_facts() -> dict:
    stmt_src = (REPO_ROOT / "docs/v2-128/f5w24_statement.py").read_text()
    pool_src = (REPO_ROOT / "docs/v2-128/pin2/pool_v2_pin2.py").read_text()

    # Verify V2 width-24 nullifier, free output salts, zero empty leaf, and AS2D salt handling.
    has_nullifier_24 = "pub fn derive_nullifier_24(nullifier_key: &Digest24, salt: &Digest24)" in stmt_src
    has_zero_empty_leaf = "roots = [[0] * 10]" in stmt_src
    has_133_links = "assert len(raw) == 133" in stmt_src
    has_idle_blocks = all(
        s in stmt_src
        for s in (
            "write_permutation_24(trace, 3, [M31::ZERO; 24]",
            "write_permutation_24(&mut trace, 29, [M31::ZERO; 24]",
            "write_permutation_24(&mut trace, 32, [M31::ZERO; 24]",
        )
    )
    has_free_output_salt = "pub struct OutputNoteWitness24" in stmt_src and "pub salt: Digest24," in stmt_src
    has_second_slot_only_occ = "both.mul(z[11].mul(inv).sub(occ))" in stmt_src
    has_as2d_caller_salt = (
        "fn compute_deposit_append_w24(" in pool_src
        and "let commitment = note_commitment_24_pool(owner_key, amount, asset_id, salt);" in pool_src
        and "let lane_id = pair_forest_output_lane_24(&commitment)" in pool_src
    )
    has_v1_arms_in_v2_pool = (
        "AS2I" in pool_src and "AS2D" in pool_src and "AS2C" in pool_src and "ASQ2" in pool_src
        and "alongside existing `AS8I`, `AS8C`, `AS8D`, `ASQ8`, and `ASQ2`" in pool_src
    )

    # Extract copy schedule endpoint counts directly by running build_copy_schedule_24 logic.
    namespace: dict = {}
    m = re.search(
        r"def build_copy_schedule_24\(\):.*?(?=\ndef render_poseidon24_rs)",
        stmt_src,
        flags=re.S,
    )
    assert m is not None, "build_copy_schedule_24 not found"
    exec(m.group(0), namespace)
    sched = namespace["build_copy_schedule_24"]()

    # Recompute per-row producer/consumer slot counts for rows relevant to Faerie Gold.
    # Parse add(...) lines inside build_copy_schedule_24 for exact verification.
    prod_cnt = [0] * 1024
    cons_cnt = [0] * 1024
    # Run a lightweight replay of raw link construction from the source block.
    raw_lines = re.search(
        r"    raw = \[\].*?assert len\(raw\) == 133, len\(raw\)",
        m.group(0),
        flags=re.S,
    )
    assert raw_lines is not None
    raw_ns: dict = {}
    exec(textwrap.dedent(raw_lines.group(0)), raw_ns)
    for _, _, prow, _, crow, _ in raw_ns["raw"]:
        prod_cnt[prow] += 1
        cons_cnt[crow] += 1

    fg_rows = {
        "row_43_input_cm_out": {"row": 43, "prod": prod_cnt[43], "cons": cons_cnt[43]},
        "row_427_nf_final_state": {"row": 427, "prod": prod_cnt[427], "cons": cons_cnt[427]},
        "row_444_rec_perm0_abs": {"row": 444, "prod": prod_cnt[444], "cons": cons_cnt[444]},
        "row_460_rec_perm1_abs": {"row": 460, "prod": prod_cnt[460], "cons": cons_cnt[460]},
        "row_492_chg_perm0_abs": {"row": 492, "prod": prod_cnt[492], "cons": cons_cnt[492]},
        "row_508_chg_perm1_abs": {"row": 508, "prod": prod_cnt[508], "cons": cons_cnt[508]},
        "row_540_out_pair_left": {"row": 540, "prod": prod_cnt[540], "cons": cons_cnt[540]},
        "row_1019_spare_valaux": {"row": 1019, "prod": prod_cnt[1019], "cons": cons_cnt[1019]},
        "row_1021_spare_valaux": {"row": 1021, "prod": prod_cnt[1021], "cons": cons_cnt[1021]},
    }

    return {
        "has_nullifier_24": has_nullifier_24,
        "has_zero_empty_leaf": has_zero_empty_leaf,
        "has_133_links": has_133_links,
        "active_rows": sched["active_count"],
        "inactive_rows": 1024 - sched["active_count"],
        "has_idle_blocks_3_29_32": has_idle_blocks,
        "has_free_output_salt": has_free_output_salt,
        "has_second_slot_only_occupancy": has_second_slot_only_occ,
        "has_as2d_caller_salt_and_cm_lane": has_as2d_caller_salt,
        "has_v1_arms_in_v2_pool": has_v1_arms_in_v2_pool,
        "fg_candidate_rows": fg_rows,
    }


def check_v1_selection_count() -> dict:
    # Count selected Lean sources in origin/main review/check.py / SELECTION manifests.
    sel_files = git("ls-tree", "-r", "--name-only", "origin/main", "build/proofs/selection").splitlines()
    counts = {}
    for f in sel_files:
        if f.endswith(".tsv"):
            content = git("show", f"origin/main:{f}")
            counts[f] = max(0, len(content.splitlines()) - 1)
    return counts


def main() -> int:
    summary = {
        "refs": check_refs(),
        "v2_replay": check_v2_replay_manifest(),
        "v2_circuit_faerie_gold": check_v2_circuit_faerie_gold_facts(),
        "v1_selection_manifests": check_v1_selection_count(),
    }

    # Assertions matching PARITY.md claims.
    assert summary["refs"]["v1_withdraw_change_fix"]["in_origin_main"] is True
    assert summary["refs"]["v1_withdraw_change_fix"]["in_archive_128_bit"] is True
    for key in (
        "fg_design",
        "fg_docs",
        "fg_deposit",
        "fg_integrate",
        "fg_links",
        "fg_proof",
        "fg_residual",
        "fg_salts",
        "fg_wallet",
    ):
        assert summary["refs"][key]["in_origin_main"] is False, f"{key} unexpectedly in origin/main"
        assert summary["refs"][key]["in_archive_128_bit"] is False, f"{key} unexpectedly in archive/128-bit"

    fg = summary["v2_circuit_faerie_gold"]
    assert fg["has_nullifier_24"]
    assert fg["has_zero_empty_leaf"]
    assert fg["has_133_links"]
    assert fg["active_rows"] == 207 and fg["inactive_rows"] == 817
    assert fg["has_idle_blocks_3_29_32"]
    assert fg["has_free_output_salt"]
    assert fg["has_second_slot_only_occupancy"]
    assert fg["has_as2d_caller_salt_and_cm_lane"]
    # Every Faerie Gold producer/consumer row stays within the 2-per-row slot limit!
    rows = fg["fg_candidate_rows"]
    assert rows["row_427_nf_final_state"]["prod"] + 2 <= 2
    assert rows["row_492_chg_perm0_abs"]["cons"] + 1 <= 2 and rows["row_492_chg_perm0_abs"]["prod"] + 1 <= 2
    assert rows["row_508_chg_perm1_abs"]["cons"] + 1 <= 2 and rows["row_508_chg_perm1_abs"]["prod"] + 1 <= 2
    assert rows["row_444_rec_perm0_abs"]["cons"] + 1 <= 2
    assert rows["row_460_rec_perm1_abs"]["cons"] + 1 <= 2
    assert rows["row_43_input_cm_out"]["prod"] + 1 <= 2
    assert rows["row_540_out_pair_left"]["prod"] + 1 <= 2
    assert rows["row_1019_spare_valaux"]["cons"] + 1 <= 2
    assert rows["row_1021_spare_valaux"]["cons"] + 1 <= 2

    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
