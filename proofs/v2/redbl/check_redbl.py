#!/usr/bin/env python3
"""Offline verification of REDBL candidate receipts, CU reconciliations, and OOD bounds."""
from __future__ import annotations

import csv
import json
import math
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
REC = HERE / "receipts"
CUCEIL_SUM = HERE.parent / "cuceil8/receipts/summary.json"
HEAP = 7 * 8


def sha_cu(*sizes: int) -> int:
    return 85 + sum(max(10, n // 2) for n in sizes)


BINDING_SHA = sha_cu(28, 32, 32, 32, 32, 1, 8, 8, 316)


def verifier_sha_cu(parents: int, attempts: int, blocks: int) -> int:
    total = sha_cu(82, 316, 17, 848, 848, 32)
    total += 15 * sha_cu(39) + sha_cu(34, 37) + sha_cu(34, 25) + 10 * sha_cu(34, 545) + 54 * sha_cu(33)
    total += sha_cu(34, 2405) + attempts * sha_cu(35) + sha_cu(36) + sha_cu(33, 1, 32)
    total += sum(sha_cu(38, n) for n in (1800, 40, 240, 272, 2560, *([80] * 7))) + sha_cu(38)
    total += 58 * sha_cu(35) + sha_cu(33) + 18 * sha_cu(33) + 2 * (2 * sha_cu(34) + sha_cu(33))
    total += 2 * blocks * sha_cu(33)
    leaves = 21 * (sha_cu(2, 512, 32) + sha_cu(2, 160, 32) + sha_cu(2, 192))
    return total + leaves + parents * sha_cu(34, 32) + BINDING_SHA


def price_tx(r: dict[str, int]) -> int:
    v = (
        r["ver_insns"]
        + r["ver_mem"]
        + verifier_sha_cu(r["parents"], r["ood"], r["blocks"])
        + 1500 * r["ver_pda"]
        + 140
        + 103
        + HEAP
    )
    assert r["pool_find_pda"] == 0
    t = r["tokens"]
    marker_cpis = r["invokes"] - t - 1
    assert marker_cpis in (0, 1, 2, 3)
    p = (
        r["pool_insns"]
        + r["pool_mem"]
        + 1500 * r["pool_pda"]
        + 140
        + 124
        + 100
        + 200
        + 103
        + 103
        + sha_cu(24, r["carrier_len"] - 208)
        + sha_cu(20, 32, 40)
        + sha_cu(32, 32, 32)
        + BINDING_SHA
    )
    reg_sz, ent_sz = (256, 320) if r["v2_registry"] else (128, 192)
    translation = sum(n // 250 for n in (66220, 384, 200, 928, reg_sz, ent_sz, 1768))
    translation += 429 // 250 + (7 * 34) // 250 + (8 * 80) // 250
    translation += t * ((5 * 80) // 250)
    seed_cpis = 0 if marker_cpis == 0 else (1 if marker_cpis == 1 else 2)
    translation += marker_cpis * ((4 * 80) // 250) + seed_cpis * (384 // 250)
    p += 946 * r["invokes"] + translation + 150 * marker_cpis
    return v + p + r["noop_insns"] + r["token_insns"] + (2 + t) * HEAP


def check_ood_math() -> None:
    p = (1 << 31) - 1
    atom = Fraction((1 << 256) + p**5 - 1, p**5) / (1 << 256)
    # exact ceil(2^256 / p^5) / 2^256
    ceil_q = ((1 << 256) + p**5 - 1) // (p**5)
    atom = Fraction(ceil_q, 1 << 256)
    accepted = atom / (1 - p * atom)
    pa = p * atom
    assert pa < Fraction(1, 1 << 39)
    for k in (1, 2, 16):
        # Exact finite-k point-mass bound strictly <= accepted
        mass_k = atom * (1 - pa**k) / (1 - pa)
        assert mass_k < accepted
        if k == 1:
            assert mass_k == atom
        # Abort bound Rate.circle(k) = 3 * (p * atom)^k + 3 * accepted
        rc_k = 3 * (pa**k) + 3 * accepted
        # Verify Lean Rate.upper / Trial.Four.slack bound (p * atom)^k <= 1 / 2^39 holds for all k >= 1
        assert pa**k <= Fraction(1, 1 << 39)
        if k == 1:
            assert -122.43 < math.log2(float(rc_k)) < -122.41
        elif k == 2:
            assert -246.43 < math.log2(float(3 * pa**2)) < -246.41
            assert -153.43 < math.log2(float(rc_k)) < -153.41
        elif k == 16:
            assert -153.43 < math.log2(float(rc_k)) < -153.41


def check_summaries_and_counts() -> None:
    cu8 = json.loads(CUCEIL_SUM.read_text())
    base = json.loads((REC / "baseline_summary.json").read_text())
    assert base["peak_measured_cu"] == cu8["peak_measured_cu"] == 1279425
    assert base["ceilings"]["analytical_no_rare_events_poset"] == cu8["ceilings"]["analytical_no_rare_events_poset"] == 1292295
    assert base["ceilings"]["analytical_unconditional_poset"] == cu8["ceilings"]["analytical_unconditional_poset"] == 1336020
    assert base["ceilings"]["analytical_unconditional_naive_sort"] == cu8["ceilings"]["analytical_unconditional_naive_sort"] == 1336884

    variants = [
        ("baseline", 16),
        ("mask_u64", 16),
        ("mask_both", 16),
        ("mod_u64", 16),
        ("mod_u64_ood2", 2),
        ("mod_u64_ood1", 1),
        ("mod_both", 16),
        ("mod_both_ood2", 2),
        ("mod_both_ood1", 1),
    ]
    for name, ood_max in variants:
        s = json.loads((REC / f"{name}_summary.json").read_text())
        assert s["reconciled_cases"] == 28
        assert s["ood_cfg"]["ood_max_attempts"] == ood_max
        assert s["verifier_sha_max_calls"] == 245 + 1061 + 3 * ood_max + 16
        assert s["verifier_sha_max_cu"] == verifier_sha_cu(1061, 3 * ood_max, 8)
        d = s["deltas"]
        no_rare = (
            s["peak_measured_cu"]
            + d["odd_to_999"]
            + d["sort_to_poset_2943"]
            + d["active_p_extra"]
            + d["other_active_extra"]
            + d["asym_extra"]
            + d["pool_prefix_max_extra"]
            + d["ver_prefix_max_extra"]
        )
        w_query = no_rare + d["query_8blocks_43dups"]
        uncond = w_query + d["rare_p_extra"] + d["other_rare_extra"] + d["ood_retries"]
        assert s["ceilings"]["analytical_no_rare_events_poset"] == no_rare
        assert s["ceilings"]["analytical_with_8_query_blocks_poset"] == w_query
        assert s["ceilings"]["analytical_unconditional_poset"] == uncond
        assert s["ceilings"]["analytical_unconditional_naive_sort"] == uncond + (
            d["sort_to_naive_3807"] - d["sort_to_poset_2943"]
        )

    for name in ("mask_u64", "mod_u64", "mod_u64_ood1", "mod_both", "mod_both_ood1"):
        with (REC / f"{name}_counts.tsv").open() as f:
            rows = list(csv.DictReader(f, delimiter="\t"))
        assert len(rows) == 28
        s = json.loads((REC / f"{name}_summary.json").read_text())
        peak = 0
        for row in rows:
            r = {k: int(v) for k, v in row.items() if k != "case"}
            assert price_tx(r) == r["measured_cu"] == r["predicted_cu"]
            assert r["strict_pass"] == 1
            peak = max(peak, r["measured_cu"])
        assert peak == s["peak_measured_cu"]

    with (REC / "runs.tsv").open() as f:
        runs = list(csv.DictReader(f, delimiter="\t"))
    assert len(runs) == 27
    assert all(int(r["exit"]) == 0 and int(r["swaps"]) == 0 for r in runs)


def main() -> None:
    check_ood_math()
    check_summaries_and_counts()
    print("REDBL CHECKS PASSED: 9 ELF summaries, 5x28 reconciled counts, 27 run receipts, and OOD bounds verified.")


if __name__ == "__main__":
    main()
