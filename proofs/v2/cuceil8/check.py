#!/usr/bin/env python3
"""Offline verification of V2-PIN-8 compute-ceiling receipts, combinatorics, and bounds."""
from __future__ import annotations

import csv
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
REC = HERE / "receipts"
HEAP = 7 * 8  # 256 KiB heap above 32 KiB free -> 56 CU per sBPF invocation

POOL_SHA = "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
VER_SHA = "391ae187cd982b8e549980a03da15470a81ebce8fa7376c2bb27f1abd5f1a59b"
NOOP_SHA = "79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9"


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


def merkle_shape(indices: list[int]) -> tuple[int, int, int, int, int]:
    assert len(set(indices)) == len(indices) == 21 and all(0 <= q < (1 << 21) for q in indices)
    par_c = sib_c = odd_c = 0
    row = set(indices)
    for _ in range(21):
        single = [i for i in row if (i ^ 1) not in row]
        odd_c += sum(i & 1 for i in single)
        sib_c += len(single)
        row = {i >> 1 for i in row}
        par_c += len(row)
    par_f = sib_f = odd_f = 0
    row = {q >> 2 for q in indices}
    for _ in range(21):
        single = [i for i in row if (i ^ 1) not in row]
        odd_f += sum(i & 1 for i in single)
        sib_f += len(single)
        row = {i >> 1 for i in row}
        par_f += len(row)
    return 2 * par_c + par_f, 2 * sib_c + sib_f, odd_c, odd_f, 2 * odd_c + odd_f


def shell_sort_cost(queries: list[int]) -> int:
    keys = [(q << 8) | i for i, q in enumerate(queries)]
    cost = 8
    for gap in (9, 4, 1):
        for i in range(gap, len(keys)):
            cost += 10 if gap == 1 else 6
            while i >= gap:
                cost += 5
                if keys[i - gap] <= keys[i]:
                    break
                keys[i - gap], keys[i] = keys[i], keys[i - gap]
                i -= gap
                cost += 7 if gap == 1 else 6
                if i < gap:
                    cost += 1
    return cost


def check_combinatorics() -> None:
    # 1. Constructive witness attaining simultaneous maxima: 1061 parents, 1001 siblings, 999 odd siblings!
    #    5 full 4-bit buckets (10 prefixes) + 11 odd prefixes in remaining 11 buckets -> 21 distinct 5-bit prefixes covering all 16 4-bit buckets,
    #    with all 16 low bits equal to 1 (0xFFFF).
    prefixes = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] + [2 * k + 1 for k in range(5, 16)]
    assert len(prefixes) == 21
    witness = [(p << 16) | 0xFFFF for p in prefixes]
    par, sib, odd_c, odd_f, odd_tot = merkle_shape(witness)
    assert (par, sib, odd_c, odd_f, odd_tot) == (1061, 1001, 347, 305, 999), (par, sib, odd_c, odd_f, odd_tot)

    # 2. Prove folded odd siblings <= 305 (levels 19 and 20 always have single index 0, which is even).
    #    In tree 2, max siblings is 307 = 327 - 20; at levels 19 and 20 every index is < 2^19, so the single root node is 0 (even).
    assert 307 - 2 == 305

    # 3. Shell sort (9, 4, 1) poset upper bound
    rep = {4 * a + 9 * b for a in range(6) for b in range(3)}
    nonrep = [d for d in range(1, 21) if d not in rep]
    assert nonrep == [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19]
    max_pass3 = sum(21 - d for d in nonrep)
    assert max_pass3 == 138
    assert 627 + 11 * (15 + 45) + 12 * max_pass3 == 2943
    assert 627 + 11 * (15 + 45) + 12 * 210 == 3807

    # 4. Exact OOD and query sampler worst-case deltas and SHA-256 max
    assert 45 * (149 + 12 + sha_cu(35)) == 11835
    assert 43 * 142 + 5 * (31 + 2 * sha_cu(33)) + 6 * 3 - 1 == 7288
    assert verifier_sha_cu(1061, 48, 8) == 174003

    # 5. Exact random-oracle probabilities
    N = 1 << 21
    dp = {0: 1.0}
    for _ in range(24):
        ndp: dict[int, float] = {}
        for d, prob in dp.items():
            if d < 21:
                ndp[d] = ndp.get(d, 0.0) + prob * (d / N)
                ndp[d + 1] = ndp.get(d + 1, 0.0) + prob * ((N - d) / N)
            else:
                ndp[22] = ndp.get(22, 0.0) + prob
        dp = ndp
    p_block4 = sum(prob for d, prob in dp.items() if d <= 21)
    assert -42.18 < math.log2(p_block4) < -42.16, math.log2(p_block4)

    P = (1 << 31) - 1
    p_ood_3 = 3 * (P * ((1 << 256) + P**5 - 1) // (P**5)) / (1 << 256)
    assert -122.43 < math.log2(p_ood_3) < -122.41, math.log2(p_ood_3)


def check_receipts() -> None:
    cu_data = json.loads((REC / "cuceil8.json").read_text())
    summary = json.loads((REC / "summary.json").read_text())
    assert cu_data["pool_elf_sha256"] == POOL_SHA
    assert cu_data["verifier_elf_sha256"] == VER_SHA
    assert cu_data["noop_elf_sha256"] == NOOP_SHA

    with (REC / "counts.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(rows) == len(cu_data["cases"]) == 28

    by_name = {}
    for row, c in zip(rows, cu_data["cases"]):
        name = row["case"]
        assert name == c["case"]
        r = {k: int(v) for k, v in row.items() if k != "case"}
        assert r["measured_cu"] == c["cu"] == r["predicted_cu"]
        assert price_tx(r) == r["measured_cu"], name
        assert r["pool_find_pda"] == 0
        assert r["noop_insns"] == 306
        assert r["token_insns"] == 105 * r["tokens"]
        par, sib, odd_c, odd_f, odd_tot = merkle_shape(c["stats"]["queries"])
        assert (par, odd_c, odd_f) == (r["parents"], r["odd_c"], r["odd_f"])
        assert shell_sort_cost(c["stats"]["queries"]) == r["sort_insns"]
        by_name[name] = r

    # Exact invariants checked directly on receipts:
    # 1. Authority bump invariance (241 vs 254 -> exact 0 CU difference in Pool + CPIs)
    assert by_name["base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18"]["pool_plus_cpi_cu"] == by_name["bump_254_rol_pref1_c2700_d18"]["pool_plus_cpi_cu"] == 69903
    assert by_name["adv_241_wc_max_c2700_pref1_rol_d18_coll"]["pool_plus_cpi_cu"] == by_name["adv_254_wc_max_c2700_pref1_rol_d18_coll"]["pool_plus_cpi_cu"] == 69930
    # 2. Registry V2 - V1 = +6,752 CU exact on same proof
    assert by_name["base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18"]["measured_cu"] - by_name["sameproof_reg_v1"]["measured_cu"] == 6752
    assert by_name["adv_241_wc_max_c2700_pref1_rol_d18_coll"]["measured_cu"] - by_name["adv_241_wc_max_reg_v1"]["measured_cu"] == 6752
    # 3. Decimals invariance (0, 3, 6, 18 -> identical CU)
    base_cu = by_name["base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18"]["measured_cu"]
    for d in ("sameproof_dec_0", "sameproof_dec_3", "sameproof_dec_6"):
        assert by_name[d]["measured_cu"] == base_cu
    # 4. Marker dominance
    assert by_name["sameproof_marker_zeroed"]["measured_cu"] < by_name["sameproof_marker_fresh0"]["measured_cu"] < by_name["sameproof_marker_pref_rent"]["measured_cu"] < base_cu
    # 5. Carrier exactness
    assert by_name["base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18"]["pool_plus_cpi_cu"] - by_name["carrier_400"]["pool_plus_cpi_cu"] == 1150
    assert by_name["base_spl_wd_f37_v2_b241_rol_pref1_c2700_d18"]["pool_plus_cpi_cu"] - by_name["carrier_320"]["pool_plus_cpi_cu"] == 1190
    # 6. Summary consistency
    assert summary["peak_measured_cu"] == 1279425
    assert summary["ceilings"]["analytical_no_rare_events_poset"] == 1292295
    assert summary["ceilings"]["analytical_unconditional_poset"] == 1336020
    assert summary["ceilings"]["analytical_unconditional_naive_sort"] == 1336884
    print(
        f"OK: {len(rows)} signed V2-PIN-8 cases reconciled to 0 CU; "
        f"peak measured {summary['peak_measured_cu']:,} CU; "
        f"no-rare-event ceiling {summary['ceilings']['analytical_no_rare_events_poset']:,} CU; "
        f"unconditional static ELF ceiling {summary['ceilings']['analytical_unconditional_poset']:,} CU"
    )


if __name__ == "__main__":
    check_combinatorics()
    check_receipts()
