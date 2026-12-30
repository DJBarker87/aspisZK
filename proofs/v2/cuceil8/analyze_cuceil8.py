#!/usr/bin/env python3
"""Reconcile all V2-PIN-8 signed LiteSVM traces to 0 CU and compute exact ELF CFG bounds."""
from __future__ import annotations

import bisect
import csv
import json
import math
import struct
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

POOL_SHA = "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
VER_SHA = "391ae187cd982b8e549980a03da15470a81ebce8fa7376c2bb27f1abd5f1a59b"
NOOP_SHA = "79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9"
TOKEN_SHA = "53e587eee80c786bcfba1450397d92179a0f01def776d19fb4ddf690d64431cc"

SHA_KEY = "0x11f49d86"
CREATE_KEY = "0x9377323c"
FIND_KEY = "0x48504a38"
INVOKE_KEY = "0xd7449092"
MEM_KEYS = {"0x717cc4a3", "0x3770fb22", "0x5fdcde31", "0xb6fc1a11"}
OTHER_KEYS = {"0xd56b5fe9", "0xa226d3eb", "0xbf7188f6", "0x85532d94", "0x5d2245e4"}
HEAP = 7 * 8  # 256 KiB heap, first 32 KiB free -> 56 CU per sBPF invocation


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


def text_section(buf: bytes) -> list[tuple[int, int, int, int]]:
    base = struct.unpack_from("<Q", buf, 40)[0]
    for i in range(struct.unpack_from("<H", buf, 60)[0]):
        flags, _, at, size = struct.unpack_from("<4Q", buf, base + 64 * i + 8)
        if flags & 4:
            return list(struct.iter_unpack("<BBhi", buf[at : at + size]))
    raise ValueError("missing executable section")


def collect_raw_dir(tdir: Path) -> list[dict]:
    rows = []
    for file in sorted(tdir.glob("*.regs")):
        regs = file.read_bytes()
        insns = file.with_suffix(".insns").read_bytes()
        assert len(regs) == len(insns) * 12, (file, len(regs), len(insns))
        pc = [x[0] for x in struct.iter_unpack("<88xQ", regs)]
        calls = Counter()
        flow = Counter()
        for i, (op, reg, _, imm) in enumerate(struct.iter_unpack("<BBhi", insns)):
            if (op & 7) == 5:
                flow[(pc[i], pc[i + 1] if i + 1 < len(pc) else -1)] += 1
            if op == 0x85 and reg == 0:
                args = struct.unpack_from("<4Q", regs, 96 * i + 8)
                sizes = tuple(n if n < 1_000_000 else None for n in args)
                calls[(pc[i], hex(imm & 0xFFFFFFFF), *sizes)] += 1
        rows.append(
            dict(
                elf=file.with_suffix(".exec.sha256").read_text().strip(),
                start=pc[0],
                total=len(pc),
                jumps=[[*k, v] for k, v in sorted(flow.items())],
                calls=[[*k, v] for k, v in calls.items()],
            )
        )
    assert rows, f"empty trace dir {tdir}"
    return rows


def replay_flow(trace: dict, code: list[tuple[int, int, int, int]], edges: Counter):
    incoming = Counter({trace["start"]: 1})
    departures = Counter()
    for a, b, n in trace["jumps"]:
        op, reg, offset, imm = code[a]
        assert (op & 7) == 5 and n > 0 and -1 <= b < len(code)
        if op == 0x85:
            assert b == a + 1 + (imm if reg == 16 else 0)
        elif op not in (0x95, 0x8D):
            assert b == a + 1 + offset or (op != 5 and b == a + 1)
        departures[a] += n
        incoming[b] += n
        edges[(a, b)] += n
    assert incoming[-1] == 1
    counts = [0] * len(code)
    for pc, (op, reg, _, _) in enumerate(code):
        n = incoming[pc]
        if (op & 7) == 5:
            assert n == departures[pc]
        else:
            incoming[pc + 1] += n
        if op:
            counts[pc] = n
    assert sum(counts) == trace["total"]
    calls = Counter()
    mem_cu = 0
    for pc, key, _, _, size, _, n in trace["calls"]:
        op, reg, _, imm = code[pc]
        assert op == 0x85 and reg == 0 and int(key, 16) == (imm & 0xFFFFFFFF)
        calls[key] += n
        if key in MEM_KEYS:
            mem_cu += max(10, size // 250) * n
    assert set(calls) <= MEM_KEYS | OTHER_KEYS | {SHA_KEY, CREATE_KEY, FIND_KEY, INVOKE_KEY}
    assert sum(calls.values()) == sum(counts[i] for i, x in enumerate(code) if x[:2] == (133, 0))
    return counts, calls, mem_cu


def price_tx(row: dict) -> int:
    # Verifier component
    v = (
        row["ver_insns"]
        + row["ver_mem"]
        + verifier_sha_cu(row["parents"], row["ood"], row["blocks"])
        + 1500 * row["ver_pda"]
        + 140  # clock
        + 103  # set_return_data (888 B -> 888/250=3 + 100? Wait: 100 + 888/250 = 103)
        + HEAP
    )
    # Pool component
    assert row["pool_find_pda"] == 0, f"unexpected find_pda in {row['case']}"
    t = row["tokens"]
    marker_cpis = row["invokes"] - t - 1
    assert marker_cpis in (0, 1, 2, 3), (row["case"], marker_cpis)
    p = (
        row["pool_insns"]
        + row["pool_mem"]
        + 1500 * row["pool_pda"]
        + 140  # clock
        + 124  # rent
        + 100  # stack_height
        + 200  # two empty set_return_data clears (2 * 100)
        + 103  # get_return_data (888 B)
        + 103  # final set_return_data (888 B)
    )
    # Pool 4 SHA-256 calls: carrier suffix, marker seed, marker address, binding
    p += sha_cu(24, row["carrier_len"] - 208) + sha_cu(20, 32, 40) + sha_cu(32, 32, 32) + BINDING_SHA
    # CPI translation costs (Agave 4.2.1):
    # Verifier CPI account data sizes: proof(66220), master(384), ckpt(200), lane(928), reg, ent, vcheck(1768)
    reg_sz, ent_sz = (256, 320) if row["v2_registry"] else (128, 192)
    # Note: 128//250 = 0, 192//250 = 0 vs 256//250 = 1, 320//250 = 1 -> +2 CU for V2!
    translation = sum(n // 250 for n in (66220, 384, 200, 928, reg_sz, ent_sz, 1768))
    translation += 429 // 250 + (7 * 34) // 250 + (8 * 80) // 250
    # Token CPIs: each passes 5 AccountInfos (5*80//250 = 1), 4 metas (4*34//250=0), 10B ix data (0), account data all <250 (165,82,165,0) -> 1 CU each
    translation += t * ((5 * 80) // 250)
    # System CPIs for marker: each passes 4 AccountInfos (4*80//250 = 1), plus master (384B -> 1 CU) on seed CPIs!
    # Wait:
    #   marker_cpis == 0: 0
    #   marker_cpis == 1 (create_account_with_seed): 1 info + 1 master = 2
    #   marker_cpis == 2 (allocate_with_seed + assign_with_seed): 2 infos + 2 master = 4
    #   marker_cpis == 3 (transfer + allocate_with_seed + assign_with_seed): 3 infos + 2 master (transfer has no master meta!) = 5
    seed_cpis = 0 if marker_cpis == 0 else (1 if marker_cpis == 1 else 2)
    translation += marker_cpis * ((4 * 80) // 250) + seed_cpis * (384 // 250)
    p += 946 * row["invokes"] + translation + 150 * marker_cpis
    return v + p + row["noop_insns"] + row["token_insns"] + (2 + t) * HEAP


def arm_len_to(code, start, merge, limit=15):
    cur = start
    steps = 0
    seen = set()
    while cur != merge and steps < limit:
        if cur in seen or cur < 0 or cur >= len(code):
            return None
        seen.add(cur)
        op, _, off, _ = code[cur]
        if op == 0:
            cur += 1
            continue
        steps += 1
        if op == 0x05:
            cur = cur + 1 + off
        elif (op & 7) == 5:
            return None
        else:
            cur += 1
    return steps if cur == merge else None


def main() -> None:
    if len(sys.argv) != 5:
        sys.exit("usage: analyze_cuceil8.py ELF_DIR CUCEIL8_JSON TRACE_ROOT OUT_DIR")
    elf_dir = Path(sys.argv[1])
    cu_json = json.loads(Path(sys.argv[2]).read_text())
    trace_root = Path(sys.argv[3])
    out_dir = Path(sys.argv[4])
    out_dir.mkdir(parents=True, exist_ok=True)

    pool_buf = (elf_dir / "aspis_pool.so").read_bytes()
    ver_buf = (elf_dir / "aspis_r1_cost_probe_program.so").read_bytes()
    noop_buf = (elf_dir / "spl_noop.so").read_bytes()
    assert sha256(pool_buf).hexdigest() == POOL_SHA
    assert sha256(ver_buf).hexdigest() == VER_SHA
    assert sha256(noop_buf).hexdigest() == NOOP_SHA

    pcode = text_section(pool_buf)
    vcode = text_section(ver_buf)

    ver_edges_all = Counter()
    pool_edges_all = Counter()
    per_case_ver_edges = {}
    rows = []

    for c in cu_json["cases"]:
        name = c["case"]
        tdir = trace_root / name
        traces = collect_raw_dir(tdir)
        by_h = Counter(t["elf"] for t in traces)
        assert by_h[POOL_SHA] == 1 and by_h[VER_SHA] == 1 and by_h[NOOP_SHA] == 1, (name, by_h)
        assert set(by_h) <= {POOL_SHA, VER_SHA, NOOP_SHA, TOKEN_SHA}
        noop_t = next(t for t in traces if t["elf"] == NOOP_SHA)
        tok_ts = [t for t in traces if t["elf"] == TOKEN_SHA]
        assert all(t["total"] == 105 for t in tok_ts), [t["total"] for t in tok_ts]

        ve_local = Counter()
        pe_local = Counter()
        v_cnt, v_calls, v_mem = replay_flow(next(t for t in traces if t["elf"] == VER_SHA), vcode, ve_local)
        p_cnt, p_calls, p_mem = replay_flow(next(t for t in traces if t["elf"] == POOL_SHA), pcode, pe_local)
        ver_edges_all.update(ve_local)
        pool_edges_all.update(pe_local)
        per_case_ver_edges[name] = (v_cnt, ve_local)

        parents = sum(v_cnt[i] for i in range(4492, 5944) if vcode[i][:2] == (133, 0))
        ood = v_cnt[6092]
        blocks = v_cnt[8683]
        assert v_calls[SHA_KEY] == 245 + parents + ood + 2 * blocks, (name, v_calls[SHA_KEY], parents, ood, blocks)
        assert p_calls[SHA_KEY] == 4
        assert p_calls[FIND_KEY] == 0
        assert v_cnt[8683] == v_cnt[8692]
        odd_c = v_cnt[5619] + v_cnt[5780]
        odd_f = v_cnt[4509] + v_cnt[4618]
        sort_insns = sum(v_cnt[2119:2186])
        assert 2 * odd_c + odd_f == c["stats"]["total_odd_sibs"], (name, odd_c, odd_f, c["stats"]["total_odd_sibs"])
        assert sort_insns == c["stats"]["shell_sort_cost"], (name, sort_insns, c["stats"]["shell_sort_cost"])

        row = dict(
            case=name,
            measured_cu=c["cu"],
            strict_pass=int(c["strict_pass"]),
            native=int(c["native"]),
            withdrawal=int(c["withdrawal"]),
            fee=c["fee"],
            v2_registry=int(c["v2_registry"]),
            vault_auth_bump=c["vault_auth_bump"],
            initial_leaves=c["initial_leaves"],
            carrier_len=c["carrier_len"],
            decimals=c["decimals"],
            occ_second=int(c["occ_second"]),
            ver_insns=sum(v_cnt),
            ver_mem=v_mem,
            ver_pda=v_calls[CREATE_KEY],
            ver_sha_calls=v_calls[SHA_KEY],
            ood=ood,
            blocks=blocks,
            parents=parents,
            odd_c=odd_c,
            odd_f=odd_f,
            sort_insns=sort_insns,
            pool_insns=sum(p_cnt),
            pool_mem=p_mem,
            pool_pda=p_calls[CREATE_KEY],
            pool_find_pda=p_calls[FIND_KEY],
            invokes=p_calls[INVOKE_KEY],
            tokens=len(tok_ts),
            token_insns=sum(t["total"] for t in tok_ts),
            noop_insns=noop_t["total"],
        )
        pred = price_tx(row)
        assert pred == row["measured_cu"], f"MISMATCH on {name}: pred={pred} meas={row['measured_cu']} diff={pred-row['measured_cu']} row={row}"
        row["predicted_cu"] = pred
        row["ver_total_cu"] = (
            row["ver_insns"] + row["ver_mem"] + verifier_sha_cu(parents, ood, blocks) + 1500 * row["ver_pda"] + 140 + 103 + HEAP
        )
        row["pool_plus_cpi_cu"] = pred - row["ver_total_cu"]
        rows.append(row)

    print(f"RECONCILED ALL {len(rows)} SIGNED PIN-8 CASES TO EXACT 0 CU ERROR!")
    with (out_dir / "counts.tsv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

    # Static branch audit on the peak case (adv_241_wc_max_c2700_pref1_rol_d18_coll)
    peak = max(rows, key=lambda r: r["measured_cu"])
    peak_v_cnt, peak_ve = per_case_ver_edges[peak["case"]]

    # Across ALL cases in our sweep, identify which diamond_p / diamond_other / asym_diamond sites EVER took both arms!
    active_p_extra = 0
    rare_p_extra = 0
    other_active_extra = 0
    other_rare_extra = 0
    asym_extra = 0
    active_p_sites = rare_p_sites = 0
    active_p_execs = rare_p_execs = 0

    for pc, cnt in enumerate(peak_v_cnt):
        if cnt == 0:
            continue
        op, reg, off, imm = vcode[pc]
        if (op & 7) != 5 or op in (0x05, 0x85, 0x8D, 0x95):
            continue
        t_tgt, f_tgt = pc + 1 + off, pc + 1
        t_peak, f_peak = peak_ve[(pc, t_tgt)], peak_ve[(pc, f_tgt)]
        t_all, f_all = ver_edges_all[(pc, t_tgt)], ver_edges_all[(pc, f_tgt)]
        l_f2t = arm_len_to(vcode, f_tgt, t_tgt)
        if l_f2t is not None:
            if imm in (2147483646, 2147483647):
                if t_all > 0 and f_all > 0:
                    active_p_sites += 1
                    active_p_execs += t_peak + f_peak
                    active_p_extra += t_peak * l_f2t
                elif f_all == 0:
                    rare_p_sites += 1
                    rare_p_execs += t_peak
                    rare_p_extra += t_peak * l_f2t
            else:
                if t_all > 0 and f_all > 0:
                    other_active_extra += t_peak * l_f2t
                elif f_all == 0:
                    other_rare_extra += t_peak * l_f2t
            continue
        l_t2f = arm_len_to(vcode, t_tgt, f_tgt)
        if l_t2f is not None:
            if t_all > 0 and f_all > 0:
                other_active_extra += f_peak * l_t2f
            elif t_all == 0:
                other_rare_extra += f_peak * l_t2f
            continue
        # Check short reconverging diamond
        def trace_p(st, lim=12):
            cur = st; out = []; seen = set()
            for _ in range(lim):
                if cur in seen or cur < 0 or cur >= len(vcode): break
                seen.add(cur); out.append(cur)
                qop, _, qoff, _ = vcode[cur]
                if qop == 0: cur += 1; continue
                if qop == 0x05: cur = cur + 1 + qoff
                elif (qop & 7) == 5: break
                else: cur += 1
            return out
        pt, pf = trace_p(t_tgt), trace_p(f_tgt)
        common = set(pt) & set(pf)
        if common:
            best = min(
                (
                    sum(1 for x in pt[: pt.index(m)] if vcode[x][0] != 0)
                    + sum(1 for x in pf[: pf.index(m)] if vcode[x][0] != 0),
                    sum(1 for x in pt[: pt.index(m)] if vcode[x][0] != 0),
                    sum(1 for x in pf[: pf.index(m)] if vcode[x][0] != 0),
                )
                for m in common
            )
            _, lt, lf = best
            if lf > lt:
                asym_extra += t_peak * (lf - lt)
            elif lt > lf:
                asym_extra += f_peak * (lt - lf)

    # Analytical deltas above peak:
    odd_delta = (347 - peak["odd_c"]) * 19 + (305 - peak["odd_f"]) * 9
    sort_delta_emp = max(0, 1755 - peak["sort_insns"])
    sort_delta_poset = 2943 - peak["sort_insns"]
    sort_delta_naive = 3807 - peak["sort_insns"]
    ood_delta = 45 * (149 + 12 + sha_cu(35))
    query_delta = 43 * 142 + 5 * (31 + 2 * sha_cu(33)) + 6 * 3 - 1
    # Unique-account prefix collisions: peak already has 3 colliding pairs (dest, payout, proof) -> 27 CU in Pool;
    # theoretical remaining max in Pool require_unique_accounts (187*9) + invoke lookup (~360) + Verifier distinct (21*9):
    pool_prefix_delta = (190 - 3) * 9 + 360
    ver_prefix_delta = 21 * 9

    # Bounds summary
    no_rare_poset = (
        peak["measured_cu"]
        + odd_delta
        + sort_delta_poset
        + active_p_extra
        + other_active_extra
        + asym_extra
        + pool_prefix_delta
        + ver_prefix_delta
    )
    uncond_poset = no_rare_poset + rare_p_extra + other_rare_extra + ood_delta + query_delta
    uncond_naive = uncond_poset + (sort_delta_naive - sort_delta_poset)

    summary = dict(
        peak_case=peak["case"],
        peak_measured_cu=peak["measured_cu"],
        peak_ver_cu=peak["ver_total_cu"],
        peak_pool_plus_cpi_cu=peak["pool_plus_cpi_cu"],
        peak_parents=peak["parents"],
        peak_odd_c=peak["odd_c"],
        peak_odd_f=peak["odd_f"],
        peak_sort_insns=peak["sort_insns"],
        deltas=dict(
            odd_to_999=odd_delta,
            sort_to_emp_1755=sort_delta_emp,
            sort_to_poset_2943=sort_delta_poset,
            sort_to_naive_3807=sort_delta_naive,
            active_p_extra=active_p_extra,
            active_p_sites=active_p_sites,
            active_p_execs=active_p_execs,
            other_active_extra=other_active_extra,
            asym_extra=asym_extra,
            pool_prefix_max_extra=pool_prefix_delta,
            ver_prefix_max_extra=ver_prefix_delta,
            rare_p_extra=rare_p_extra,
            rare_p_sites=rare_p_sites,
            rare_p_execs=rare_p_execs,
            other_rare_extra=other_rare_extra,
            ood_45_retries=ood_delta,
            query_8blocks_43dups=query_delta,
        ),
        ceilings=dict(
            measured_adversarial_peak=peak["measured_cu"],
            analytical_no_rare_events_poset=no_rare_poset,
            analytical_unconditional_poset=uncond_poset,
            analytical_unconditional_naive_sort=uncond_naive,
        ),
        verifier_sha_max_calls=1370,
        verifier_sha_max_cu=verifier_sha_cu(1061, 48, 8),
    )
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
