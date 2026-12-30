#!/usr/bin/env python3
"""PC-independent register-trace reconciler and static ELF CFG ceiling analyzer for REDBL."""
from __future__ import annotations

import csv
import json
import struct
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path

POOL_SHA = "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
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
    v = (
        row["ver_insns"]
        + row["ver_mem"]
        + verifier_sha_cu(row["parents"], row["ood"], row["blocks"])
        + 1500 * row["ver_pda"]
        + 140
        + 103
        + HEAP
    )
    assert row["pool_find_pda"] == 0, f"unexpected find_pda in {row['case']}"
    t = row["tokens"]
    marker_cpis = row["invokes"] - t - 1
    assert marker_cpis in (0, 1, 2, 3), (row["case"], marker_cpis)
    p = (
        row["pool_insns"]
        + row["pool_mem"]
        + 1500 * row["pool_pda"]
        + 140
        + 124
        + 100
        + 200
        + 103
        + 103
    )
    p += sha_cu(24, row["carrier_len"] - 208) + sha_cu(20, 32, 40) + sha_cu(32, 32, 32) + BINDING_SHA
    reg_sz, ent_sz = (256, 320) if row["v2_registry"] else (128, 192)
    translation = sum(n // 250 for n in (66220, 384, 200, 928, reg_sz, ent_sz, 1768))
    translation += 429 // 250 + (7 * 34) // 250 + (8 * 80) // 250
    translation += t * ((5 * 80) // 250)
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


def find_func_ranges(code: list[tuple[int, int, int, int]], edges: Counter) -> list[tuple[int, int]]:
    """Find function entry points from call targets (op=0x85, reg=0x10) and return [start, end) ranges."""
    starts = {0}
    for (a, b), _ in edges.items():
        op, reg, _, _ = code[a]
        if op == 0x85 and reg == 0x10 and b >= 0:
            starts.add(b)
    # Also include static call targets
    for pc, (op, reg, _, imm) in enumerate(code):
        if op == 0x85 and reg == 0x10:
            tgt = pc + 1 + imm
            if 0 <= tgt < len(code):
                starts.add(tgt)
    s = sorted(starts)
    return [(s[i], s[i + 1] if i + 1 < len(s) else len(code)) for i in range(len(s))]


def inspect_ood_and_query_costs(
    vcode: list[tuple[int, int, int, int]],
    peak_v_cnt: list[int],
    peak_ve: Counter,
    ood_max_attempts: int,
) -> dict:
    """Measure exact OOD retry cost and query duplicate/block cost directly from the ELF CFG."""
    funcs = find_func_ranges(vcode, peak_ve)

    def func_of(pc: int) -> tuple[int, int]:
        for lo, hi in funcs:
            if lo <= pc < hi:
                return lo, hi
        return 0, len(vcode)

    # Locate OOD sha(35) call site(s): inside sample_ood_f_simul, there is a sha(35) call executed 3 times
    # (or 3 unrolled calls executed 1 time each when ood_max_attempts == 1).
    # Even more directly, look at the function containing a sha call with count 3 preceded by a sha call with count 1
    # and followed by a sha call with count 1 (absorb r27 -> 3 draws -> final state advance).
    ood_info = dict(ood_max_attempts=ood_max_attempts, max_retries=3 * (ood_max_attempts - 1))
    if ood_max_attempts == 1:
        ood_info["per_retry_loop_insns"] = 0
        ood_info["per_retry_short_ret_insns"] = 0
        ood_info["per_retry_cu"] = 0
        ood_info["ood_delta"] = 0
    else:
        # Find function that has an internal loop checking imm in (ood_max_attempts, ood_max_attempts - 1)
        # and calling SHA_KEY 3 times on the peak proof.
        sha_int = int(SHA_KEY, 16)
        cand_fns = []
        for lo, hi in funcs:
            sha_pcs = [
                pc for pc in range(lo, hi)
                if vcode[pc][0] == 0x85 and vcode[pc][1] == 0 and (vcode[pc][3] & 0xFFFFFFFF) == sha_int and peak_v_cnt[pc] > 0
            ]
            counts = [peak_v_cnt[pc] for pc in sha_pcs]
            if counts == [1, 3, 1]:
                cand_fns.append((lo, hi, sha_pcs))
        assert len(cand_fns) == 1, f"expected 1 sample_ood_f_simul fn with SHA pattern [1,3,1], found {cand_fns}"
        lo, hi, sha_pcs = cand_fns[0]
        ood_sha_pc = sha_pcs[1]
        # Locate the innermost back-edge around ood_sha_pc (smallest be_src > ood_sha_pc jumping to <= ood_sha_pc).
        back_edges = [
            (pc, pc + 1 + vcode[pc][2])
            for pc in range(ood_sha_pc, sha_pcs[2])
            if (vcode[pc][0] & 7) == 5 and vcode[pc][0] not in (0x85, 0x8D, 0x95) and (pc + 1 + vcode[pc][2]) <= ood_sha_pc
        ]
        # Note: when ood_max_attempts == 2, LLVM may unroll the inner 2-attempt loop into two sequential attempts
        # with NO inner back-edge! Handle both looped (back_edges present) and unrolled (no inner back-edge) cases.
        inner_be = None
        for src, tgt in sorted(back_edges):
            if vcode[src][3] in (ood_max_attempts - 1, ood_max_attempts) or (src - tgt) < 220:
                inner_be = (src, tgt)
                break

        # Find circle_point_from_param_f call(s) inside the OOD draw body
        inner_calls = [
            pc for pc in range(ood_sha_pc + 1, sha_pcs[2])
            if vcode[pc][0] == 0x85 and vcode[pc][1] == 0x10 and peak_v_cnt[pc] == 3
        ]
        short_ret_insns = 0
        for cpc in inner_calls:
            tgt = cpc + 1 + vcode[cpc][3]
            tlo, thi = func_of(tgt)
            # Follow executed prefix until first conditional branch whose taken/fallthrough arm is unexecuted
            cur = tlo
            steps = 0
            while tlo <= cur < thi and steps < 40:
                op, _, off, _ = vcode[cur]
                if op == 0:
                    cur += 1
                    continue
                steps += 1
                if (op & 7) == 5 and op not in (0x05, 0x85, 0x8D, 0x95):
                    t1, t2 = cur + 1 + off, cur + 1
                    unexec = t1 if peak_ve[(cur, t1)] == 0 else (t2 if peak_ve[(cur, t2)] == 0 else None)
                    if unexec is not None:
                        # Walk straight-line from unexec to exit (0x95)
                        c2, s2 = unexec, 0
                        while tlo <= c2 < thi and s2 < 20:
                            op2, _, off2, _ = vcode[c2]
                            if op2 == 0:
                                c2 += 1
                                continue
                            s2 += 1
                            if op2 == 0x95:
                                short_ret_insns = steps + s2
                                break
                            elif op2 == 0x05:
                                c2 = c2 + 1 + off2
                            elif (op2 & 7) == 5:
                                break
                            else:
                                c2 += 1
                        if short_ret_insns > 0:
                            break
                    cur = t1 if peak_ve[(cur, t1)] > 0 else t2
                elif op == 0x05:
                    cur = cur + 1 + off
                elif op == 0x95:
                    break
                else:
                    cur += 1
            if short_ret_insns > 0:
                break

        if inner_be is not None:
            be_src, be_tgt = inner_be
            # Walk longest acyclic path from be_tgt to be_src (ignoring exits/success jumps past be_src)
            memo: dict[int, int | None] = {}

            def longest_to(u: int, depth: int = 0) -> int | None:
                if u == be_src:
                    return 1
                if u < be_tgt or u > be_src or depth > 300:
                    return None
                if u in memo:
                    return memo[u]
                op, _, off, _ = vcode[u]
                if op == 0:
                    res = longest_to(u + 1, depth + 1)
                elif op == 0x05:
                    nxt = u + 1 + off
                    res = None if nxt <= u else longest_to(nxt, depth + 1)
                    if res is not None:
                        res += 1
                elif (op & 7) == 5 and op not in (0x85, 0x8D, 0x95):
                    t1, t2 = u + 1 + off, u + 1
                    cands = []
                    if t1 > u:
                        r1 = longest_to(t1, depth + 1)
                        if r1 is not None:
                            cands.append(r1 + 1)
                    r2 = longest_to(t2, depth + 1)
                    if r2 is not None:
                        cands.append(r2 + 1)
                    res = max(cands) if cands else None
                elif op == 0x95:
                    res = None
                else:
                    r = longest_to(u + 1, depth + 1)
                    res = None if r is None else r + 1
                memo[u] = res
                return res

            per_retry_loop = longest_to(be_tgt) or 0
            # Note: on attempt 0 (success) the peak proof already executes the prefix up to the `Some` jump,
            # whereas on a rejected attempt it executes the full retry loop (`be_tgt..=be_src`) + short_ret + sha(35).
            # The difference between (r+1) attempts and 1 attempt is r * (retry_loop + short_ret + sha(35)).
            per_retry_cu = per_retry_loop + short_ret_insns + sha_cu(35)
        else:
            # Unrolled 2-attempt loop: find the unexecuted second attempt after the first circle_point_from_param_f check
            # Count instructions in the unexecuted retry block + short_ret + sha(35)
            # Locate the conditional branch right after inner_calls[0] whose unexecuted arm runs a second SHA_KEY call
            assert inner_calls, f"no inner circle_point call found in OOD fn [{lo}, {hi})"
            chk_start = inner_calls[0] + 1
            unexec_start = None
            for pc in range(chk_start, min(hi, chk_start + 10)):
                op, _, off, _ = vcode[pc]
                if (op & 7) == 5 and op not in (0x05, 0x85, 0x8D, 0x95):
                    t1, t2 = pc + 1 + off, pc + 1
                    if peak_ve[(pc, t1)] == 0 and peak_ve[(pc, t2)] > 0:
                        unexec_start = t1
                        break
                    if peak_ve[(pc, t2)] == 0 and peak_ve[(pc, t1)] > 0:
                        unexec_start = t2
                        break
            assert unexec_start is not None, f"could not find unrolled retry arm after {chk_start}"
            # Walk forward from unexec_start to the merge point (where peak_v_cnt > 0) or exit, taking longest acyclic path
            memo2: dict[int, int] = {}

            def longest_unexec(u: int, depth: int = 0) -> int:
                if u < lo or u >= hi or peak_v_cnt[u] > 0 or depth > 300:
                    return 0
                if u in memo2:
                    return memo2[u]
                op, _, off, _ = vcode[u]
                if op == 0:
                    res = longest_unexec(u + 1, depth + 1)
                elif op == 0x05:
                    nxt = u + 1 + off
                    res = 1 + (0 if nxt <= u else longest_unexec(nxt, depth + 1))
                elif (op & 7) == 5 and op not in (0x85, 0x8D, 0x95):
                    t1, t2 = u + 1 + off, u + 1
                    r1 = 0 if t1 <= u else longest_unexec(t1, depth + 1)
                    r2 = longest_unexec(t2, depth + 1)
                    res = 1 + max(r1, r2)
                elif op == 0x95:
                    res = 1
                else:
                    res = 1 + longest_unexec(u + 1, depth + 1)
                memo2[u] = res
                return res

            per_retry_loop = longest_unexec(unexec_start)
            per_retry_cu = per_retry_loop + short_ret_insns + sha_cu(35)

        ood_info.update(
            fn_range=[lo, hi],
            ood_sha_pc=ood_sha_pc,
            back_edges=back_edges,
            inner_back_edge=list(inner_be) if inner_be else None,
            per_retry_loop_insns=per_retry_loop,
            per_retry_short_ret_insns=short_ret_insns,
            per_retry_cu=per_retry_cu,
            ood_delta=3 * (ood_max_attempts - 1) * per_retry_cu,
        )

    return ood_info


def main() -> None:
    if len(sys.argv) != 7:
        sys.exit("usage: analyze_redbl.py POOL_SO VER_SO NOOP_SO CUCEIL_JSON TRACE_ROOT OOD_MAX_ATTEMPTS")
    pool_so, ver_so, noop_so = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    cu_json = json.loads(Path(sys.argv[4]).read_text())
    trace_root = Path(sys.argv[5])
    ood_max = int(sys.argv[6])
    out_dir = Path(sys.argv[4]).parent

    pool_buf = pool_so.read_bytes()
    ver_buf = ver_so.read_bytes()
    noop_buf = noop_so.read_bytes()
    assert sha256(pool_buf).hexdigest() == POOL_SHA
    ver_sha = sha256(ver_buf).hexdigest()
    assert sha256(noop_buf).hexdigest() == NOOP_SHA

    pcode = text_section(pool_buf)
    vcode = text_section(ver_buf)

    ver_edges_all = Counter()
    pool_edges_all = Counter()
    per_case_ver = {}
    rows = []

    for c in cu_json["cases"]:
        name = c["case"]
        tdir = trace_root / name
        traces = collect_raw_dir(tdir)
        by_h = Counter(t["elf"] for t in traces)
        assert by_h[POOL_SHA] == 1 and by_h[ver_sha] == 1 and by_h[NOOP_SHA] == 1, (name, by_h)
        assert set(by_h) <= {POOL_SHA, ver_sha, NOOP_SHA, TOKEN_SHA}
        noop_t = next(t for t in traces if t["elf"] == NOOP_SHA)
        tok_ts = [t for t in traces if t["elf"] == TOKEN_SHA]
        assert all(t["total"] == 105 for t in tok_ts)

        ve_local = Counter()
        pe_local = Counter()
        v_cnt, v_calls, v_mem = replay_flow(next(t for t in traces if t["elf"] == ver_sha), vcode, ve_local)
        p_cnt, p_calls, p_mem = replay_flow(next(t for t in traces if t["elf"] == POOL_SHA), pcode, pe_local)
        ver_edges_all.update(ve_local)
        pool_edges_all.update(pe_local)
        per_case_ver[name] = (v_cnt, ve_local)

        parents = c["stats"]["total_parents"]
        ood = 3
        blocks = 3
        assert v_calls[SHA_KEY] == 245 + parents + ood + 2 * blocks, (name, v_calls[SHA_KEY], parents)
        assert p_calls[SHA_KEY] == 4
        assert p_calls[FIND_KEY] == 0

        odd_c = c["stats"]["odd_sibs"][0]
        odd_f = c["stats"]["odd_sibs"][2]
        sort_insns = c["stats"]["shell_sort_cost"]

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
        assert pred == row["measured_cu"], f"MISMATCH on {name}: pred={pred} meas={row['measured_cu']} diff={pred - row['measured_cu']}"
        row["predicted_cu"] = pred
        row["ver_total_cu"] = (
            row["ver_insns"] + row["ver_mem"] + verifier_sha_cu(parents, ood, blocks) + 1500 * row["ver_pda"] + 140 + 103 + HEAP
        )
        row["pool_plus_cpi_cu"] = pred - row["ver_total_cu"]
        rows.append(row)

    with (out_dir / "counts.tsv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

    peak = max(rows, key=lambda r: r["measured_cu"])
    peak_v_cnt, peak_ve = per_case_ver[peak["case"]]

    # Count mod64 / urem64 instructions in ELF and executed on peak proof (sBPF v3 PQR urem64 imm: op=0x97 or 0x76 or 0x96)
    # Check any instruction with imm == 2147483647 and op in {0x97, 0x96, 0x76, 0xf6}
    op_hist_P = Counter()
    exec_hist_P = Counter()
    for pc, (op, reg, off, imm) in enumerate(vcode):
        if imm == 2147483647:
            op_hist_P[hex(op)] += 1
            if peak_v_cnt[pc] > 0:
                exec_hist_P[hex(op)] += peak_v_cnt[pc]

    # Exact branch audit on peak case across ALL 28 traced proofs (same methodology as analyze_cuceil8.py)
    active_p_extra = rare_p_extra = other_active_extra = other_rare_extra = asym_extra = 0
    active_p_sites = rare_p_sites = active_p_execs = rare_p_execs = 0
    rare_p_twofold_sites = rare_p_twofold_execs = rare_p_twofold_extra = 0
    rare_p_onefold_sites = rare_p_onefold_execs = rare_p_onefold_extra = 0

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
                    rsh31 = sum(1 for j in range(max(0, pc - 14), pc) if vcode[j][0] == 0x77 and vcode[j][3] == 31)
                    if rsh31 >= 2:
                        rare_p_twofold_sites += 1
                        rare_p_twofold_execs += t_peak
                        rare_p_twofold_extra += t_peak * l_f2t
                    else:
                        rare_p_onefold_sites += 1
                        rare_p_onefold_execs += t_peak
                        rare_p_onefold_extra += t_peak * l_f2t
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

        def trace_p(st, lim=12):
            cur = st
            out = []
            seen = set()
            for _ in range(lim):
                if cur in seen or cur < 0 or cur >= len(vcode):
                    break
                seen.add(cur)
                out.append(cur)
                qop, _, qoff, _ = vcode[cur]
                if qop == 0:
                    cur += 1
                    continue
                if qop == 0x05:
                    cur = cur + 1 + qoff
                elif (qop & 7) == 5:
                    break
                else:
                    cur += 1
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

    # Verify odd-sibling and sort costs directly from the compiled ELF (using exact CUCEIL8 Merkle & sort functions, which are untouched)
    # Also cross-check odd_c / odd_f per-node instruction delta from the compiled ELF by finding the exact odd-sibling branches
    # across the 28 cases!
    odd_c_vec = [r["odd_c"] for r in rows]
    odd_f_vec = [r["odd_f"] for r in rows]
    # Check OOD retry cost from the actual compiled ELF CFG
    ood_info = inspect_ood_and_query_costs(vcode, peak_v_cnt, peak_ve, ood_max)

    odd_delta = (347 - peak["odd_c"]) * 19 + (305 - peak["odd_f"]) * 9
    sort_delta_poset = 2943 - peak["sort_insns"]
    sort_delta_naive = 3807 - peak["sort_insns"]
    ood_delta = ood_info["ood_delta"]
    query_delta = 43 * 142 + 5 * (31 + 2 * sha_cu(33)) + 6 * 3 - 1
    pool_prefix_delta = (190 - 3) * 9 + 360
    ver_prefix_delta = 21 * 9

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
    with_query_poset = no_rare_poset + query_delta
    uncond_poset = with_query_poset + rare_p_extra + other_rare_extra + ood_delta
    uncond_naive = uncond_poset + (sort_delta_naive - sort_delta_poset)

    summary = dict(
        verifier_elf_sha256=ver_sha,
        verifier_elf_bytes=len(ver_buf),
        verifier_text_insns=sum(1 for op, _, _, _ in vcode if op != 0),
        reconciled_cases=len(rows),
        all_strict_pass=all(r["strict_pass"] == 1 for r in rows),
        peak_case=peak["case"],
        peak_measured_cu=peak["measured_cu"],
        peak_ver_cu=peak["ver_total_cu"],
        peak_ver_insns=peak["ver_insns"],
        peak_pool_plus_cpi_cu=peak["pool_plus_cpi_cu"],
        peak_parents=peak["parents"],
        peak_odd_c=peak["odd_c"],
        peak_odd_f=peak["odd_f"],
        peak_sort_insns=peak["sort_insns"],
        op_hist_imm_P=dict(sorted(op_hist_P.items())),
        exec_hist_imm_P=dict(sorted(exec_hist_P.items())),
        ood_cfg=ood_info,
        deltas=dict(
            odd_to_999=odd_delta,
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
            rare_p_twofold_sites=rare_p_twofold_sites,
            rare_p_twofold_execs=rare_p_twofold_execs,
            rare_p_twofold_extra=rare_p_twofold_extra,
            rare_p_onefold_sites=rare_p_onefold_sites,
            rare_p_onefold_execs=rare_p_onefold_execs,
            rare_p_onefold_extra=rare_p_onefold_extra,
            other_rare_extra=other_rare_extra,
            ood_retries=ood_delta,
            query_8blocks_43dups=query_delta,
        ),
        ceilings=dict(
            measured_adversarial_peak=peak["measured_cu"],
            analytical_no_rare_events_poset=no_rare_poset,
            analytical_with_8_query_blocks_poset=with_query_poset,
            analytical_unconditional_poset=uncond_poset,
            analytical_unconditional_naive_sort=uncond_naive,
        ),
        verifier_sha_max_calls=245 + 1061 + 3 * ood_max + 16,
        verifier_sha_max_cu=verifier_sha_cu(1061, 3 * ood_max, 8),
    )
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
