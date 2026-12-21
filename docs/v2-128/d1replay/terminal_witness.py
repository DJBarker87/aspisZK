"""Exact F5 witness computation for `TerminalEval.terminalAt_of_witness`.

Mirrors `Terminal.lean` and `TerminalEval.lean` line-for-line in Python over
`F5 = M[X]/(X^5 - X - 6)` and verifies `res == d["sem_steps"][10]` for both
the transfer and withdrawal fixtures.
"""

from __future__ import annotations

import ast
import re
from pathlib import Path

import replay_data as rd

V2_ROOT = Path(__file__).resolve().parents[1]
P = rd.P
F0 = rd.F0
F1 = rd.F1
FROOT = (0, 1, 0, 0, 0)
FROOT2 = (0, 0, 1, 0, 0)
FROOT3 = (0, 0, 0, 1, 0)

# Load pinned constants directly from `lean436/P6/Parameters.lean`
_PARAM_TEXT = (V2_ROOT / "lean436/P6/Parameters.lean").read_text()


def _parse_lean_list(name: str):
    pos = _PARAM_TEXT.index(f"def {name}")
    start = _PARAM_TEXT.index("[", pos)
    depth = 0
    for idx in range(start, len(_PARAM_TEXT)):
        ch = _PARAM_TEXT[idx]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return ast.literal_eval(_PARAM_TEXT[start : idx + 1])
    raise ValueError(f"Unclosed list for {name}")


FULL_CONSTANTS: list[list[int]] = _parse_lean_list("fullConstants")
EMPTY_ROOTS: list[list[int]] = _parse_lean_list("emptyRoots")
PARTIAL_CONSTANTS: list[int] = _parse_lean_list("partialConstants")

assert len(FULL_CONSTANTS) == 8 and all(len(r) == 24 for r in FULL_CONSTANTS)
assert len(EMPTY_ROOTS) == 21 and all(len(r) == 10 for r in EMPTY_ROOTS)
assert len(PARTIAL_CONSTANTS) == 22

_EDGE_RE = re.compile(r"⟨(\d+),(\d+),⟨(\d+),(\d+),(\d+),(\d+)⟩,⟨(\d+),(\d+),(\d+),(\d+)⟩⟩")
_BASE_EDGES = [
    (int(k), int(lvl), (int(r1), int(s1), int(st1), int(w1)), (int(r2), int(s2), int(st2), int(w2)))
    for k, lvl, r1, s1, st1, w1, r2, s2, st2, w2 in _EDGE_RE.findall(_PARAM_TEXT.split("def edges :")[1])
]
_D1_ADDED_EDGES = [
    (0, 0, (427, 0, 0, 24), (464, 0, 0, 24)),
    (1, 0, (427, 1, 0, 24), (512, 0, 0, 24)),
    (0, 0, (475, 0, 10, 4), (492, 0, 10, 4)),
    (0, 0, (475, 1, 0, 6), (508, 0, 0, 6)),
    (1, 0, (523, 0, 10, 4), (444, 0, 10, 4)),
    (1, 0, (523, 1, 0, 6), (460, 0, 0, 6)),
    (0, 0, (43, 1, 9, 1), (1019, 0, 0, 1)),
    (0, 0, (540, 0, 9, 1), (1019, 1, 2, 1)),
]
PIN3_EDGES = _BASE_EDGES + _D1_ADDED_EDGES
assert len(PIN3_EDGES) == 141

# Active row masks from the 141 D1 edges (matches `Pin3.inactive`)
_ACTIVE_MASKS = [0] * 64
for _, _, src, dst in PIN3_EDGES:
    _ACTIVE_MASKS[src[0] // 16] |= 1 << (src[0] % 16)
    _ACTIVE_MASKS[dst[0] // 16] |= 1 << (dst[0] % 16)


def _s2_row(j: int) -> int:
    return (j % 4) * 64 + ((j // 4) % 4) * 256 + ((j // 16) % 4) * 16 + ((j // 64) % 4) + ((j // 256) % 4) * 4


def pin3_inactive(r: int) -> bool:
    """Matches `Pin3.inactive (V2.ZK.Concrete.row r)`? Wait: `activeAtF5` tests `Pin3.inactive (V2.ZK.Concrete.row (16*b+l))`!"""
    # Note: `V2.ZK.Concrete.row` is an involution? Wait: check `Pin3.inactive`!
    # In `d1sound/layout.py` line 61: `inactive[j] = 1 - ((ACTIVE[row(j)//16] >> (row(j)%16)) & 1)`.
    # And `Pin3.inactive (row (16*b+l))`! Wait: `row(row(x))`? Let's check exact definition!
    return ((_ACTIVE_MASKS[r // 16] >> (r % 16)) & 1) == 0


def f_mul_m(c: int, a: tuple[int, ...]) -> tuple[int, ...]:
    c %= P
    return tuple((c * x) % P for x in a)


def f_pow5(a: tuple[int, ...]) -> tuple[int, ...]:
    a2 = rd.f_mul(a, a)
    a4 = rd.f_mul(a2, a2)
    return rd.f_mul(a4, a)


def f_sum(xs: list[tuple[int, ...]]) -> tuple[int, ...]:
    acc = F0
    for x in xs:
        acc = rd.f_add(acc, x)
    return acc


def pack_f5(f, g: int) -> tuple[int, ...]:
    return rd.f_add(
        rd.f_add(f(4 * g), rd.f_mul(FROOT, f(4 * g + 1))),
        rd.f_add(rd.f_mul(FROOT2, f(4 * g + 2)), rd.f_mul(FROOT3, f(4 * g + 3))),
    )


def local_selector_f5(x: list[tuple[int, ...]], r: int) -> tuple[int, ...]:
    fs = [x[6 + i] if ((r >> (3 - i)) & 1) else rd.f_sub(F1, x[6 + i]) for i in range(4)]
    return rd.f_mul(rd.f_mul(rd.f_mul(fs[0], fs[1]), fs[2]), fs[3])


def block_selector_f5(x: list[tuple[int, ...]], r: int) -> tuple[int, ...]:
    fs = [x[i] if ((r >> (5 - i)) & 1) else rd.f_sub(F1, x[i]) for i in range(6)]
    acc = fs[0]
    for v in fs[1:]:
        acc = rd.f_mul(acc, v)
    return acc


def ext_rc_f5(r: int, i: int) -> tuple[int, ...]:
    if r < len(FULL_CONSTANTS) and i < len(FULL_CONSTANTS[r]):
        return rd.f_of_m(FULL_CONSTANTS[r][i])
    return F0


def int_rc_f5(r: int) -> tuple[int, ...]:
    if r < len(PARTIAL_CONSTANTS):
        return rd.f_of_m(PARTIAL_CONSTANTS[r])
    return F0


def external_f5(z: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    def mixed(i: int):
        j = 4 * (i // 4)
        a, b, c, d = z[j], z[j + 1], z[j + 2], z[j + 3]
        m = i % 4
        if m == 0:
            return rd.f_add(rd.f_add(f_mul_m(2, a), f_mul_m(3, b)), rd.f_add(c, d))
        if m == 1:
            return rd.f_add(rd.f_add(a, f_mul_m(2, b)), rd.f_add(f_mul_m(3, c), d))
        if m == 2:
            return rd.f_add(rd.f_add(a, b), rd.f_add(f_mul_m(2, c), f_mul_m(3, d)))
        return rd.f_add(rd.f_add(f_mul_m(3, a), b), rd.f_add(c, f_mul_m(2, d)))

    col_sum = [f_sum([mixed(4 * g + m) for g in range(6)]) for m in range(4)]
    return [rd.f_add(mixed(i), col_sum[i % 4]) for i in range(24)]


def internal_round_witness(c: tuple[int, ...], z: list[tuple[int, ...]], u: tuple[int, ...]):
    y0 = f_pow5(rd.f_add(u, c))
    s = rd.f_add(y0, f_sum([z[j + 1] for j in range(23)]))
    out = [
        rd.f_sub(s, f_mul_m(2, y0)) if i == 0 else rd.f_add(s, f_mul_m(pow(2, i - 1, P), z[i]))
        for i in range(24)
    ]
    return y0, s, out


def _base_col_idx(k: int) -> int:
    # Matches `V2.Sound.Concrete.baseCol`: columns 0..26 map to 0..26? Let's verify!
    return k % 27


def node_b(b: int) -> bool:
    return (4 <= b < 25) or (33 <= b < 57)


def fixed_d1_b(transfer: bool, b: int) -> bool:
    return b == 3 or ((not transfer) and (b in (27, 28, 32)))


def note_b(transfer: bool, b: int) -> bool:
    return b == 1 or b == 30 or (transfer and b == 27)


def chunk_b(transfer: bool, b: int) -> int:
    if b in (3, 29, 32) or ((not transfer) and b in (27, 28)):
        return 0
    if b == 26:
        return 6
    if b in (2, 31, 28):
        return 8
    if b == 0 or node_b(b):
        return 10
    return 14


def domain_word_b(transfer: bool, b: int, i: int) -> int:
    if b == 29:
        return 0x41530007 if i == 0 else 0
    if b == 32 and transfer:
        return 0x41530008 if i == 0 else 0
    return 0


def carry_b(append_index: int) -> int:
    for j in range(20):
        if not ((append_index >> j) & 1):
            return j
    return 20


def payment_pin3_f5(pub: dict, r: int, z, y, x, i: int) -> tuple[int, ...]:
    transfer = bool(pub["transfer"])
    if r == 1019:
        if i == 14:
            return rd.f_sub(rd.f_mul(z[0], z[1]), F1)
        if i == 15:
            return rd.f_sub(rd.f_mul(z[2], z[3]), F1)
        return F0
    if i < 24:
        if r in (1017, 1018):
            bit = z[0]
            if i == 0:
                return rd.f_mul(bit, rd.f_sub(bit, F1))
            if i == 1:
                return rd.f_sub(rd.f_mul(z[11], z[1]), bit)
            if i < 13:
                return rd.f_mul(rd.f_sub(F1, bit), z[i - 1])
            if i == 13:
                if r == 1017:
                    return rd.f_mul(z[12], rd.f_sub(F1, bit))
                return rd.f_sub(bit, F1 if transfer else F0)
            return F0
        if r % 16 == 0:
            b = r // 16
            if node_b(b):
                if 10 <= i < 20:
                    return F0
                return rd.f_sub(z[i], rd.f_of_m(0x41531005) if i == 23 else F0)
            if fixed_d1_b(transfer, b) or note_b(transfer, b) or b == 0 or b == 25:
                dom = (
                    rd.f_of_m(0x41530001) if b == 0
                    else rd.f_of_m(0x41530002) if b == 25
                    else rd.f_of_m(0x41530003) if note_b(transfer, b) else F0
                )
                ln = (
                    rd.f_of_m(10) if b == 0
                    else rd.f_of_m(20) if b == 25
                    else rd.f_of_m(22) if note_b(transfer, b) else F0
                )
                return rd.f_sub(z[i], dom if i == 14 else (ln if i == 15 else F0))
            return F0
        return F0
    if i < 48:
        b, l = r // 16, r % 16
        k = i - 24
        if b < 57 and l == 12 and chunk_b(transfer, b) <= k:
            return rd.f_sub(z[k], rd.f_of_m(domain_word_b(transfer, b, k)))
        if 57 <= b < 63 and r % 4 == 1:
            if k == 0:
                return rd.f_mul(z[0], rd.f_sub(z[0], F1))
            if k <= 10:
                return rd.f_mul(rd.f_sub(F1, z[0]), rd.f_sub(y[k - 1], z[k]))
            if k <= 20:
                return rd.f_mul(z[0], rd.f_sub(y[k - 1], z[k - 10]))
            return F0
        return F0
    if i < 84:
        k = i - 48
        if r in (1008, 1010, 1012):
            v = [z[j] if j < 10 else (y[j - 10] if j < 20 else x[j - 20]) for j in range(30)]
            if k == 30:
                bv = f_sum([f_mul_m(pow(2, j, P), v[j]) for j in range(30)])
                return rd.f_sub(z[10], bv)
            if k == 31:
                return y[10]
            if k == 32:
                return x[10]
            if k < 30:
                return rd.f_sub(rd.f_mul(v[k], v[k]), v[k])
            return F0
        if r == 1014:
            v = [z[3 + j] if j < 16 else y[j - 14] for j in range(30)]
            if k == 30:
                bv = f_sum([f_mul_m(pow(2, j, P), v[j]) for j in range(30)])
                return rd.f_sub(z[2], bv)
            if k == 33:
                return rd.f_sub(rd.f_sub(z[0], z[1]), z[2])
            if k == 34:
                return rd.f_sub(rd.f_sub(y[0], y[1]), rd.f_of_m(pub["fee"]))
            if k < 30:
                return rd.f_sub(rd.f_mul(v[k], v[k]), v[k])
            return F0
        return F0
    if i < 94:
        k = i - 84
        b, l = r // 16, r % 16
        level = b - 34
        c = carry_b(pub["append_idx"])
        if l == 11:
            acc = F0
            if b == 56:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["anchor"][k])))
            if b == 26:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["nullifier"][k])))
            if b == 28 and transfer:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["recipient"][k])))
            if b == 31:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["change"][k])))
            if b == 53:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["next_root"][k])))
            if c < 20 and b == 33 + c:
                acc = rd.f_add(acc, rd.f_sub(z[k], rd.f_of_m(pub["after"][c][k])))
            return acc
        if 34 <= b < 54:
            if (pub["append_idx"] >> level) & 1:
                if l == 12:
                    return rd.f_sub(z[k], rd.f_of_m(pub["frontier"][level][k]))
                return F0
            if l == 0:
                return rd.f_sub(z[10 + k], rd.f_of_m(EMPTY_ROOTS[level][k]))
            return F0
        return F0
    # scalarF5
    if i == 94:
        return rd.f_sub(z[7], rd.f_of_m(pub["asset"])) if r == 44 else F0
    if r == 508 or (transfer and r == 460):
        return rd.f_sub(z[7], rd.f_of_m(pub["asset"]))
    if (not transfer) and r == 1010:
        return rd.f_sub(z[10], rd.f_of_m(pub["amount"]))
    return F0


def payment_active(b: int, l: int, g: int) -> bool:
    if g < 6:
        return l == 0 or (b == 63 and l in (9, 10, 11))
    if g < 12:
        return (b < 57 and l == 12) or (57 <= b < 63 and l % 4 == 1)
    if g < 21:
        return b == 63 and l in (0, 2, 4, 6)
    if g < 23:
        return (l == 11 and b < 57) or (34 <= b < 54 and l in (0, 12))
    return (
        (l == 11 and b < 57)
        or (34 <= b < 54 and l in (0, 12))
        or (b == 2 and l == 12)
        or (b == 31 and l == 12)
        or (b == 28 and l == 12)
        or (b == 63 and l == 2)
    )


def edge_enabled(pub: dict, kind: int, level: int) -> bool:
    if kind == 0:
        return True
    if kind == 1:
        return bool(pub["transfer"])
    if kind == 2:
        return not bool(pub["transfer"])
    if kind == 3:
        return not bool((pub["append_idx"] >> level) & 1)
    return bool((pub["append_idx"] >> level) & 1)


def at_slot_f5(pub: dict, bs, ls, a0, side_idx: int, slot: int, z1, z2):
    den_terms = []
    num_terms = []
    for i, (kind, level, src, dst) in enumerate(PIN3_EDGES):
        e = src if side_idx == 0 else dst
        er, eslot, estart, ewidth = e
        if eslot == slot:
            at_row = rd.f_mul(bs[er // 16], ls[er % 16])
            tag_f = rd.f_of_m(0x44000000 + i)
            tail = rd.f_eval([a0[(estart + k) % 27] for k in range(ewidth)], z1)
            pat = rd.f_add(tag_f, rd.f_mul(z1, tail))
            den_terms.append(rd.f_mul(at_row, pat))
            if edge_enabled(pub, kind, level):
                num_terms.append(at_row)
    return rd.f_sub(z2, f_sum(den_terms)), f_sum(num_terms)


def helper_at_f5(pub: dict, bs, ls, act, a0, z1, z2, h):
    u = at_slot_f5(pub, bs, ls, a0, 0, 0, z1, z2)
    v = at_slot_f5(pub, bs, ls, a0, 0, 1, z1, z2)
    w = at_slot_f5(pub, bs, ls, a0, 1, 0, z1, z2)
    y = at_slot_f5(pub, bs, ls, a0, 1, 1, z1, z2)
    pd = rd.f_mul(u[0], v[0])
    cd = rd.f_mul(w[0], y[0])
    pn = rd.f_add(rd.f_mul(u[1], v[0]), rd.f_mul(v[1], u[0]))
    cn = rd.f_add(rd.f_mul(w[1], y[0]), rd.f_mul(y[1], w[0]))
    return rd.f_mul(act, rd.f_mul(rd.f_mul(pd, cd), rd.f_sub(rd.f_mul(pd, rd.f_add(rd.f_mul(h, cd), cn)), rd.f_mul(cd, pn))))


def compute_terminal_witness(d: dict) -> dict:
    pub = d["pub"]
    coins = d["coins"]
    x = coins["masked"]
    y = coins["equality"]
    z00, z01, z10, z11 = coins["copy"]
    theta = coins["theta"]
    mu = coins["mu"]
    eta = coins["eta"]
    ans = d["answers"]  # 7 x 30 F5

    bs = [block_selector_f5(x, b) for b in range(64)]
    ls = [local_selector_f5(x, l) for l in range(16)]
    act = f_sum([
        rd.f_mul(bs[b], f_sum([F0 if pin3_inactive(16 * b + l) else ls[l] for l in range(16)]))
        for b in range(64)
    ])
    b_sum = f_sum(bs[:57])
    l_fn = ls[:]

    st0 = [ans[0][k % 27] for k in range(27)]
    st1 = [ans[1][k % 27] for k in range(27)]
    st2 = [ans[2][k % 27] for k in range(27)]

    # Poseidon step0: init -> r0 -> r1
    s0_in = [rd.f_add(st0[k], st2[k]) if k < 14 else st0[k] for k in range(24)]
    s0_init = external_f5(s0_in)
    s0_v0 = [f_pow5(rd.f_add(s0_init[i], ext_rc_f5(0, i))) for i in range(24)]
    s0_r0 = external_f5(s0_v0)
    s0_v1 = [f_pow5(rd.f_add(s0_r0[i], ext_rc_f5(1, i))) for i in range(24)]
    s0_r1 = external_f5(s0_v1)

    # Poseidon ext2
    rc_ext0 = [
        rd.f_add(
            rd.f_add(rd.f_mul(l_fn[1], ext_rc_f5(2, i)), rd.f_mul(l_fn[9], ext_rc_f5(4, i))),
            rd.f_mul(l_fn[10], ext_rc_f5(6, i)),
        )
        for i in range(24)
    ]
    rc_ext1 = [
        rd.f_add(
            rd.f_add(rd.f_mul(l_fn[1], ext_rc_f5(3, i)), rd.f_mul(l_fn[9], ext_rc_f5(5, i))),
            rd.f_mul(l_fn[10], ext_rc_f5(7, i)),
        )
        for i in range(24)
    ]
    ext_v0 = [f_pow5(rd.f_add(st0[i], rc_ext0[i])) for i in range(24)]
    ext_r0 = external_f5(ext_v0)
    ext_v1 = [f_pow5(rd.f_add(ext_r0[i], rc_ext1[i])) for i in range(24)]
    ext_r1 = external_f5(ext_v1)

    # Poseidon fourRounds
    rc_quad = [
        rd.f_add(
            rd.f_add(rd.f_mul(l_fn[2], int_rc_f5(dd)), rd.f_mul(l_fn[3], int_rc_f5(4 + dd))),
            rd.f_add(rd.f_mul(l_fn[4], int_rc_f5(8 + dd)), rd.f_mul(l_fn[5], int_rc_f5(12 + dd))),
        )
        for dd in range(4)
    ]
    qu_y0, qu_s, q_u = internal_round_witness(rc_quad[0], st0[:24], st0[0])
    qv_y0, qv_s, q_v = internal_round_witness(rc_quad[1], q_u, st0[24])
    qw_y0, qw_s, q_w = internal_round_witness(rc_quad[2], q_v, st0[25])
    qo_y0, qo_s, q_out = internal_round_witness(rc_quad[3], q_w, st0[26])

    # Poseidon twoRounds
    rc_dbl = [
        rd.f_add(
            rd.f_add(rd.f_mul(l_fn[6], int_rc_f5(16 + dd)), rd.f_mul(l_fn[7], int_rc_f5(18 + dd))),
            rd.f_mul(l_fn[8], int_rc_f5(20 + dd)),
        )
        for dd in range(2)
    ]
    tu_y0, tu_s, two_u = internal_round_witness(rc_dbl[0], st0[:24], st0[0])
    to_y0, to_s, two_out = internal_round_witness(rc_dbl[1], two_u, two_u[0])

    # 24 payment constraints
    pay_vals = []
    for g in range(24):
        tot = f_sum([
            rd.f_mul(
                bs[b],
                f_sum([
                    rd.f_mul(ls[l], pack_f5(lambda k, b=b, l=l: payment_pin3_f5(pub, 16 * b + l, st0, st1, st2, k), g))
                    if payment_active(b, l, g)
                    else F0
                    for l in range(16)
                ]),
            )
            for b in range(64)
        ])
        pay_vals.append(tot)

    # 2 copy helpers (plus their 4 `atSlotF5` pairs each so Lean never re-evaluates `atSlotF5`)
    h31_slots = (
        at_slot_f5(pub, bs, ls, ans[0], 0, 0, z00, z01),
        at_slot_f5(pub, bs, ls, ans[0], 0, 1, z00, z01),
        at_slot_f5(pub, bs, ls, ans[0], 1, 0, z00, z01),
        at_slot_f5(pub, bs, ls, ans[0], 1, 1, z00, z01),
    )
    h32_slots = (
        at_slot_f5(pub, bs, ls, ans[0], 0, 0, z10, z11),
        at_slot_f5(pub, bs, ls, ans[0], 0, 1, z10, z11),
        at_slot_f5(pub, bs, ls, ans[0], 1, 0, z10, z11),
        at_slot_f5(pub, bs, ls, ans[0], 1, 1, z10, z11),
    )
    h31 = helper_at_f5(pub, bs, ls, act, ans[0], z00, z01, ans[0][27])
    h32 = helper_at_f5(pub, bs, ls, act, ans[0], z10, z11, ans[0][28])

    # Final combine matching `terminalAt_of_witness.hres`
    q_err = [rd.f_sub(st0[24], q_u[0]), rd.f_sub(st0[25], q_v[0]), rd.f_sub(st0[26], q_w[0]), F0]
    w_l = rd.f_add(rd.f_add(l_fn[2], l_fn[3]), rd.f_add(l_fn[4], l_fn[5]))
    pts = []
    for j in range(33):
        if j < 7:
            if j < 6:
                def res_fn(arr):
                    return rd.f_sub(pack_f5(lambda k: st1[k], j), pack_f5(lambda k: arr[k], j))
                v = rd.f_mul(
                    b_sum,
                    rd.f_add(
                        rd.f_add(
                            rd.f_mul(l_fn[0], res_fn(s0_r1)),
                            rd.f_mul(rd.f_add(rd.f_add(l_fn[1], l_fn[9]), l_fn[10]), res_fn(ext_r1)),
                        ),
                        rd.f_add(
                            rd.f_mul(w_l, res_fn(q_out)),
                            rd.f_mul(rd.f_add(rd.f_add(l_fn[6], l_fn[7]), l_fn[8]), res_fn(two_out)),
                        ),
                    ),
                )
            else:
                v = rd.f_mul(b_sum, rd.f_mul(w_l, pack_f5(lambda k: q_err[k], 0)))
            pts.append(v)
        elif j < 31:
            pts.append(pay_vals[j - 7])
        elif j == 31:
            pts.append(h31)
        else:
            pts.append(h32)

    comp = rd.f_eval(pts, theta)
    eq_f = F1
    for i in range(10):
        eq_f = rd.f_mul(eq_f, rd.f_add(rd.f_mul(rd.f_sub(F1, y[i]), rd.f_sub(F1, x[i])), rd.f_mul(y[i], x[i])))
    mu2 = rd.f_mul(mu, mu)
    res = rd.f_add(
        ans[3][29],
        rd.f_mul(
            eta,
            rd.f_add(
                rd.f_mul(eq_f, comp),
                rd.f_mul(
                    rd.f_add(mu, rd.f_mul(mu2, rd.f_sub(F1, act))),
                    rd.f_add(ans[0][27], rd.f_mul(mu2, ans[0][28])),
                ),
            ),
        ),
    )

    assert res == d["sem_steps"][10], f"Terminal mismatch: got {res}, expected {d['sem_steps'][10]}"
    return dict(
        bs=bs, ls=ls, act=act, b_sum=b_sum, l_fn=l_fn,
        s0_init=s0_init, s0_v0=s0_v0, s0_r0=s0_r0, s0_v1=s0_v1, s0_r1=s0_r1,
        rc_ext0=rc_ext0, rc_ext1=rc_ext1, ext_v0=ext_v0, ext_r0=ext_r0, ext_v1=ext_v1, ext_r1=ext_r1,
        rc_quad=rc_quad, qu_y0=qu_y0, qu_s=qu_s, q_u=q_u, qv_y0=qv_y0, qv_s=qv_s, q_v=q_v,
        qw_y0=qw_y0, qw_s=qw_s, q_w=q_w, qo_y0=qo_y0, qo_s=qo_s, q_out=q_out,
        rc_dbl=rc_dbl, tu_y0=tu_y0, tu_s=tu_s, two_u=two_u, to_y0=to_y0, to_s=to_s, two_out=two_out,
        pay_vals=pay_vals, h31=h31, h32=h32, h31_slots=h31_slots, h32_slots=h32_slots, res=res,
    )


if __name__ == "__main__":
    t, w = rd.load_both()
    for name, d in [("Transfer", t), ("Withdrawal", w)]:
        wt = compute_terminal_witness(d)
        print(f"OK {name}: res == sem_steps[10] == {wt['res']}")
