#!/usr/bin/env python3
"""Generate docs/v2-128/refine/iff/Pin3AlgebraData.lean with computable FNat/GNat
arithmetic, precomputed literal coins (verified against bit-packed frozen digests),
pointwise row-weight/dual formulas, explicit OOD inverses, z-nodes, degree-62
Bézout (U, V) polynomials in M[X], and fast chunked `decide` certificates (<1s each)
covering every algebraic check in `AcceptOrd` and `readG claims 0/1` on the frozen
V2-PIN-3 withdrawal (`5406a314`).
"""
import re
import struct
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parents[1]

P = (1 << 31) - 1
INV2 = (P + 1) // 2
INV4 = (INV2 * INV2) % P

F0 = (0, 0, 0, 0, 0)
F1 = (1, 0, 0, 0, 0)
F_ROOT = (0, 1, 0, 0, 0)
G0 = (F0, F0)
G1 = (F1, F0)

def f_add(a, b): return tuple((x + y) % P for x, y in zip(a, b))
def f_sub(a, b): return tuple((x - y) % P for x, y in zip(a, b))
def f_smul(s, a): s %= P; return tuple((s * x) % P for x in a)
def f_of_m(x): return (x % P, 0, 0, 0, 0)

def f_mul(a, b):
    c = [0] * 9
    for i in range(5):
        for j in range(5):
            c[i + j] = (c[i + j] + a[i] * b[j]) % P
    for k in range(8, 4, -1):
        v = c[k]
        c[k - 4] = (c[k - 4] + v) % P
        c[k - 5] = (c[k - 5] + 6 * v) % P
    return tuple(c[:5])

def f_pow(a, e):
    r = F1
    while e:
        if e & 1:
            r = f_mul(r, a)
        a = f_mul(a, a)
        e >>= 1
    return r

def f_inv(a):
    return f_pow(a, P**5 - 2)

def g_of_f(a): return (a, F0)
def g_add(a, b): return (f_add(a[0], b[0]), f_add(a[1], b[1]))
def g_sub(a, b): return (f_sub(a[0], b[0]), f_sub(a[1], b[1]))
def g_smul(s, a): return (f_smul(s, a[0]), f_smul(s, a[1]))
def g_mul(a, b): return (f_sub(f_mul(a[0], b[0]), f_mul(a[1], b[1])),
                         f_add(f_mul(a[0], b[1]), f_mul(a[1], b[0])))

def eval_poly_f(cs, x):
    acc = F0
    for c in reversed(cs):
        acc = f_add(f_mul(acc, x), c)
    return acc

def eval_poly_g(cs, x):
    acc = G0
    for c in reversed(cs):
        acc = g_add(g_mul(acc, x), c)
    return acc

def reduce_f(d):
    res = []
    for _ in range(5):
        res.append(d % P)
        d //= P
    return tuple(res)

def fmt_f(t):
    return f'({t[0]}, {t[1]}, {t[2]}, {t[3]}, {t[4]})'

def fmt_g(t):
    return f'({fmt_f(t[0])}, {fmt_f(t[1])})'

bundle = (V2 / 'refine/rev/withdrawal.bin').read_bytes()
pub, claims, proof = bundle[:2037], bundle[2037:2117], bundle[2117:]
assert sha256(proof).hexdigest() == '5406a31451950239062bfde2be949c4356628421c6dbb541b08e20f745a5d628'

raw_q = (V2 / 'model4/queries.bin').read_bytes()
ks, pos = [], 0
while pos < len(raw_q):
    n = int.from_bytes(raw_q[pos:pos+2], 'little')
    ks.append(raw_q[pos+2:pos+2+n])
    pos += 2 + n
assert len(ks) == 1287
ds = [int.from_bytes(sha256(k).digest(), 'little') for k in ks]

rp = {}
for i in range(190):
    k = ks[i]
    if len(k) >= 34 and k[32] == 0 and 160 <= k[33] < 216:
        rp[k[33] - 160] = i

def sq1(r): return reduce_f(ds[rp[r] + 1])

w_copy = [sq1(0), sq1(1), sq1(2), sq1(3)]
w_theta = sq1(4)
w_eq = [sq1(5 + i) for i in range(10)]
w_mu = sq1(15)
w_eta = sq1(16)
w_masked = [sq1(17 + i) for i in range(10)]
w_ood = [reduce_f(ds[rp[27] + 1 + k]) for k in range(3)]
w_affine = [(reduce_f(ds[rp[30] + 1 + 2 * j]), reduce_f(ds[rp[30] + 2 + 2 * j])) for j in range(29)]
w_kappa = sq1(31)
w_fold0 = (reduce_f(ds[rp[32] + 1]), reduce_f(ds[rp[32] + 2]))
w_fold1 = (reduce_f(ds[rp[33] + 1]), reduce_f(ds[rp[33] + 2]))
w_residual = sq1(35)
w_final_batch = sq1(49)
w_final_rounds = [sq1(50 + j) for j in range(6)]

# OOD inverses (1 + t^2)^(-1)
ood_inv = [f_inv(f_add(F1, f_mul(t, t))) for t in w_ood]
for t, inv in zip(w_ood, ood_inv):
    assert f_mul(f_add(F1, f_mul(t, t)), inv) == F1

# Sem answers s0, s1, s2 (each 27 FNat) and full 4x30 + 3x30 answers
sem_ans_words = list(struct.unpack_from('<600I', proof, 5640))
s_lists = [[tuple(sem_ans_words[5 * (30 * b + k) + l] % P for l in range(5)) for k in range(27)] for b in range(3)]

# 21 query z-nodes and 105 hints
hints = [[struct.unpack_from('<I', proof, 64952 + 20 * j + 4 * k)[0] for k in range(5)] for j in range(21)]
z_nodes = [(2 * pow(hints[k][4], P - 2, P) ** 2 - 1) % P for k in range(21)]

# Compute pay24Val in Python to verify and precompute
def sel_at(xs, r):
    acc = F1
    for i in range(10):
        xi = xs[i]
        acc = f_mul(acc, xi if (r >> (9 - i)) & 1 else f_sub(F1, xi))
    return acc

# Parse Payment.emptyRoots from lean436/P6/Parameters.lean
const_txt = (V2 / 'lean436/P6/Parameters.lean').read_text()
m_er = re.search(r'def emptyRoots\b[^[]*(\[\[.*?\]\])', const_txt, re.S)
empty_roots = eval(m_er.group(1))
assert len(empty_roots) == 21 and all(len(r) == 10 for r in empty_roots)

st_anchor = [1188737977, 640975658, 590911107, 1729738859, 2010054925, 769252732, 1403231030, 293573392, 1586397670, 938817671]
st_nullifier = [2068612944, 505673134, 1442374026, 2010532533, 693608785, 475082671, 69322343, 2016404648, 1605029935, 1363652594]
st_change = [1636582291, 2029407534, 665401711, 982884652, 1280348569, 1306207552, 167688182, 189020189, 533783403, 1769567162]
st_next_root = [1860012783, 717808831, 1661513428, 1611068054, 237581337, 1678462973, 1635598500, 1386437783, 789347419, 1614756681]
st_front0 = [872537860, 393824850, 1851263627, 1184476242, 50649320, 1155887480, 1824773148, 102693941, 689530214, 1867819406]
st_front2 = [154851181, 243945977, 2029773705, 1243645020, 766505728, 915297840, 1030131388, 542576955, 551972422, 416997391]
st_after1 = [1222258324, 71282257, 900081419, 610551689, 1747175124, 397885312, 653585951, 85697806, 2141211200, 428540218]

def st_frontier(j, k):
    if j == 0: return st_front0[k]
    if j == 2: return st_front2[k]
    return empty_roots[j][k]

def st_after(j, k):
    if j == 1: return st_after1[k]
    if j == 2: return st_front2[k]
    return empty_roots[j][k]

def pay_node(b): return (4 <= b < 25) or (33 <= b < 57)
def pay_fixed(b): return b in (3, 29, 32, 27, 28)
def pay_note(b): return b in (1, 30)
def pay_chunk(b):
    if pay_fixed(b): return 0
    if b == 26: return 6
    if b in (2, 31, 28): return 8
    if b == 0 or pay_node(b): return 10
    return 14

def pay_row_active(r):
    return (r in (1019, 1017, 1018, 1008, 1010, 1012, 1014, 44, 508)
            or (r % 16 == 0 and r // 16 < 57)
            or (r // 16 < 57 and r % 16 == 12)
            or (57 <= r // 16 < 63 and r % 4 == 1)
            or (r % 16 == 11 and r // 16 in (56, 26, 31, 53, 34)))

def pay_val(r, i):
    z = lambda k: s_lists[0][k % 27]
    y = lambda k: s_lists[1][k % 27]
    x = lambda k: s_lists[2][k % 27]
    if r == 1019:
        if i == 14: return f_sub(f_mul(z(0), z(1)), F1)
        if i == 15: return f_sub(f_mul(z(2), z(3)), F1)
        return F0
    if i < 24:
        if r in (1017, 1018):
            bit = z(0)
            if i == 0: return f_mul(bit, f_sub(bit, F1))
            if i == 1: return f_sub(f_mul(z(11), z(1)), bit)
            if i < 13: return f_mul(f_sub(F1, bit), z(i - 1))
            if i == 13: return f_mul(z(12), f_sub(F1, bit)) if r == 1017 else bit
            return F0
        if r % 16 == 0:
            b = r // 16
            if pay_node(b):
                return F0 if 10 <= i < 20 else f_sub(z(i), f_of_m(0x41531005) if i == 23 else F0)
            if pay_fixed(b) or pay_note(b) or b in (0, 25):
                dom = f_of_m(0x41530001) if b == 0 else f_of_m(0x41530002) if b == 25 else f_of_m(0x41530003) if pay_note(b) else F0
                ln = f_of_m(10) if b == 0 else f_of_m(20) if b == 25 else f_of_m(22) if pay_note(b) else F0
                return f_sub(z(i), dom if i == 14 else ln if i == 15 else F0)
        return F0
    if i < 48:
        k = i - 24
        if r // 16 < 57 and r % 16 == 12 and pay_chunk(r // 16) <= k:
            return z(k)
        if 57 <= r // 16 < 63 and r % 4 == 1:
            if k == 0: return f_mul(z(0), f_sub(z(0), F1))
            if k <= 10: return f_mul(f_sub(F1, z(0)), f_sub(y(k - 1), z(k)))
            if k <= 20: return f_mul(z(0), f_sub(y(k - 1), z(k - 10)))
        return F0
    if i < 84:
        k = i - 48
        if r in (1008, 1010, 1012):
            v = lambda j: z(j) if j < 10 else y(j - 10) if j < 20 else x(j - 20)
            if k == 30:
                acc = F0
                for j in range(30):
                    acc = f_add(acc, f_smul((1 << j) % P, v(j)))
                return f_sub(z(10), acc)
            if k == 31: return y(10)
            if k == 32: return x(10)
            if k < 30: return f_sub(f_mul(v(k), v(k)), v(k))
            return F0
        if r == 1014:
            v = lambda j: z(3 + j) if j < 16 else y(j - 14)
            if k == 30:
                acc = F0
                for j in range(30):
                    acc = f_add(acc, f_smul((1 << j) % P, v(j)))
                return f_sub(z(2), acc)
            if k == 33: return f_sub(f_sub(z(0), z(1)), z(2))
            if k == 34: return f_sub(f_sub(y(0), y(1)), f_of_m(37))
            if k < 30: return f_sub(f_mul(v(k), v(k)), v(k))
            return F0
        return F0
    if i < 94:
        k, b, l = i - 84, r // 16, r % 16
        lvl = b - 34
        if l == 11:
            acc = F0
            if b == 56: acc = f_add(acc, f_sub(z(k), f_of_m(st_anchor[k])))
            if b == 26: acc = f_add(acc, f_sub(z(k), f_of_m(st_nullifier[k])))
            if b == 31: acc = f_add(acc, f_sub(z(k), f_of_m(st_change[k])))
            if b == 53: acc = f_add(acc, f_sub(z(k), f_of_m(st_next_root[k])))
            if b == 34: acc = f_add(acc, f_sub(z(k), f_of_m(st_after(1, k))))
            return acc
        if 34 <= b < 54:
            if (5 >> lvl) & 1:
                if l == 12: return f_sub(z(k), f_of_m(st_frontier(lvl, k)))
            else:
                if l == 0: return f_sub(z(10 + k), f_of_m(empty_roots[lvl][k]))
        return F0
    if i == 94:
        return f_sub(z(7), f_of_m(77)) if r == 44 else F0
    if r == 508: return f_sub(z(7), f_of_m(77))
    if r == 1010: return f_sub(z(10), f_of_m(700))
    return F0

def pack_f(fn, g):
    return eval_poly_f([fn(4 * g), fn(4 * g + 1), fn(4 * g + 2), fn(4 * g + 3)], F_ROOT)

active_rows = [r for r in range(1024) if pay_row_active(r)]
sel_masked = [sel_at(w_masked, r) for r in range(1024)]
pay24_val = []
for g in range(24):
    acc = F0
    for r in active_rows:
        acc = f_add(acc, f_mul(sel_masked[r], pack_f(lambda i: pay_val(r, i), g)))
    pay24_val.append(acc)

# Exact V2.ZK.Concrete.row and V2.ZK.Concrete.active from lean436/P5/Matrices.lean:20-29
active_masks = (
    [6144, 6144, 6145, 0] + [6145] * 21 +
    [6144, 4097, 2048, 6145, 0, 2048, 6145, 0] + [6145] * 20 +
    [4097, 6145, 6145, 4097] + [26214] * 6 + [1749]
)
assert len(active_masks) == 64

def row_perm(j):
    return (j % 4) * 64 + ((j // 4) % 4) * 256 + ((j // 16) % 4) * 16 + ((j // 64) % 4) + ((j // 256) % 4) * 4

def pin3_inactive(j):
    r = row_perm(j)
    inact_v2 = not bool((active_masks[r // 16] >> (r % 16)) & 1)
    return inact_v2 and (r not in (427, 444, 492, 1019))

def shifted_py(r):
    res = []
    for i in range(10):
        xi = w_masked[i]
        if r == 0:
            res.append(xi)
        elif r == 1:
            carry = F1
            for xk in w_masked[i + 1:]:
                carry = f_mul(carry, xk)
            res.append(f_sub(f_add(xi, carry), f_smul(2, f_mul(xi, carry))))
        else:
            res.append(f_sub(F1, xi) if i in (6, 7) else xi)
    return res

sh0, sh1, sh2 = shifted_py(0), shifted_py(1), shifted_py(2)

def line_at(a, k, bits):
    cur = a
    acc = F1
    for b in range(bits):
        if (k >> b) & 1:
            acc = f_mul(acc, cur)
        cur = f_sub(f_smul(2, f_mul(cur, cur)), F1)
    return acc

ood_a = [f_mul(f_sub(F1, f_mul(w_ood[k], w_ood[k])), ood_inv[k]) for k in range(3)]
ood_b = [f_mul(f_smul(2, w_ood[k]), ood_inv[k]) for k in range(3)]

def mask_weight_at(j):
    if 64 <= j < 320:
        off = j - 64
        i, rem = off // 32, off % 32
    elif 960 <= j < 1024:
        off = j - 960
        i, rem = 8 + off // 32, off % 32
    else:
        return F0
    if rem < 14:
        h = rem
    elif 16 <= rem < 30:
        h = rem - 2
    else:
        return F0
    return f_pow(w_masked[i], h)

# Sanity check mask_weight_at against maskIndex
mask_tbl = {}
for i in range(10):
    for h in range(28):
        idx = (64 if i < 8 else 704) + 32 * i + h + 2 * (h // 14)
        assert idx not in mask_tbl
        mask_tbl[idx] = f_pow(w_masked[i], h)
for j in range(1024):
    assert mask_weight_at(j) == mask_tbl.get(j, F0)

def row_weight_at(j):
    r = row_perm(j)
    w0 = F1 if pin3_inactive(j) else F0
    w1 = sel_at(sh0, r)
    w2 = sel_at(sh1, r)
    w3 = sel_at(sh2, r)
    w4 = mask_weight_at(j)
    l0 = line_at(ood_a[0], j // 2, 9); w5 = l0 if j % 2 == 0 else f_mul(l0, ood_b[0])
    l1 = line_at(ood_a[1], j // 2, 9); w6 = l1 if j % 2 == 0 else f_mul(l1, ood_b[1])
    l2 = line_at(ood_a[2], j // 2, 9); w7 = l2 if j % 2 == 0 else f_mul(l2, ood_b[2])
    return g_of_f(eval_poly_f([w0, w1, w2, w3, w4, w5, w6, w7], w_kappa))

def dual4(a, xs):
    a2 = g_mul(a, a); a3 = g_mul(a2, a)
    s = g_add(g_add(xs[0], g_mul(a, xs[3])), g_add(g_mul(a2, xs[2]), g_mul(a3, xs[1])))
    return g_smul(INV4, s)

def dual2_at(t):
    mid = [dual4(w_fold0, [row_weight_at(16 * t + 4 * u + v) for v in range(4)]) for u in range(4)]
    return dual4(w_fold1, mid)

folded_weights_64 = [dual2_at(t) for t in range(64)]

# Cross-check final sumcheck in Python!
final_tab = [(tuple(struct.unpack_from('<5I', proof, 10392 + 40 * i)),
              tuple(struct.unpack_from('<5I', proof, 10392 + 40 * i + 20))) for i in range(64)]

def cube_eval6(vec, rs):
    v = list(vec)
    for r in rs:
        v = [g_add(v[2 * i], g_mul(g_sub(v[2 * i + 1], v[2 * i]), r)) for i in range(len(v) // 2)]
    return v[0]

def query_factor(z, rs):
    cur = z
    acc = G1
    for r in rs:
        fac = g_add(g_sub(G1, r), g_smul(cur, r))
        acc = g_mul(acc, fac)
        cur = (2 * cur * cur - 1) % P
    return acc

rs_g = [g_of_f(x) for x in w_final_rounds]
fe_t = cube_eval6(final_tab, rs_g)
fe_q = eval_poly_g([query_factor(z_nodes[k], rs_g) for k in range(21)], g_of_f(w_residual))
fe_w = g_add(cube_eval6(folded_weights_64, rs_g), g_mul(g_of_f(w_final_batch), fe_q))
cl0 = (tuple(struct.unpack_from('<5I', claims, 0)), tuple(struct.unpack_from('<5I', claims, 20)))
cl1 = (tuple(struct.unpack_from('<5I', claims, 40)), tuple(struct.unpack_from('<5I', claims, 60)))
frun = g_add(cl0, g_mul(g_of_f(w_final_batch), cl1))
for j in range(6):
    r0 = (tuple(struct.unpack_from('<5I', proof, 64472 + 80 * j)), tuple(struct.unpack_from('<5I', proof, 64472 + 80 * j + 20)))
    r1 = (tuple(struct.unpack_from('<5I', proof, 64472 + 80 * j + 40)), tuple(struct.unpack_from('<5I', proof, 64472 + 80 * j + 60)))
    c1 = g_sub(frun, g_add(g_add(r0, r0), r1))
    frun = eval_poly_g([r0, c1, r1], rs_g[j])
assert frun == g_mul(fe_t, fe_w), 'Final sumcheck mismatch in Python!'

# Bézout (U, V) for P0, P1 of final poly in M[X]
def p_trim(a):
    while len(a) > 0 and a[-1] == 0:
        a.pop()
    return a

def p_add(a, b):
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % P for i in range(n)])

def p_sub(a, b):
    n = max(len(a), len(b))
    return p_trim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % P for i in range(n)])

def p_mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % P
    return p_trim(c)

def p_divmod(a, b):
    a = list(a)
    db = len(b) - 1
    inv_lb = pow(b[-1], P - 2, P)
    q = [0] * max(0, len(a) - db)
    while len(a) >= len(b):
        k = len(a) - len(b)
        coef = (a[-1] * inv_lb) % P
        q[k] = coef
        for i in range(len(b)):
            a[k + i] = (a[k + i] - coef * b[i]) % P
        p_trim(a)
    return p_trim(q), a

def p_xgcd(a, b):
    u0, u1 = [1], []
    v0, v1 = [], [1]
    while b:
        q, r = p_divmod(a, b)
        a, b = b, r
        u0, u1 = u1, p_sub(u0, p_mul(q, u1))
        v0, v1 = v1, p_sub(v0, p_mul(q, v1))
    inv = pow(a[-1], P - 2, P)
    return p_mul(a, [inv]), p_mul(u0, [inv]), p_mul(v0, [inv])

Dpoly = [[0, 1]]
for _ in range(5):
    prev = Dpoly[-1]
    Dpoly.append(p_sub(p_mul([2], p_mul(prev, prev)), [1]))

Npoly = []
for t in range(64):
    poly = [1]
    for b in range(6):
        if (t >> b) & 1:
            poly = p_mul(poly, Dpoly[b])
    Npoly.append(poly)

P0, P1 = [], []
for t in range(64):
    P0 = p_add(P0, p_mul([final_tab[t][0][0]], Npoly[t]))
    P1 = p_add(P1, p_mul([final_tab[t][0][1]], Npoly[t]))
g, U, V = p_xgcd(P0, P1)
assert g == [1] and p_add(p_mul(U, P0), p_mul(V, P1)) == [1]

def pad64(poly):
    return [poly[i] if i < len(poly) else 0 for i in range(64)]

P0_64 = pad64(P0)
P1_64 = pad64(P1)

# Partial sums of P0, P1 in 4 chunks of 16 terms
def poly_chunk(limb, lo, hi):
    acc = [0] * 64
    for t in range(lo, hi):
        c = final_tab[t][0][limb] % P
        nt = Npoly[t]
        for k in range(len(nt)):
            acc[k] = (acc[k] + c * nt[k]) % P
    return acc

P0_chunks = [poly_chunk(0, 16 * c, 16 * (c + 1)) for c in range(4)]
P1_chunks = [poly_chunk(1, 16 * c, 16 * (c + 1)) for c in range(4)]
assert [sum(P0_chunks[c][k] for c in range(4)) % P for k in range(64)] == P0_64
assert [sum(P1_chunks[c][k] for c in range(4)) % P for k in range(64)] == P1_64

out_lines = []
w = out_lines.append

w('import iff.Pin3MerkleData')
w('')
w('/-!')
w('# Computable FNat/GNat Arithmetic and Algebraic Certificates for `5406a314` (`iff.Pin3AlgebraData`)')
w('')
w('Auto-generated by `docs/v2-128/refine/iff/gen_pin3_algebra.py`.')
w('Provides pure `ℕ`-tuple arithmetic (`FNat`, `GNat`), precomputed literal coins')
w('(verified against `frozenDigestNat`), pointwise row weights & duals, OOD inverses,')
w('query `z`-nodes, degree-62 `M[X]` Bézout polynomials `(U, V)`, and fast chunked')
w('`decide` certificates covering every algebraic check in `AcceptOrd` and `readG claims 0/1`.')
w('-/')
w('')
w('namespace V2.Refine.Iff.Accepting')
w('open V2.Sound V2.Sound.IOP V2.Refine.OnlineProof V2.Refine.Fwd8 V2.Refine.Iff.Fixture')
w('noncomputable section')
w('set_option autoImplicit false')
w('set_option maxRecDepth 8192')
w('set_option maxHeartbeats 1600000')
w('')
w('/-! ### 1. Computable `FNat` (`𝔽_{p^5}`) and `GNat` (`𝔽_{p^{10}}`) arithmetic -/')
w('')
w('abbrev FNat := ℕ × ℕ × ℕ × ℕ × ℕ')
w('abbrev GNat := FNat × FNat')
w('')
w('def inv2Nat : ℕ := 1073741824')
w('def inv4Nat : ℕ := 536870912')
w('def fZero : FNat := (0, 0, 0, 0, 0)')
w('def fOne : FNat := (1, 0, 0, 0, 0)')
w('def fRoot : FNat := (0, 1, 0, 0, 0)')
w('def gZero : GNat := (fZero, fZero)')
w('def gOne : GNat := (fOne, fZero)')
w('')
w('def fOfM (x : ℕ) : FNat := (x % pNat, 0, 0, 0, 0)')
w('def gOfF (a : FNat) : GNat := (a, fZero)')
w('def gOfM (x : ℕ) : GNat := (fOfM x, fZero)')
w('')
w('def fAdd (a b : FNat) : FNat :=')
w('  ((a.1 + b.1) % pNat, (a.2.1 + b.2.1) % pNat, (a.2.2.1 + b.2.2.1) % pNat,')
w('   (a.2.2.2.1 + b.2.2.2.1) % pNat, (a.2.2.2.2 + b.2.2.2.2) % pNat)')
w('')
w('def fSub (a b : FNat) : FNat :=')
w('  ((a.1 + pNat - b.1 % pNat) % pNat, (a.2.1 + pNat - b.2.1 % pNat) % pNat,')
w('   (a.2.2.1 + pNat - b.2.2.1 % pNat) % pNat, (a.2.2.2.1 + pNat - b.2.2.2.1 % pNat) % pNat,')
w('   (a.2.2.2.2 + pNat - b.2.2.2.2 % pNat) % pNat)')
w('')
w('def fSmulM (s : ℕ) (a : FNat) : FNat :=')
w('  ((s * a.1) % pNat, (s * a.2.1) % pNat, (s * a.2.2.1) % pNat,')
w('   (s * a.2.2.2.1) % pNat, (s * a.2.2.2.2) % pNat)')
w('')
w('/-- Multiplication in `M[X] / (X^5 - X - 6)`. -/')
w('def fMul (a b : FNat) : FNat :=')
w('  let (a0, a1, a2, a3, a4) := a')
w('  let (b0, b1, b2, b3, b4) := b')
w('  let c0 := a0 * b0')
w('  let c1 := a0 * b1 + a1 * b0')
w('  let c2 := a0 * b2 + a1 * b1 + a2 * b0')
w('  let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0')
w('  let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0')
w('  let c5 := (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) % pNat')
w('  let c6 := (a2 * b4 + a3 * b3 + a4 * b2) % pNat')
w('  let c7 := (a3 * b4 + a4 * b3) % pNat')
w('  let c8 := (a4 * b4) % pNat')
w('  ((c0 + 6 * c5) % pNat,')
w('   (c1 + c5 + 6 * c6) % pNat,')
w('   (c2 + c6 + 6 * c7) % pNat,')
w('   (c3 + c7 + 6 * c8) % pNat,')
w('   (c4 + c8) % pNat)')
w('')
w('def fPow5 (a : FNat) : FNat :=')
w('  let a2 := fMul a a')
w('  let a4 := fMul a2 a2')
w('  fMul a4 a')
w('')
w('def fPow (a : FNat) : ℕ → FNat')
w('  | 0 => fOne')
w('  | n + 1 => fMul (fPow a n) a')
w('')
w('def gAdd (a b : GNat) : GNat := (fAdd a.1 b.1, fAdd a.2 b.2)')
w('def gSub (a b : GNat) : GNat := (fSub a.1 b.1, fSub a.2 b.2)')
w('def gSmulM (s : ℕ) (a : GNat) : GNat := (fSmulM s a.1, fSmulM s a.2)')
w('')
w('/-- Multiplication in `F[Y] / (Y^2 + 1)`. -/')
w('def gMul (a b : GNat) : GNat :=')
w('  (fSub (fMul a.1 b.1) (fMul a.2 b.2), fAdd (fMul a.1 b.2) (fMul a.2 b.1))')
w('')
w('def gMulF (s : FNat) (a : GNat) : GNat := (fMul s a.1, fMul s a.2)')
w('')
w('def reduceFNat (d : ℕ) : FNat :=')
w('  let r0 := d % pNat; let q0 := d / pNat')
w('  let r1 := q0 % pNat; let q1 := q0 / pNat')
w('  let r2 := q1 % pNat; let q2 := q1 / pNat')
w('  let r3 := q2 % pNat; let q3 := q2 / pNat')
w('  (r0, r1, r2, r3, q3 % pNat)')
w('')
w('def readFNat (w : ℕ → ℕ) (i : ℕ) : FNat :=')
w('  (w (5 * i) % pNat, w (5 * i + 1) % pNat, w (5 * i + 2) % pNat,')
w('   w (5 * i + 3) % pNat, w (5 * i + 4) % pNat)')
w('')
w('def readGNat (w : ℕ → ℕ) (i : ℕ) : GNat :=')
w('  (readFNat w (2 * i), readFNat w (2 * i + 1))')
w('')
w('def evalPolyFNat (coeffs : List FNat) (x : FNat) : FNat :=')
w('  coeffs.foldr (fun c acc => fAdd (fMul acc x) c) fZero')
w('')
w('def evalPolyGNat (coeffs : List GNat) (x : GNat) : GNat :=')
w('  coeffs.foldr (fun c acc => gAdd (gMul acc x) c) gZero')
w('')
w('def batchGNat (aff : List GNat) (vals : List GNat) : GNat :=')
w('  match vals with')
w('  | [] => gZero')
w('  | v0 :: vs => (aff.zip vs).foldl (fun acc p => gAdd acc (gMul p.1 p.2)) v0')
w('')
w('/-! ### 2. Precomputed literal frozen coins & trace-matching certificates -/')
w('')
w('def sq1Nat (r : ℕ) : FNat := reduceFNat (frozenDigestNat (rowPosNat r + 1))')
w(f'def wCopy00 : FNat := {fmt_f(w_copy[0])}')
w(f'def wCopy01 : FNat := {fmt_f(w_copy[1])}')
w(f'def wCopy10 : FNat := {fmt_f(w_copy[2])}')
w(f'def wCopy11 : FNat := {fmt_f(w_copy[3])}')
w(f'def wThetaNat : FNat := {fmt_f(w_theta)}')
w('def wEqList : List FNat := [' + ', '.join(fmt_f(x) for x in w_eq) + ']')
w('def wEqNat (i : ℕ) : FNat := wEqList.getD i fZero')
w(f'def wMuNat : FNat := {fmt_f(w_mu)}')
w(f'def wEtaNat : FNat := {fmt_f(w_eta)}')
w('def wMaskedList : List FNat := [' + ', '.join(fmt_f(x) for x in w_masked) + ']')
w('def wMaskedNat (i : ℕ) : FNat := wMaskedList.getD i fZero')
w('def wOodList : List FNat := [' + ', '.join(fmt_f(x) for x in w_ood) + ']')
w('def wOodNat (k : ℕ) : FNat := wOodList.getD k fZero')
w('def wAffineList : List GNat := [' + ', '.join(fmt_g(x) for x in w_affine) + ']')
w('def wAffineNat (j : ℕ) : GNat := wAffineList.getD j gZero')
w(f'def wKappaNat : FNat := {fmt_f(w_kappa)}')
w(f'def wFold0Nat : GNat := {fmt_g(w_fold0)}')
w(f'def wFold1Nat : GNat := {fmt_g(w_fold1)}')
w(f'def wResidualNat : FNat := {fmt_f(w_residual)}')
w(f'def wFinalBatchNat : FNat := {fmt_f(w_final_batch)}')
w('def wFinalRoundList : List FNat := [' + ', '.join(fmt_f(x) for x in w_final_rounds) + ']')
w('def wFinalRoundNat (j : ℕ) : FNat := wFinalRoundList.getD j fZero')
w('')
w('theorem wCoins_scalar_match_trace :')
w('    wCopy00 = sq1Nat 0 ∧ wCopy01 = sq1Nat 1 ∧ wCopy10 = sq1Nat 2 ∧ wCopy11 = sq1Nat 3 ∧')
w('    wThetaNat = sq1Nat 4 ∧')
w('    (List.range 10).all (fun i => decide (wEqNat i = sq1Nat (5 + i))) = true ∧')
w('    wMuNat = sq1Nat 15 ∧ wEtaNat = sq1Nat 16 ∧')
w('    (List.range 10).all (fun i => decide (wMaskedNat i = sq1Nat (17 + i))) = true ∧')
w('    (List.range 3).all (fun k => decide (wOodNat k = reduceFNat (frozenDigestNat (rowPosNat 27 + 1 + k)))) = true ∧')
w('    wKappaNat = sq1Nat 31 ∧')
w('    wFold0Nat = (reduceFNat (frozenDigestNat (rowPosNat 32 + 1)), reduceFNat (frozenDigestNat (rowPosNat 32 + 2))) ∧')
w('    wFold1Nat = (reduceFNat (frozenDigestNat (rowPosNat 33 + 1)), reduceFNat (frozenDigestNat (rowPosNat 33 + 2))) ∧')
w('    wResidualNat = sq1Nat 35 ∧ wFinalBatchNat = sq1Nat 49 ∧')
w('    (List.range 6).all (fun j => decide (wFinalRoundNat j = sq1Nat (50 + j))) = true :=')
w('  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,')
w('   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩')
w('')
w('theorem wCoins_affine_match_trace :')
w('    (List.range 29).all (fun j => decide (wAffineNat j =')
w('      (reduceFNat (frozenDigestNat (rowPosNat 30 + 1 + 2 * j)),')
w('       reduceFNat (frozenDigestNat (rowPosNat 30 + 2 + 2 * j))))) = true := by decide')
w('')
w('def claimsWordAt (i : ℕ) : ℕ := (frozenClaimsNat >>> (32 * i)) % 4294967296')
w(f'def claim0Nat : GNat := {fmt_g(cl0)}')
w(f'def claim1Nat : GNat := {fmt_g(cl1)}')
w('theorem claims_match_bytes : claim0Nat = readGNat claimsWordAt 0 ∧ claim1Nat = readGNat claimsWordAt 1 := ⟨by decide, by decide⟩')
w('')
w('def answerNat (i c : ℕ) : FNat :=')
w('  if i < 4 then readFNat (wordAt withdrawalSemAnswersNat) (30 * i + c)')
w('  else readFNat (wordAt withdrawalOodAnswersNat) (30 * (i - 4) + c)')
w('')
w('def s0List : List FNat := [' + ', '.join(fmt_f(x) for x in s_lists[0]) + ']')
w('def s1List : List FNat := [' + ', '.join(fmt_f(x) for x in s_lists[1]) + ']')
w('def s2List : List FNat := [' + ', '.join(fmt_f(x) for x in s_lists[2]) + ']')
w('')
w('theorem s012_match_answers :')
w('    (List.range 27).all (fun k => decide (s0List.getD k fZero = answerNat 0 k)) = true ∧')
w('    (List.range 27).all (fun k => decide (s1List.getD k fZero = answerNat 1 k)) = true ∧')
w('    (List.range 27).all (fun k => decide (s2List.getD k fZero = answerNat 2 k)) = true := by decide')
w('')
w('/-! ### 3. OOD distinctness, inverses, and `readG claims 0 = secondOut` -/')
w('')
w('def oodInvNat (k : ℕ) : FNat :=')
w('  match k with')
w(f'  | 0 => {fmt_f(ood_inv[0])}')
w(f'  | 1 => {fmt_f(ood_inv[1])}')
w(f'  | _ => {fmt_f(ood_inv[2])}')
w('')
w('theorem ood_distinct_ok :')
w('    wOodNat 0 ≠ wOodNat 1 ∧ wOodNat 0 ≠ wOodNat 2 ∧ wOodNat 1 ≠ wOodNat 2 := by decide')
w('')
w('theorem ood_inv_ok :')
w('    (List.range 3).all (fun k =>')
w('      let t := wOodNat k')
w('      decide (fMul (fAdd fOne (fMul t t)) (oodInvNat k) = fOne)) = true := by decide')
w('')
w('def foldRoundEvalNat (w : ℕ → ℕ) (b r : GNat) : GNat :=')
w('  let r0 := readGNat w 0; let r1 := readGNat w 1; let r2 := readGNat w 2')
w('  let r3 := readGNat w 3; let r4 := readGNat w 4; let r5 := readGNat w 5')
w('  let c4 := gSub (gSmulM inv4Nat b) r0')
w('  evalPolyGNat [r0, r1, r2, r3, c4, r4, r5] r')
w('')
w('def firstClaimNat : GNat :=')
w('  let g0 := readGNat (wordAt withdrawalG0Nat) 0')
w('  let terms := (List.range 7).map (fun i =>')
w('    batchGNat wAffineList ((List.range 30).map (fun c => gOfF (answerNat i c))))')
w('  evalPolyGNat (g0 :: terms) (gOfF wKappaNat)')
w('')
w('def firstOutNat : GNat := foldRoundEvalNat (wordAt withdrawalFold1Nat) firstClaimNat wFold0Nat')
w('def secondOutNat : GNat := foldRoundEvalNat (wordAt withdrawalFold2Nat) firstOutNat wFold1Nat')
w('')
w('theorem claim0_ok : claim0Nat = secondOutNat := by decide')
w('')
w('/-! ### 4. All 21 query fibre checks (`left = 0`) and `readG claims 1 = queryClaimOrd` -/')
w('')
w('def circleInvNat (h0 h1 : ℕ) (b0 b1 b2 b3 : GNat) : List GNat :=')
w('  let c0 := gSmulM inv4Nat (gAdd (gAdd b0 b1) (gAdd b2 b3))')
w('  let c1 := gSmulM ((inv4Nat * h1) % pNat) (gAdd (gSub b0 b1) (gSub b3 b2))')
w('  let c2 := gSmulM ((inv4Nat * h0) % pNat) (gSub (gAdd b0 b1) (gAdd b2 b3))')
w('  let c3 := gSmulM ((((inv4Nat * h0) % pNat) * h1) % pNat) (gAdd (gSub b0 b1) (gSub b2 b3))')
w('  [c0, c1, c2, c3]')
w('')
w('def lineInvNat (h2 h3 h4 : ℕ) (v0 v1 v2 v3 : GNat) : List GNat :=')
w('  let c0 := gSmulM inv4Nat (gAdd (gAdd v0 v1) (gAdd v2 v3))')
w('  let c1 := gSmulM inv4Nat (gAdd (gSmulM h2 (gSub v0 v1)) (gSmulM h3 (gSub v3 v2)))')
w('  let c2 := gSmulM ((inv4Nat * h4) % pNat) (gSub (gAdd v0 v1) (gAdd v2 v3))')
w('  let c3 := gSmulM ((inv4Nat * h4) % pNat) (gSub (gSmulM h2 (gSub v0 v1)) (gSmulM h3 (gSub v3 v2)))')
w('  [c0, c1, c2, c3]')
w('')
w('def openingBwordNat (aff : List GNat) (j s : ℕ) : GNat :=')
w('  let baseW := wordAt (withdrawalOpenBaseNat.getD j 0)')
w('  let baseCols := (List.range 27).map (fun c => gOfM (baseW (32 * s + c)))')
w('  let h0 := gOfF (readFNat (fun k => baseW (128 + 10 * s + k)) 0)')
w('  let h1 := gOfF (readFNat (fun k => baseW (128 + 10 * s + 5 + k)) 0)')
w('  let msk := gOfF (readFNat (fun k => baseW (32 * s + 27 + k)) 0)')
w('  batchGNat aff (baseCols ++ [h0, h1, msk])')
w('')
w('def openingVNat (j s : ℕ) : GNat :=')
w('  readGNat (wordAt (withdrawalOpenFoldNat.getD j 0)) s')
w('')
w('def queryLeftZero (j : ℕ) : Bool :=')
w('  let b0 := openingBwordNat wAffineList j 0')
w('  let b1 := openingBwordNat wAffineList j 1')
w('  let b2 := openingBwordNat wAffineList j 2')
w('  let b3 := openingBwordNat wAffineList j 3')
w('  let u := evalPolyGNat (circleInvNat (hintWordNat j 0) (hintWordNat j 1) b0 b1 b2 b3) wFold0Nat')
w('  let lane := realLocsList.getD j 0 % 4')
w('  decide (u = openingVNat j lane)')
w('')
w('theorem left_21_c0 : (List.range 7).all (fun j => queryLeftZero j) = true := by decide')
w('theorem left_21_c1 : (List.range 7).all (fun j => queryLeftZero (7 + j)) = true := by decide')
w('theorem left_21_c2 : (List.range 7).all (fun j => queryLeftZero (14 + j)) = true := by decide')
w('')
w('def queryRightNat (j : ℕ) : GNat :=')
w('  let v0 := openingVNat j 0; let v1 := openingVNat j 1')
w('  let v2 := openingVNat j 2; let v3 := openingVNat j 3')
w('  evalPolyGNat (lineInvNat (hintWordNat j 2) (hintWordNat j 3) (hintWordNat j 4) v0 v1 v2 v3) wFold1Nat')
w('')
w('def queryClaimNat : GNat :=')
w('  evalPolyGNat ((List.range 21).map queryRightNat) (gOfF wResidualNat)')
w('')
w('theorem claim1_ok : claim1Nat = queryClaimNat := by decide')
w('')
w('/-! ### 5. Semantic sumcheck (`running 10 = terminalAt`) -/')
w('')
w('def restoreSemEvalNat (raw : List FNat) (b r : FNat) : FNat :=')
w('  let a0 := raw.getD 0 fZero')
w('  let bnd := raw.foldl fAdd a0')
w('  let c1 := fSub b bnd')
w('  evalPolyFNat (a0 :: c1 :: raw.drop 1) r')
w('')
w('def semRunningNat : ℕ → FNat')
w('  | 0 => readFNat (wordAt withdrawalSemTotalNat) 0')
w('  | j + 1 =>')
w('    let raw := (List.range 27).map (fun k => readFNat (wordAt (withdrawalSemRoundsNat.getD j 0)) k)')
w('    restoreSemEvalNat raw (semRunningNat j) (wMaskedNat j)')
w('')
w('def selAtFNat (xs : List FNat) (r : ℕ) : FNat :=')
w('  (List.range 10).foldl (fun acc i =>')
w('    let xi := xs.getD i fZero')
w('    fMul acc (if r.testBit (9 - i) then xi else fSub fOne xi)) fOne')
w('')
w('def selVecMsb : List FNat → List FNat')
w('  | [] => [fOne]')
w('  | x :: xs =>')
w('    let prev := selVecMsb xs')
w('    let omx := fSub fOne x')
w('    prev.map (fun a => fMul a omx) ++ prev.map (fun a => fMul a x)')
w('')
w('def pin3InactiveNat (j : ℕ) : Bool :=')
w('  let r := V2.ZK.Concrete.row j')
w('  V2.ZK.Concrete.inactive j && !(r == 427 || r == 444 || r == 492 || r == 1019)')
w('')
w('def packFNat (f : ℕ → FNat) (g : ℕ) : FNat :=')
w('  let v0 := f (4 * g); let v1 := f (4 * g + 1)')
w('  let v2 := f (4 * g + 2); let v3 := f (4 * g + 3)')
w('  evalPolyFNat [v0, v1, v2, v3] fRoot')
w('')
w('def externalFNat (z : List FNat) : List FNat :=')
w('  let mixed := (List.range 24).map (fun i =>')
w('    let j := 4 * (i / 4)')
w('    let a := z.getD j fZero; let b := z.getD (j + 1) fZero')
w('    let c := z.getD (j + 2) fZero; let d := z.getD (j + 3) fZero')
w('    match i % 4 with')
w('    | 0 => fAdd (fAdd (fSmulM 2 a) (fSmulM 3 b)) (fAdd c d)')
w('    | 1 => fAdd (fAdd a (fSmulM 2 b)) (fAdd (fSmulM 3 c) d)')
w('    | 2 => fAdd (fAdd a b) (fAdd (fSmulM 2 c) (fSmulM 3 d))')
w('    | _ => fAdd (fAdd (fSmulM 3 a) b) (fAdd c (fSmulM 2 d)))')
w('  (List.range 24).map (fun i =>')
w('    let m0 := mixed.getD i fZero')
w('    (List.range 6).foldl (fun acc g => fAdd acc (mixed.getD (4 * g + i % 4) fZero)) m0)')
w('')
w('def extRoundFNat (rc z : List FNat) : List FNat :=')
w('  externalFNat ((List.range 24).map (fun i => fPow5 (fAdd (z.getD i fZero) (rc.getD i fZero))))')
w('')
w('def intRoundFNat (c : FNat) (z : List FNat) (u : FNat) : List FNat :=')
w('  let y0 := fPow5 (fAdd u c)')
w('  let y := y0 :: (z.drop 1).take 23')
w('  let s := y.foldl fAdd fZero')
w('  (List.range 24).map (fun i =>')
w('    if i = 0 then fSub s (fSmulM 2 y0)')
w('    else fAdd s (fSmulM ((2 ^ (i - 1)) % pNat) (y.getD i fZero)))')
w('')
w('def extRCNat (r i : ℕ) : FNat := fOfM ((Payment.fullConstants.getD r []).getD i 0)')
w('def intRCNat (r : ℕ) : FNat := fOfM (Payment.partialConstants.getD r 0)')
w('')
w('def poseidonQuadNat (locSel : List FNat) (blk : FNat) : List FNat :=')
w('  let l := fun i => locSel.getD i fZero')
w('  let frc0 := (List.range 24).map (fun i =>')
w('    fAdd (fAdd (fMul (l 1) (extRCNat 2 i)) (fMul (l 9) (extRCNat 4 i))) (fMul (l 10) (extRCNat 6 i)))')
w('  let frc1 := (List.range 24).map (fun i =>')
w('    fAdd (fAdd (fMul (l 1) (extRCNat 3 i)) (fMul (l 9) (extRCNat 5 i))) (fMul (l 10) (extRCNat 7 i)))')
w('  let qrc := (List.range 4).map (fun d =>')
w('    fAdd (fAdd (fMul (l 2) (intRCNat d)) (fMul (l 3) (intRCNat (4 + d))))')
w('         (fAdd (fMul (l 4) (intRCNat (8 + d))) (fMul (l 5) (intRCNat (12 + d)))))')
w('  let drc := (List.range 2).map (fun d =>')
w('    fAdd (fAdd (fMul (l 6) (intRCNat (16 + d))) (fMul (l 7) (intRCNat (18 + d))))')
w('         (fMul (l 8) (intRCNat (20 + d))))')
w('  let st0In := (List.range 24).map (fun i =>')
w('    if i < 14 then fAdd (s0List.getD i fZero) (s2List.getD i fZero) else s0List.getD i fZero)')
w('  let st0Out := extRoundFNat ((List.range 24).map (extRCNat 1))')
w('    (extRoundFNat ((List.range 24).map (extRCNat 0)) (externalFNat st0In))')
w('  let frOut := extRoundFNat frc1 (extRoundFNat frc0 (s0List.take 24))')
w('  let qu := intRoundFNat (qrc.getD 0 fZero) (s0List.take 24) (s0List.getD 0 fZero)')
w('  let qv := intRoundFNat (qrc.getD 1 fZero) qu (s0List.getD 24 fZero)')
w('  let qw := intRoundFNat (qrc.getD 2 fZero) qv (s0List.getD 25 fZero)')
w('  let qOut := intRoundFNat (qrc.getD 3 fZero) qw (s0List.getD 26 fZero)')
w('  let qAux := [fSub (s0List.getD 24 fZero) (qu.getD 0 fZero),')
w('               fSub (s0List.getD 25 fZero) (qv.getD 0 fZero),')
w('               fSub (s0List.getD 26 fZero) (qw.getD 0 fZero), fZero]')
w('  let tu := intRoundFNat (drc.getD 0 fZero) (s0List.take 24) (s0List.getD 0 fZero)')
w('  let tOut := intRoundFNat (drc.getD 1 fZero) tu (tu.getD 0 fZero)')
w('  let wQuad := fAdd (fAdd (l 2) (l 3)) (fAdd (l 4) (l 5))')
w('  let wFull := fAdd (fAdd (l 1) (l 9)) (l 10)')
w('  let wDbl := fAdd (fAdd (l 6) (l 7)) (l 8)')
w('  let first6 := (List.range 6).map (fun g =>')
w('    let pn := packFNat (fun k => s1List.getD k fZero) g')
w('    let r0 := fSub pn (packFNat (fun k => st0Out.getD k fZero) g)')
w('    let r1 := fSub pn (packFNat (fun k => frOut.getD k fZero) g)')
w('    let r2 := fSub pn (packFNat (fun k => qOut.getD k fZero) g)')
w('    let r3 := fSub pn (packFNat (fun k => tOut.getD k fZero) g)')
w('    fMul blk (fAdd (fAdd (fMul (l 0) r0) (fMul wFull r1)) (fAdd (fMul wQuad r2) (fMul wDbl r3))))')
w('  first6 ++ [fMul blk (fMul wQuad (packFNat (fun k => qAux.getD k fZero) 0))]')
w('')
w('def stAnchorNat : List ℕ := ' + str(st_anchor))
w('def stNullifierNat : List ℕ := ' + str(st_nullifier))
w('def stChangeNat : List ℕ := ' + str(st_change))
w('def stNextRootNat : List ℕ := ' + str(st_next_root))
w('def stFront0Nat : List ℕ := ' + str(st_front0))
w('def stFront2Nat : List ℕ := ' + str(st_front2))
w('def stAfter1Nat : List ℕ := ' + str(st_after1))
w('def stFrontierNat (j k : ℕ) : ℕ :=')
w('  if j = 0 then stFront0Nat.getD k 0 else if j = 2 then stFront2Nat.getD k 0 else (Payment.emptyRoots.getD j []).getD k 0')
w('def stAfterNat (j k : ℕ) : ℕ :=')
w('  if j = 1 then stAfter1Nat.getD k 0 else if j = 2 then stFront2Nat.getD k 0 else (Payment.emptyRoots.getD j []).getD k 0')
w('def recSaltOffNat : List ℕ := [0x7bdadee9, 0x3be856f4, 0x2bc8f149, 0x5ee51f40, 0x0472058a, 0x35aff69e, 0x630ea046, 0x30f37b3c, 0x09bdd504, 0x520438da]')
w('')
w('def payNodeB (b : ℕ) : Bool := (4 ≤ b && b < 25) || (33 ≤ b && b < 57)')
w('def payFixedB (b : ℕ) : Bool := b == 3 || b == 29 || b == 32 || b == 27 || b == 28')
w('def payNoteB (b : ℕ) : Bool := b == 1 || b == 30')
w('def payChunkN (b : ℕ) : ℕ :=')
w('  if payFixedB b then 0 else if b == 26 then 6 else if b == 2 || b == 31 || b == 28 then 8')
w('  else if b == 0 || payNodeB b then 10 else 14')
w('')
w('def payRowActive (r : ℕ) : Bool :=')
w('  r == 1019 || r == 1017 || r == 1018 || r == 1008 || r == 1010 || r == 1012 || r == 1014 ||')
w('  r == 44 || r == 508 || (r % 16 == 0 && r / 16 < 57) || (r / 16 < 57 && r % 16 == 12) ||')
w('  (57 ≤ r / 16 && r / 16 < 63 && r % 4 == 1) || (r % 16 == 11 && (r / 16 == 56 || r / 16 == 26 || r / 16 == 31 || r / 16 == 53 || r / 16 == 34))')
w('')
w('def payValNat (r i : ℕ) : FNat :=')
w('  let z := fun k => s0List.getD (k % 27) fZero')
w('  let y := fun k => s1List.getD (k % 27) fZero')
w('  let x := fun k => s2List.getD (k % 27) fZero')
w('  if r = 1019 then')
w('    if i = 14 then fSub (fMul (z 0) (z 1)) fOne')
w('    else if i = 15 then fSub (fMul (z 2) (z 3)) fOne else fZero')
w('  else if i < 24 then')
w('    if r = 1017 ∨ r = 1018 then')
w('      let bit := z 0')
w('      if i = 0 then fMul bit (fSub bit fOne)')
w('      else if i = 1 then fSub (fMul (z 11) (z 1)) bit')
w('      else if i < 13 then fMul (fSub fOne bit) (z (i - 1))')
w('      else if i = 13 then if r = 1017 then fMul (z 12) (fSub fOne bit) else bit')
w('      else fZero')
w('    else if r % 16 = 0 then')
w('      let b := r / 16')
w('      if payNodeB b then')
w('        if 10 ≤ i ∧ i < 20 then fZero else fSub (z i) (if i = 23 then fOfM 0x41531005 else fZero)')
w('      else if payFixedB b || payNoteB b || b == 0 || b == 25 then')
w('        let dom := if b = 0 then fOfM 0x41530001 else if b = 25 then fOfM 0x41530002 else if payNoteB b then fOfM 0x41530003 else fZero')
w('        let len := if b = 0 then fOfM 10 else if b = 25 then fOfM 20 else if payNoteB b then fOfM 22 else fZero')
w('        fSub (z i) (if i = 14 then dom else if i = 15 then len else fZero)')
w('      else fZero')
w('    else fZero')
w('  else if i < 48 then')
w('    let k := i - 24')
w('    if r / 16 < 57 ∧ r % 16 = 12 ∧ payChunkN (r / 16) ≤ k then z k')
w('    else if 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1 then')
w('      if k = 0 then fMul (z 0) (fSub (z 0) fOne)')
w('      else if k ≤ 10 then fMul (fSub fOne (z 0)) (fSub (y (k - 1)) (z k))')
w('      else if k ≤ 20 then fMul (z 0) (fSub (y (k - 1)) (z (k - 10)))')
w('      else fZero')
w('    else fZero')
w('  else if i < 84 then')
w('    let k := i - 48')
w('    if r = 1008 ∨ r = 1010 ∨ r = 1012 then')
w('      let v := fun j => if j < 10 then z j else if j < 20 then y (j - 10) else x (j - 20)')
w('      if k = 30 then fSub (z 10) ((List.range 30).foldl (fun acc j => fAdd acc (fSmulM ((2 ^ j) % pNat) (v j))) fZero)')
w('      else if k = 31 then y 10 else if k = 32 then x 10')
w('      else if k < 30 then fSub (fMul (v k) (v k)) (v k) else fZero')
w('    else if r = 1014 then')
w('      let v := fun j => if j < 16 then z (3 + j) else y (j - 14)')
w('      if k = 30 then fSub (z 2) ((List.range 30).foldl (fun acc j => fAdd acc (fSmulM ((2 ^ j) % pNat) (v j))) fZero)')
w('      else if k = 33 then fSub (fSub (z 0) (z 1)) (z 2)')
w('      else if k = 34 then fSub (fSub (y 0) (y 1)) (fOfM 37)')
w('      else if k < 30 then fSub (fMul (v k) (v k)) (v k) else fZero')
w('    else fZero')
w('  else if i < 94 then')
w('    let k := i - 84; let b := r / 16; let l := r % 16; let lvl := b - 34')
w('    if l = 11 then')
w('      let t0 := if b = 56 then fSub (z k) (fOfM (stAnchorNat.getD k 0)) else fZero')
w('      let t1 := if b = 26 then fSub (z k) (fOfM (stNullifierNat.getD k 0)) else fZero')
w('      let t2 := if b = 31 then fSub (z k) (fOfM (stChangeNat.getD k 0)) else fZero')
w('      let t3 := if b = 53 then fSub (z k) (fOfM (stNextRootNat.getD k 0)) else fZero')
w('      let t4 := if b = 34 then fSub (z k) (fOfM (stAfterNat 1 k)) else fZero')
w('      fAdd (fAdd (fAdd (fAdd t0 t1) t2) t3) t4')
w('    else if 34 ≤ b ∧ b < 54 then')
w('      if (5 : ℕ).testBit lvl then')
w('        if l = 12 then fSub (z k) (fOfM (stFrontierNat lvl k)) else fZero')
w('      else if l = 0 then fSub (z (10 + k)) (fOfM ((Payment.emptyRoots.getD lvl []).getD k 0)) else fZero')
w('    else fZero')
w('  else')
w('    if i = 94 then if r = 44 then fSub (z 7) (fOfM 77) else fZero')
w('    else if r = 508 then fSub (z 7) (fOfM 77)')
w('    else if r = 1010 then fSub (z 10) (fOfM 700) else fZero')
w('')
w('def payActiveRows : List ℕ := ' + str(active_rows))
w('theorem payActiveRows_eq : payActiveRows = (List.range 1024).filter payRowActive := by decide')
w('')
w('def pin3ActiveRows : List ℕ := ' + str([r for r in range(1024) if not pin3_inactive(row_perm(r))]))
w('theorem pin3ActiveRows_eq : pin3ActiveRows = (List.range 1024).filter (fun r => !pin3InactiveNat (V2.ZK.Concrete.row r)) := by decide')
w('')
w('def pay24Val : List FNat := [' + ', '.join(fmt_f(x) for x in pay24_val) + ']')
w('')
w('def payLaneNat (selPairs : List (ℕ × FNat)) (g : ℕ) : FNat :=')
w('  selPairs.foldl (fun acc p => fAdd acc (fMul p.2 (packFNat (payValNat p.1) g))) fZero')
w('')
for c in range(4):
    w(f'theorem pay24_c{c} : let sp := payActiveRows.map (fun r => (r, selAtFNat wMaskedList r)); (List.range 6).all (fun k => decide (payLaneNat sp ({6*c} + k) = pay24Val.getD ({6*c} + k) fZero)) = true := by decide')
w('')
w('def pin3EdgesList : List Payment.Edge := Payment.edges ++')
w('  [⟨0, 0, ⟨427, 0, 14, 4⟩, ⟨492, 0, 10, 4⟩⟩,')
w('   ⟨0, 0, ⟨427, 1, 18, 6⟩, ⟨508, 0, 0, 6⟩⟩,')
w('   ⟨1, 0, ⟨492, 0, 10, 4⟩, ⟨444, 0, 10, 4⟩⟩,')
w('   ⟨1, 0, ⟨508, 1, 0, 6⟩, ⟨460, 0, 0, 6⟩⟩,')
w('   ⟨0, 0, ⟨43, 1, 9, 1⟩, ⟨1019, 0, 0, 1⟩⟩,')
w('   ⟨0, 0, ⟨540, 0, 9, 1⟩, ⟨1019, 1, 2, 1⟩⟩]')
w('')
w('def edgeEnabledNat (e : Payment.Edge) : Bool :=')
w('  match e.kind with')
w('  | 0 => true')
w('  | 1 => false')
w('  | 2 => true')
w('  | 3 => !((5 : ℕ).testBit e.level)')
w('  | _ => (5 : ℕ).testBit e.level')
w('')
w('def patternEvalNat (idx : ℕ) (ep : Payment.Endpoint) (z1 : FNat) : FNat :=')
w('  let coeffs := fOfM (0x44000000 + idx) :: (List.range ep.width).map (fun k =>')
w('    let off := if idx = 135 ∧ ep.r = 492 then recSaltOffNat.getD (k % 10) 0')
w('      else if idx = 136 ∧ ep.r = 508 then recSaltOffNat.getD ((4 + k) % 10) 0 else 0')
w('    fAdd (s0List.getD ((ep.start + k) % 27) fZero) (fOfM off))')
w('  evalPolyFNat coeffs z1')
w('')
w('def atSlotNat (side : Payment.Edge → Payment.Endpoint) (slotJ : ℕ) (z1 z2 : FNat) : FNat × FNat :=')
w('  let pair := (List.range 139).foldl (fun (acc : FNat × FNat) idx =>')
w('    let e := pin3EdgesList.getD idx ⟨0, 0, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩')
w('    let ep := side e')
w('    if ep.slot = slotJ then')
w('      let ar := selAtFNat wMaskedList ep.r')
w('      (fAdd acc.1 (fMul ar (patternEvalNat idx ep z1)),')
w('       if edgeEnabledNat e then fAdd acc.2 ar else acc.2)')
w('    else acc) (fZero, fZero)')
w('  (fSub z2 pair.1, pair.2)')
w('')
w('def helperAtNat (actAt z1 z2 h : FNat) : FNat :=')
w('  let u := atSlotNat Payment.Edge.src 0 z1 z2')
w('  let v := atSlotNat Payment.Edge.src 1 z1 z2')
w('  let w := atSlotNat Payment.Edge.dst 0 z1 z2')
w('  let y := atSlotNat Payment.Edge.dst 1 z1 z2')
w('  let pd := fMul u.1 v.1; let cd := fMul w.1 y.1')
w('  let pn := fAdd (fMul u.2 v.1) (fMul v.2 u.1)')
w('  let cn := fAdd (fMul w.2 y.1) (fMul y.2 w.1)')
w('  fMul actAt (fMul (fMul pd cd) (fSub (fMul pd (fAdd (fMul h cd) cn)) (fMul cd pn)))')
w('')
w('def terminalAtNat : FNat :=')
w('  let locSel := selVecMsb (wMaskedList.drop 6)')
w('  let blkSel := selVecMsb (wMaskedList.take 6)')
w('  let blk := (List.range 57).foldl (fun acc r => fAdd acc (blkSel.getD r fZero)) fZero')
w('  let actAt := pin3ActiveRows.foldl (fun acc r => fAdd acc (selAtFNat wMaskedList r)) fZero')
w('  let poseidon7 := poseidonQuadNat locSel blk')
w('  let h0 := helperAtNat actAt wCopy00 wCopy01 (answerNat 0 27)')
w('  let h1 := helperAtNat actAt wCopy10 wCopy11 (answerNat 0 28)')
w('  let comp := evalPolyFNat (poseidon7 ++ pay24Val ++ [h0, h1]) wThetaNat')
w('  let eqVal := (List.range 10).foldl (fun acc i =>')
w('    let yi := wEqNat i; let xi := wMaskedNat i')
w('    fMul acc (fAdd (fMul (fSub fOne yi) (fSub fOne xi)) (fMul yi xi))) fOne')
w('  let mu2 := fMul wMuNat wMuNat')
w('  fAdd (answerNat 3 29) (fMul wEtaNat (fAdd (fMul eqVal comp)')
w('    (fMul (fAdd wMuNat (fMul mu2 (fSub fOne actAt))) (fAdd (answerNat 0 27) (fMul mu2 (answerNat 0 28))))))')
w('')
w('theorem semantic_sumcheck_ok : semRunningNat 10 = terminalAtNat := by decide')
w('')
w('/-! ### 6. Final sumcheck (`running 6 = finalEval T.final * finalEval lastWeightOrd`) -/')
w('')
w('def restoreQuadEvalNat (raw0 raw1 b r : GNat) : GNat :=')
w('  let c1 := gSub b (gAdd (gAdd raw0 raw0) raw1)')
w('  evalPolyGNat [raw0, c1, raw1] r')
w('')
w('def finalRunningNat : ℕ → GNat')
w('  | 0 => gAdd claim0Nat (gMul (gOfF wFinalBatchNat) claim1Nat)')
w('  | j + 1 =>')
w('    let w := wordAt (withdrawalFinalRoundsNat.getD j 0)')
w('    restoreQuadEvalNat (readGNat w 0) (readGNat w 1) (finalRunningNat j) (gOfF (wFinalRoundNat j))')
w('')
w('def cubeEvalStep (r : GNat) : List GNat → List GNat')
w('  | a :: b :: rest => gAdd a (gMul (gSub b a) r) :: cubeEvalStep r rest')
w('  | _ => []')
w('')
w('def cubeEval6Nat (vec : List GNat) (rs : List GNat) : GNat :=')
w('  (rs.foldl (fun v r => cubeEvalStep r v) vec).getD 0 gZero')
w('')
w('def dual4Nat (a : GNat) (x0 x1 x2 x3 : GNat) : GNat :=')
w('  let a2 := gMul a a; let a3 := gMul a2 a')
w('  let s := gAdd (gAdd x0 (gMul a x3)) (gAdd (gMul a2 x2) (gMul a3 x1))')
w('  gSmulM inv4Nat s')
w('')
w('def shiftedNat (r : ℕ) : List FNat :=')
w('  (List.range 10).map (fun i =>')
w('    let xi := wMaskedNat i')
w('    if r = 0 then xi')
w('    else if r = 1 then')
w('      let carry := (wMaskedList.drop (i + 1)).foldl fMul fOne')
w('      fSub (fAdd xi carry) (fSmulM 2 (fMul xi carry))')
w('    else if i = 6 ∨ i = 7 then fSub fOne xi else xi)')
w('')
w('def sh0List : List FNat := [' + ', '.join(fmt_f(x) for x in sh0) + ']')
w('def sh1List : List FNat := [' + ', '.join(fmt_f(x) for x in sh1) + ']')
w('def sh2List : List FNat := [' + ', '.join(fmt_f(x) for x in sh2) + ']')
w('theorem shifted_lists_ok : sh0List = shiftedNat 0 ∧ sh1List = shiftedNat 1 ∧ sh2List = shiftedNat 2 := by decide')
w('')
w('def lineAtGo (k : ℕ) : ℕ → FNat → FNat → FNat')
w('  | 0, _, acc => acc')
w('  | b + 1, cur, acc =>')
w('    let acc\' := if k.testBit (8 - b) then fMul acc cur else acc')
w('    lineAtGo k b (fSub (fSmulM 2 (fMul cur cur)) fOne) acc\'')
w('')
w('def lineAt9Nat (a : FNat) (k : ℕ) : FNat :=')
w('  (List.range 9).foldl (fun (st : FNat × FNat) b =>')
w('    let acc\' := if k.testBit b then fMul st.2 st.1 else st.2')
w('    (fSub (fSmulM 2 (fMul st.1 st.1)) fOne, acc\')) (a, fOne) |>.2')
w('')
w('def oodANat (k : ℕ) : FNat :=')
w('  let t := wOodNat k; fMul (fSub fOne (fMul t t)) (oodInvNat k)')
w('')
w('def oodBNat (k : ℕ) : FNat :=')
w('  let t := wOodNat k; fMul (fSmulM 2 t) (oodInvNat k)')
w('')
w('def oodAList : List FNat := [' + ', '.join(fmt_f(x) for x in ood_a) + ']')
w('def oodBList : List FNat := [' + ', '.join(fmt_f(x) for x in ood_b) + ']')
w('theorem ood_ab_ok :')
w('    (List.range 3).all (fun k => decide (oodAList.getD k fZero = oodANat k ∧ oodBList.getD k fZero = oodBNat k)) = true := by decide')
w('')
w('def maskWeightAtNat (j : ℕ) : FNat :=')
w('  if 64 ≤ j ∧ j < 320 then')
w('    let off := j - 64; let i := off / 32; let rem := off % 32')
w('    if rem < 14 then fPow (wMaskedNat i) rem')
w('    else if 16 ≤ rem ∧ rem < 30 then fPow (wMaskedNat i) (rem - 2)')
w('    else fZero')
w('  else if 960 ≤ j ∧ j < 1024 then')
w('    let off := j - 960; let i := 8 + off / 32; let rem := off % 32')
w('    if rem < 14 then fPow (wMaskedNat i) rem')
w('    else if 16 ≤ rem ∧ rem < 30 then fPow (wMaskedNat i) (rem - 2)')
w('    else fZero')
w('  else fZero')
w('')
w('def maskInvNat (j : ℕ) : Option (ℕ × ℕ) :=')
w('  if 64 ≤ j ∧ j < 320 then')
w('    let off := j - 64; let i := off / 32; let rem := off % 32')
w('    if rem < 14 then some (i, rem) else if 16 ≤ rem ∧ rem < 30 then some (i, rem - 2) else none')
w('  else if 960 ≤ j ∧ j < 1024 then')
w('    let off := j - 960; let i := 8 + off / 32; let rem := off % 32')
w('    if rem < 14 then some (i, rem) else if 16 ≤ rem ∧ rem < 30 then some (i, rem - 2) else none')
w('  else none')
w('')
w('theorem maskInv_spec_fwd :')
w('    (List.range 10).all (fun i => (List.range 28).all (fun h =>')
w('      decide (maskInvNat (V2.ZK.Concrete.maskIndex i h) = some (i, h)))) = true := by decide')
w('')
w('theorem maskInv_spec_bwd :')
w('    (List.range 1024).all (fun j => match maskInvNat j with')
w('      | some (i, h) => decide (i < 10 ∧ h < 28 ∧ V2.ZK.Concrete.maskIndex i h = j)')
w('      | none => true) = true := by decide')
w('')
w('def rowWeightAtNat (j : ℕ) : GNat :=')
w('  let r := V2.ZK.Concrete.row j')
w('  let w0 := if pin3InactiveNat j then fOne else fZero')
w('  let w1 := selAtFNat sh0List r')
w('  let w2 := selAtFNat sh1List r')
w('  let w3 := selAtFNat sh2List r')
w('  let w4 := maskWeightAtNat j')
w('  let l0 := lineAt9Nat (oodAList.getD 0 fZero) (j / 2)')
w('  let w5 := if j % 2 = 0 then l0 else fMul l0 (oodBList.getD 0 fZero)')
w('  let l1 := lineAt9Nat (oodAList.getD 1 fZero) (j / 2)')
w('  let w6 := if j % 2 = 0 then l1 else fMul l1 (oodBList.getD 1 fZero)')
w('  let l2 := lineAt9Nat (oodAList.getD 2 fZero) (j / 2)')
w('  let w7 := if j % 2 = 0 then l2 else fMul l2 (oodBList.getD 2 fZero)')
w('  gOfF (evalPolyFNat [w0, w1, w2, w3, w4, w5, w6, w7] wKappaNat)')
w('')
w('def dual2AtNat (t : ℕ) : GNat :=')
w('  let m0 := dual4Nat wFold0Nat (rowWeightAtNat (16 * t)) (rowWeightAtNat (16 * t + 1)) (rowWeightAtNat (16 * t + 2)) (rowWeightAtNat (16 * t + 3))')
w('  let m1 := dual4Nat wFold0Nat (rowWeightAtNat (16 * t + 4)) (rowWeightAtNat (16 * t + 5)) (rowWeightAtNat (16 * t + 6)) (rowWeightAtNat (16 * t + 7))')
w('  let m2 := dual4Nat wFold0Nat (rowWeightAtNat (16 * t + 8)) (rowWeightAtNat (16 * t + 9)) (rowWeightAtNat (16 * t + 10)) (rowWeightAtNat (16 * t + 11))')
w('  let m3 := dual4Nat wFold0Nat (rowWeightAtNat (16 * t + 12)) (rowWeightAtNat (16 * t + 13)) (rowWeightAtNat (16 * t + 14)) (rowWeightAtNat (16 * t + 15))')
w('  dual4Nat wFold1Nat m0 m1 m2 m3')
w('')
w('def foldedWeights64Val : List GNat := [' + ', '.join(fmt_g(x) for x in folded_weights_64) + ']')
w('')
for c in range(8):
    w(f'theorem foldedWeights_c{c} : (List.range 8).all (fun k => decide (dual2AtNat ({8*c} + k) = foldedWeights64Val.getD ({8*c} + k) gZero)) = true := by decide')
w('')
w('def zNodeListNat : List ℕ := [' + ', '.join(str(z) for z in z_nodes) + ']')
w('')
w('theorem zNodeList_ok :')
w('    (List.range 21).all (fun k =>')
w('      let d4 := divisorNat (realLocsList.getD k 0) 4')
w('      decide (zNodeListNat.getD k 0 = (2 * d4 * d4 + pNat - 1) % pNat)) = true := by decide')
w('')
w('def queryFactorGo : List GNat → ℕ → GNat')
w('  | [], _ => gOne')
w('  | r :: rest, cur =>')
w('    let fac := gAdd (gSub gOne r) (gSmulM cur r)')
w('    gMul fac (queryFactorGo rest ((2 * cur * cur + pNat - 1) % pNat))')
w('')
w('def queryFactorNat (z : ℕ) (rs : List GNat) : GNat := queryFactorGo rs z')
w('')
w('def finalEvalQueryNat : GNat :=')
w('  let rs := wFinalRoundList.map gOfF')
w('  evalPolyGNat ((List.range 21).map (fun k => queryFactorNat (zNodeListNat.getD k 0) rs)) (gOfF wResidualNat)')
w('')
w('def finalEvalTNat : GNat :=')
w('  let rs := wFinalRoundList.map gOfF')
w('  cubeEval6Nat ((List.range 64).map (fun t => readGNat (wordAt withdrawalFinalTableNat) t)) rs')
w('')
w('def finalEvalWNat : GNat :=')
w('  let rs := wFinalRoundList.map gOfF')
w('  gAdd (cubeEval6Nat foldedWeights64Val rs) (gMul (gOfF wFinalBatchNat) finalEvalQueryNat)')
w('')
w('theorem final_sumcheck_ok : finalRunningNat 6 = gMul finalEvalTNat finalEvalWNat := by decide')
w('')
w('/-! ### 7. Degree-62 `M[X]` Bézout witness `(U, V)` for `final_poly_ne_zero` -/')
w('')
w('def polyAddM : List ℕ → List ℕ → List ℕ')
w('  | [], b => b.map (· % pNat)')
w('  | a, [] => a.map (· % pNat)')
w('  | x :: xs, y :: ys => ((x + y) % pNat) :: polyAddM xs ys')
w('')
w('def polySubM : List ℕ → List ℕ → List ℕ')
w('  | [], b => b.map (fun y => (pNat - y % pNat) % pNat)')
w('  | a, [] => a.map (· % pNat)')
w('  | x :: xs, y :: ys => ((x + pNat - y % pNat) % pNat) :: polySubM xs ys')
w('')
w('def polyMulM : List ℕ → List ℕ → List ℕ')
w('  | [], _ => []')
w('  | [x], b => b.map (fun y => (x * y) % pNat)')
w('  | x :: xs, b => polyAddM (b.map (fun y => (x * y) % pNat)) (0 :: polyMulM xs b)')
w('')
w('def dPolyTable : List (List ℕ) := [')
for k in range(6):
    comma = ',' if k < 5 else ''
    w('  [' + ', '.join(str(x) for x in Dpoly[k]) + ']' + comma)
w(']')
w('')
w('theorem dPolyTable_ok :')
w('    dPolyTable.getD 0 [] = [0, 1] ∧')
w('    (List.range 5).all (fun k =>')
w('      let prev := dPolyTable.getD k []')
w('      let sq := polyMulM prev prev')
w('      decide (dPolyTable.getD (k + 1) [] = polySubM (sq.map (fun c => (2 * c) % pNat)) [1])) = true := by decide')
w('')
w('def nPolyM (t : ℕ) : List ℕ :=')
w('  (List.range 6).foldl (fun acc b => if t.testBit b then polyMulM acc (dPolyTable.getD b []) else acc) [1]')
w('')
w('def finalPolyChunkM (limb lo : ℕ) : List ℕ :=')
w('  (List.range 16).foldl (fun acc k =>')
w('    let t := lo + k')
w('    let c := wordAt withdrawalFinalTableNat (10 * t + limb) % pNat')
w('    polyAddM acc ((nPolyM t).map (fun a => (c * a) % pNat))) (List.replicate 64 0)')
w('')
w('def finalPoly0Val : List ℕ := [' + ', '.join(str(x) for x in P0_64) + ']')
w('def finalPoly1Val : List ℕ := [' + ', '.join(str(x) for x in P1_64) + ']')
for c in range(4):
    w(f'def finalPoly0Chunk{c} : List ℕ := [' + ', '.join(str(x) for x in P0_chunks[c]) + ']')
    w(f'def finalPoly1Chunk{c} : List ℕ := [' + ', '.join(str(x) for x in P1_chunks[c]) + ']')
w('')
for c in range(4):
    w(f'theorem finalPoly0_c{c} : finalPolyChunkM 0 {16*c} = finalPoly0Chunk{c} := by decide')
for c in range(4):
    w(f'theorem finalPoly1_c{c} : finalPolyChunkM 1 {16*c} = finalPoly1Chunk{c} := by decide')
w('')
w('theorem finalPoly0_sum :')
w('    polyAddM (polyAddM finalPoly0Chunk0 finalPoly0Chunk1) (polyAddM finalPoly0Chunk2 finalPoly0Chunk3) = finalPoly0Val := by decide')
w('theorem finalPoly1_sum :')
w('    polyAddM (polyAddM finalPoly1Chunk0 finalPoly1Chunk1) (polyAddM finalPoly1Chunk2 finalPoly1Chunk3) = finalPoly1Val := by decide')
w('')
w('def bezoutU : List ℕ := [' + ', '.join(str(x) for x in U) + ']')
w('def bezoutV : List ℕ := [' + ', '.join(str(x) for x in V) + ']')
w('')
w('theorem bezout_ok :')
w('    let sum := polyAddM (polyMulM bezoutU finalPoly0Val) (polyMulM bezoutV finalPoly1Val)')
w('    sum.headD 0 = 1 ∧ sum.tail.all (· == 0) = true := by')
w('  decide')
w('')
w('end')
w('end V2.Refine.Iff.Accepting')

out_path = HERE / 'Pin3AlgebraData.lean'
out_path.write_text('\n'.join(out_lines) + '\n')
print(f'Wrote {out_path} ({len(out_lines)} lines)')
