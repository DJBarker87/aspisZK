"""Exact V2 soundness bounds. Only the presentation uses logarithms."""
from fractions import Fraction as R
from math import comb, isqrt, log2

p = 2**31 - 1
B = 2**256
N, q = 2**21, 21
n = (4*N, N, N//4)
d = (1024, 255, 63)


def ceil_div(x, y):
    return -(-x // y)


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def report(label, x):
    print(f"{label:29} {bits(x):12.6f}")


def mul(u, v):
    x, y = u
    a, b = v
    return (x*a-y*b) % p, (x*b+y*a) % p


def power(u, k):
    r = (1, 0)
    while k:
        if k & 1:
            r = mul(r, u)
        u = mul(u, u)
        k >>= 1
    return r


generator = (2, 1268011823)
assert power(generator, 2**30) == (p-1, 0)
assert mul(generator, (2, -generator[1])) == (1, 0)
# Exact ceiling of 1.1 sqrt(1024 * 4N), then divide by four per fold.
T0 = isqrt(121*d[0]*n[0]//100) + 1
assert 100*(T0-1)**2 < 121*d[0]*n[0] < 100*T0**2
T = tuple(ceil_div(T0, 4**i) for i in range(3))
L = tuple(s*(t-k)//(t*t-s*k) for s, t, k in zip(n, T, d))
assert T == (101951, 25488, 6372) and L == (469, 460, 436)
print("n, degree, threshold, list, m, MCA cap for degree 1,3,3")
caps = []
for s, k, t, ell in zip(n, d, T, L):
    assert t*t > s*k
    # m = ceil(sqrt(n*d)/(T-sqrt(n*d))) in BCH+25 Thm 4.6.
    assert (9*t)**2 < 100*s*k and (10*t)**2 >= 121*s*k
    h = R(21, 2)
    rho, gamma = R(k, s), 1-R(t, s)
    # The real bound is a rational multiple of sqrt(n/d).
    factor = (2*h**5+3*h*gamma*rho)*s/(3*rho) + h
    square = factor**2 / rho
    degree = 1 if s == n[0] else 3
    square *= degree**2
    cap = isqrt(square.numerator // square.denominator)
    assert cap**2 <= square < (cap+1)**2
    caps.append(cap)
    print(s, k, t, ell, 10, cap)

a = R(ceil_div(B, p**5), B)
b = a*a
assert B % p**5 >= p
# Carry bound for the little-endian 32-bit word expansion.
carry = 0
for j in range(5):
    acc = carry + (2**32-1)*sum(2**i*comb(i, j) for i in range(j, 8))
    assert (acc >> 31) < 2**15
    carry = acc//p
reject = p*a
ood_atom = a/(1-reject)
pair = comb(L[0], 2)*(1024*ood_atom)**3
mca = [w*c*b for w, c in zip((29, 1, 1), caps)]
subspace = L[0]*b
support = max(ceil_div(T[0], 4), T[1], 4*(T[2]-1)+1)-1
assert support == 25487
hit = R(comb(support, q), comb(N, q))
print("Negative base-two logarithms of upper bounds")
for label, x in zip(("affine MCA", "first fold MCA", "second fold MCA"), mca):
    report(label, x)
report("circle subspace", subspace)
report("MCA and subspace", sum(mca)+subspace)
report("joint pair", pair)
report("OOD exhaustion (reject)", 3*reject**16)
report("OOD duplicate (reject)", 3*ood_atom)
report("scan exhaustion (reject)", comb(64, 44)*R(20, N)**44)
report("single intersection", hit)
report("previous two supports", 2*hit)

# For one broken active link, exclude equality with any consumer, poles
# (including empty slots) and roots of the cleared log derivative.
links = 133
bad_copy = 24*links + (2*links+1) + (2*links-1)
terms = {
    "0-3 dual copy": L[0]*(bad_copy*a)**2,
    "4 theta": L[0]*32*a,
    "5-14 equality": L[0]*10*a,
    "15 mu": L[0]*4*a,
    "16 eta": L[0]*a,
    "17-26 sumcheck": L[0]*270*a,
    "27 separation": pair,
    "30 affine": mca[0]+subspace+L[0]*b,
    "31 kappa": L[0]*7*a,
    "32 first fold": mca[1]+L[0]*6*b,
    "33 second fold": mca[2]+L[0]*6*b,
    "34 sampling": hit,
    "35 residual": 40*a,
    "49 final batching": a,
    "50-55 final rounds": 12*a,
}
for label, x in terms.items():
    report(label, x)
linear = sum(terms.values())
report("sum before extraction", linear)
assert max(terms.values()) == hit
parents = [sum(min(q, 2**i) for i in range(h)) + 21-h for h in (21, 21, 19)]
assert parents == [367, 367, 327]
transcript = 1 + 27*3 + (1+3*16+1) + 1 + 60 + 3 + 2*4 + 17 + 3 + 7*3
v = transcript + 3*q + sum(parents)
assert (transcript, v) == (245, 1369)
print("copy roots per pair, transcript, parents, total reads", bad_copy, transcript, parents, v)

# Scan the intersection of the two exact fold tests and interpolate the
# four channels on the first 256 successful fibres. No decoder abort.
total = linear
report("total per submission", total)
size = d[1]+1
channels = 4*27
assert size == 256 and 4*size == d[0] and T[1] >= size
geometry = 3*6+9*3
transform = 8+4+4
scan = geometry + 2*63 + 2*(transform+6) + 4*29*2
matrix = size*(27*transform+7*3+255+(size+channels)*(2*size-1))
assert (scan, matrix) == (447, 47798272)
# Count additions for the 10 owner, 3*22 note and 20 nullifier words.
perm = 9*(24*5+4*11) + 8*24*4 + 22*(4+23+48)
semantic_calls = 1 + 3*2 + 2 + 24 + 21
check = semantic_calls*perm+10+3*22+20
assert (perm, semantic_calls, check) == (3894, 54, 210372)
print("scan per fibre, interpolation, spend check", scan, matrix, check)
print("worst case including check", N*scan+matrix+check)
quintic_mul = 25+16+4*3
decic_mul = 4*quintic_mul+2*5
base_cap = N*(geometry+(scan-geometry)*decic_mul)+matrix+check
assert base_cap == 187300613572
print("base-field cap, trie edges after indexing", base_cap, N*66*256)
# Optional independent sampling with replacement, then deterministic fallback.
trials = 2**16
rate = R(T[1]-size+1, N)
# Exact binomial tail via successive terms with common denominator N^trials.
good = T[1]-size+1
bad = N-good
term = bad**trials
tail = term
for j in range(1, size):
    term = term*(trials-j+1)*good//(bad*j)
    tail += term
assert tail*2**260 < N**trials
expected = size/rate + R(N, 2**260)
print("expected scan and arithmetic caps on good transcripts",
      float(expected), float(expected*scan+matrix+check))
assert expected < 21277 and expected*scan+matrix+check < 57519257


def check_fibres():
    """Check signs, both folds and 256-node recovery on a base-field example."""
    from random import Random
    rng = Random(128)

    def point(u):
        return power(generator, 128+512*int(f"{u:021b}"[::-1], 2))

    def double(x):
        return (2*x*x-1) % p

    def evaluate(coeffs, factors):
        for x in factors:
            coeffs = [(a+x*b) % p for a, b in zip(coeffs[::2], coeffs[1::2])]
        assert len(coeffs) == 1
        return coeffs[0]

    def line(coeffs, x):
        factors = []
        while 2**len(factors) < len(coeffs):
            factors.append(x)
            x = double(x)
        return evaluate(coeffs, factors)

    def butterfly(values, left, right):
        a, b, c, d = values
        return a+b, (a-b)*left % p, d+c, (d-c)*right % p

    def transform(values, x, y, z):
        u, a, v, b = butterfly(values, *y)
        return [(t*pow(4*w, -1, p)) % p
                for t, w in zip((u+v, a+b, u-v, a-b), (1, x, z, x*z))]

    coeffs = [rng.randrange(p) for _ in range(1024)]
    alpha, beta = rng.randrange(p), rng.randrange(p)
    first = [evaluate(coeffs[i:i+4], [alpha, alpha**2]) for i in range(0, 1024, 4)]
    final = [evaluate(first[i:i+4], [beta, beta**2]) for i in range(0, 256, 4)]
    samples = {}
    for u in rng.sample(range(N), size):
        x, y = point(u)
        l = double(x)
        factors = [y, x, l]
        while len(factors) < 10:
            factors.append(double(factors[-1]))
        values = [evaluate(coeffs, [sy*y, sx*x]+factors[2:])
                  for sx, sy in ((1, 1), (1, -1), (-1, -1), (-1, 1))]
        h = transform(values, y, (1, 1), x)
        assert evaluate(h, [alpha, alpha**2]) == line(first, l)
        nodes = [double(point(4*(u//4)+j)[0]) for j in range(4)]
        a, b = nodes[0], nodes[3]
        assert nodes == [a, p-a, p-b, b] and nodes[u % 4] == l
        z = double(a)
        h1 = transform([line(first, t) for t in nodes], 1,
                       (pow(a, -1, p), pow(b, -1, p)), z)
        assert evaluate(h1, [beta, beta**2]) == line(final, double(z))
        samples[l] = h

    # Independent Lagrange evaluation in the ordinary monomial basis.
    assert len(samples) == size
    target = next(t for t in range(size+1) if t not in samples)
    result = [0]*4
    for x, h in samples.items():
        num = den = 1
        for y in samples:
            if y != x:
                num, den = num*(target-y) % p, den*(x-y) % p
        for j in range(4):
            result[j] = (result[j]+num*pow(den, -1, p)*h[j]) % p
    assert result == [line(coeffs[j::4], target) for j in range(4)]
    # Recover the actual coefficients in the doubling basis. Use the same
    # elimination for four right-hand sides as for the full 27*4.
    rows = []
    for x, h in samples.items():
        row = [1]
        for _ in range(8):
            row += [x*y % p for y in row]
            x = double(x)
        rows.append(row+h)
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        inv = pow(rows[j][j], -1, p)
        rows[j] = [v*inv % p for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                scale = row[j]
                rows[i] = [(a-scale*b) % p for a, b in zip(row, rows[j])]
    assert [v for row in rows for v in row[size:]] == coeffs
    print("Base-field folds, interpolation and recovery", len(samples),
          "fibres,", len(coeffs), "coefficients")


check_fibres()


def graph(s):
    return R(comb(s, 2)+s*(s+1), B)


# Add one step per inspected byte and per semantic permutation to the
# arithmetic and trie counts. Other reduction work is charged separately.
extract_cap = base_cap + N*(66*256+63*66+934) + semantic_calls
assert extract_cap < 2**38
print("extraction subtotal excluding log index and other work", extract_cap)


def poseidon_terms(t, h=1):
    """Hypotheses for the fixed permutation. Proved only in the generic game."""
    assert 0 <= h <= t < p**10
    atom = R(p**14, p**24-t)
    pairs = comb(t, 2)
    return {
        "note collision": (2*pairs+t)*atom,
        "owner collision": (pairs+t)*atom,
        # Note setup (pairs+t), either child (2*pairs+2*t), and
        # forward digest collision or zero (pairs+t).
        "reachable node collision or zero": (4*pairs+4*t)*atom,
        "nullifier collision": (2*pairs+t)*atom,
        "owner preimage": (h*t*(R(1, p**10-t)+R(1, p**14-t)+atom)
                           if h else R(0)),
    }


def poseidon(t, h=1):
    if t >= p**10:
        return R(1)
    return min(R(1), sum(poseidon_terms(t, h).values()))


def bound(Q, k, extra=0, semantic=0, owners=0):
    return min(R(1), (Q+extra)*hit + k*total + graph(Q+extra+v*k)
               + poseidon(semantic, owners))


print("log2 Q, k, linear, SHA graph, semantic CR and zero, owner Pre, combined")
for e, k in [(None, 1), (64, 1), (80, 1), (96, 1), (120, 1), (96, 2**40)]:
    Q = 0 if e is None else 2**e
    # Independent illustrative total reduction budget, not implied by Q.
    t = 2**12*(Q+v*k) + 2**38*k
    terms24 = poseidon_terms(t)
    pre = terms24.pop("owner preimage")
    cr = sum(terms24.values())
    assert cr == (9*comb(t, 2)+7*t)*R(p**14, p**24-t)
    values = (Q*hit+k*total, graph(Q+v*k), cr, pre,
              bound(Q, k, semantic=t, owners=1))
    print(e, k, *(f"{bits(x):.6f}" for x in values))
    assert values[-1] == min(1, sum(values[:-1]))
assert bound(0, 1, semantic=2**12*v+2**38, owners=1) < R(1, 2**133)
assert poseidon(0, 0) == 0 and poseidon(p**10) == 1
assert poseidon_terms(100, 0)["owner preimage"] == 0
assert poseidon_terms(100, 7)["owner preimage"] == 7*poseidon_terms(100)["owner preimage"]
assert bound(2**128, 1) == 1
for width in (256, 257, 258, 264):
    s = 2**128
    print("width, graph at 2^128 calls", width, float(graph(s)*R(B, 2**width)))
print("extra sibling and root bytes", sum([347,347,307])+3)


def check_source(root):
    """Check table identities in the reconstructed source, without compiling."""
    import ast
    import hashlib
    import re
    from pathlib import Path
    root = Path(root)
    manifest = Path(__file__).with_name('v2-record-sources.sha256')
    entries = manifest.read_text().splitlines()
    for entry in entries:
        digest, filename = entry.split()
        assert hashlib.sha256((root / filename).read_bytes()).hexdigest() == digest
    probe = root / 'crates/aspis-r1-cost-probe/src'
    statement = root / 'crates/aspis-statement/src/pool_v1'
    source = (statement / 'f5w24_copy.rs').read_text()

    # Recompute the entire empty lane from the zero pair sentinel.
    pose = (statement.parent / 'poseidon24.rs').read_text()
    for name, value in [('WIDTH', 24), ('RATE', 14), ('CAPACITY', 10),
                        ('DIGEST_ELEMS', 10), ('ROUNDS', 30)]:
        assert f'POSEIDON24_{name}: usize = {value};' in pose
    spend = (statement.parent / 'spend.rs').read_text()
    for i, name in enumerate(('OWNER_KEY', 'NULLIFIER', 'NOTE'), 1):
        assert f'DOMAIN_{name}: M31 = M31(0x4153_000{i});' in spend
    tweak = 0x41531005
    assert ('MERKLE_NODE_COMPRESSION_V3_TWEAK: M31 = M31(0x4153_1005);'
            in (statement.parent / 'poseidon2.rs').read_text())

    def constants(name):
        raw = re.search(r'const '+name+r': .*? = (\[.*?\]);', pose, re.S)[1]
        return ast.literal_eval(raw.replace('M31(', '('))

    initial, inner, final = map(constants, ('EXTERNAL_INITIAL_24', 'INTERNAL_24',
                                           'EXTERNAL_FINAL_24'))
    assert (len(initial), len(inner), len(final)) == (4, 22, 4)
    assert constants('INTERNAL_SHIFTS_24') == list(range(23))

    def external(state):
        y = []
        for i in range(0, 24, 4):
            block = state[i:i+4]
            for _ in range(4):
                a, b, c, d = block
                y.append(2*a+3*b+c+d)
                block = block[1:]+block[:1]
        return [(a+sum(y[i % 4::4])) % p for i, a in enumerate(y)]

    def full(x, rounds):
        for rc in rounds:
            assert len(rc) == 24
            x = external([pow(a+b, 5, p) for a, b in zip(x, rc)])
        return x

    empty = constants('PAIR_EMPTY_ROOTS_24')
    assert len(empty) == 21 and empty[0] == [0]*10
    for left, parent in zip(empty, empty[1:]):
        x = full(external(left+left+[0, 0, 0, tweak]), initial)
        for rc in inner:
            x[0] = pow(x[0]+rc, 5, p)
            total_x = sum(x)
            x = [(total_x+(-2 if i == 0 else 1 << (i-1))*a) % p
                 for i, a in enumerate(x)]
        assert full(x, final)[:10] == parent
    print("Poseidon2 domains and empty roots checked", len(empty))

    def array(name, src=source):
        return ast.literal_eval(re.search(r'const '+name+r': .*? = (\[.*?\]);', src)[1])

    # Compare every domain factor with its prescribed exponent.
    fast = (probe / 'fast_domain.rs').read_text()
    for table, size, step, start in [('TABLE_A', 11, 2**19, 128),
                                     ('TABLE_B', 10, 512, 0)]:
        vals = array(table, fast)
        assert len(vals) == 2**size
        for i, z in enumerate(vals):
            rev = int(format(i, f'0{size}b')[::-1], 2)
            assert power(generator, start+step*rev) == z
    # Each enabled endpoint has its own slot even before selecting a variant.
    data = [list(map(int, re.findall(r': (\d+)', line)))
            for line in source.splitlines() if 'CopyLink24 { tag:' in line]
    assert len(data) == links
    gl, gp = array('GL_OFFSETS'), array('GPL_OFFSETS')
    loc, ploc, pat = map(array, ('GL_LOCALS', 'GPL_LOCALS', 'GPL_PATS'))
    offs, blocks, tags = map(array, ('TAG_OFFSETS', 'TAG_BLOCKS', 'TAG_VALS'))
    masks = array('ACTIVE_ROW_MASKS_24')
    slots, expected, actual = set(), set(), []
    for i, row in enumerate(data):
        tag, wk, wl, u, us, up, ug, uh, v0, vs, vp, vg, vh = row
        assert tag == 0x44000000+i < p
        for pos, group, pattern, j, k in [(u, us, up, ug, uh), (v0, vs+2, vp, vg, vh)]:
            assert (pos, group) not in slots
            slots.add((pos, group))
            assert masks[pos//16] >> (pos%16) & 1
            assert gl[group] <= j < gl[group+1] and loc[j] == pos%16
            assert gp[group] <= k < gp[group+1] and ploc[k] == pos%16
            assert pat[k] == pattern
            expected.add((j, pos//16, tag))
        actual.append((wk, wl, u, up, v0, vp))
    assert expected == {(j, blocks[t], tags[t]) for j in range(len(loc))
                        for t in range(offs[j], offs[j+1])}
    assert len(expected) == len(tags) == 266
    assert {i for i, _ in slots} == {i for i in range(1024) if masks[i//16] >> (i%16) & 1}
    # Derive endpoint rows and patterns independently by block and role.
    spec = []

    def link(i, j, k=1, h=1, w=0, level=0):
        spec.append((w, level, i, k, j, h))

    for block in (1, 25, 27, 30):
        link(16*block+11, 16*(block+1), 0, 0, int(block == 27))
    link(11, 28)
    link(12, 412)
    link(28, 412, 5, 5)
    link(44, 428, 6, 6)
    for j, block in enumerate((2, 28, 31)):
        link(16*block+12, 1008+2*j, 10, 11, int(j == 1))
    link(1008, 1014, 11, 7)
    link(1010, 1014, 11, 8)
    link(1012, 1015, 11, 8)
    link(1014, 1015, 9, 7)
    link(64, 1017, 4, 3)
    link(913, 1017, 7, 12)
    link(507, 1018, 1, 3, 1)
    link(459, 540, 1, 1, 1)
    link(507, 540, 1, 1, 2)
    link(1018, 528, 3, 4)
    for i in range(20):
        base = 16*(34+i)
        link(base-5, base+12, 1, 1, 3, i)
        link(base-5, base, 1, 4, 4, i)
    prev = 43
    for i, block in enumerate([*range(4, 25), 54, 55, 56]):
        r = 913 + 4*i
        link(prev, r, 1, 2)
        link(r+1, 16*block+12)
        link(r+1, 16*block, 4, 4)
        prev = 16*block+11
    assert actual == spec
    print("Source hashes, domain factors, link and endpoint checks:",
          len(entries), 2048+1024, len(actual), len(slots))


def work_bound(w, multiplier, include_semantic=True):
    # With semantic assumptions impose the independent reduction budget t <= w.
    semantic = poseidon(w, min(w, 1)) if include_semantic else 0
    return min(R(1), w*total+graph(multiplier*w)+semantic)


def last_below_half(fn):
    lo, hi = 0, 2**140
    while hi-lo > 1:
        mid = (lo+hi)//2
        if fn(mid) < R(1, 2):
            lo = mid
        else:
            hi = mid
    assert fn(lo) < R(1, 2) <= fn(hi)
    return lo


for label, multiplier in (("SHA and submissions", v), ("including all reads", 1)):
    core = last_below_half(lambda w: work_bound(w, multiplier, False))
    limit = last_below_half(lambda w: work_bound(w, multiplier))
    assert limit <= core and f"{log2(limit):.6f}" == f"{log2(core):.6f}"
    print(label, "largest budgets below 1/2, core and combined", core, limit,
          f"log2 {log2(limit):.6f}")
for e in [64, 80, 96, 120]:
    report(f"submission envelope 2^{e}", work_bound(2**e, v))
    report(f"all reads 2^{e}", work_bound(2**e, 1))
print("ten-limb range birthday exponent", 5*log2(p))
print("proof verifier layout", 8+316+17+2*848, 16+8024+1800+40+240+32+240+2560+
      21*928+1001*32+480+21*20)

for multiplier in (1, v):
    w = 2**128
    def sensitivity(width):
        return w*total + graph(multiplier*w)*R(B, 2**width) + poseidon(w)
    first = next(width for width in range(256, 321) if sensitivity(width) < R(1, 2))
    assert sensitivity(first-1) >= R(1, 2)
    print("minimum graph width at fixed counts", multiplier, first,
          "byte rounded", 8*ceil_div(first, 8), "mass", float(sensitivity(first)))


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', help='also verify a reconstructed opt8 source tree')
    args = parser.parse_args()
    if args.source:
        check_source(args.source)
