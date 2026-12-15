"""Independent arithmetic for PROOF128.md."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re
import sys
from math import comb, isqrt, log2

p = 2**31 - 1
N, q = 2**21, 21
B = 1 << 256


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def show(label, *xs):
    print(label, *(f"{bits(min(x, 1)):.6f}" for x in xs))


def field():
    # A quintic is irreducible if X^(p^5) = X modulo it and X^p != X.
    assert all(p % j for j in range(2, isqrt(p) + 1)) and p**5 % 4 == 3

    def product(a, b):
        c = [0] * 9
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                c[i+j] += u*v
        for i in range(5, 9):
            c[i-5] += 6*c[i]
            c[i-4] += c[i]
        return [u % p for u in c[:5]]

    x = [0, 1, 0, 0, 0]
    y = x
    for i in range(5):
        z = [1, 0, 0, 0, 0]
        for _ in range(31):
            z = product(product(z, z), y)
        y = z
        assert (x == y) == (i == 4)
    carry = 0
    heights = []
    for j in range(5):
        acc = carry + (2**32-1)*sum(comb(i, j)*2**i for i in range(j, 8))
        heights.append(acc >> 31)
        carry = acc // p
    assert max(heights) < 2**15
    print("maximum high parts", heights)


def resultant_bound(n, d, t, degree):
    # Count X,Y monomials of weight < 10t, then allow Z-degree up to z.
    y, z = (10*t-1)//d, 10000*degree
    monomials = sum(10*t-d*j for j in range(y+1))
    equations = n*comb(11, 2)*(z+degree*y+1)
    surplus = monomials*(z+1)-equations
    assert 0 < y < p and surplus > 0
    e = 2*d-1
    exceptional = z + 2*y*z + n*(y*(e*z+degree)+z*e*y)
    print("Y, Z, surplus, resultant cap", y, z, surplus, exceptional)
    return exceptional


def bounds():
    t = isqrt(121 * 4*N * 1024 // 100) + 1
    assert 100*(t-1)**2 < 121*4*N*1024 <= 100*t*t
    lists, caps, thresholds = [], [], []
    for n, d, degree in [(4*N, 1024, 1), (N, 255, 3), (N//4, 63, 3)]:
        margin = t*t-n*d
        assert 0 < t < n and margin > 0
        size = n*(t-d)//margin
        m = 3
        while (m*t)**2 < (m+1)**2*n*d:
            m += 1
        h, rho, gamma = Q(2*m+1, 2), Q(d, n), Q(n-t, n)
        assert h*h/rho < p**2 and h*h*n*d <= (m*t)**2
        squared = (degree*(2*h**5*n/(3*rho) + h*(gamma*n+1)))**2 / rho
        cap = isqrt(int(squared))
        assert cap**2 <= squared < (cap+1)**2
        print("n d T margin L m K", n, d, t, margin, size, m, cap)
        assert resultant_bound(n, d, t, degree) < cap
        lists.append(size)
        caps.append(cap)
        thresholds.append(t)
        t = (t+3)//4
    L = lists[0]
    assert lists == [469, 460, 436] and thresholds == [101951, 25488, 6372]
    a = Q(-(-B//p**5), B)
    b, c = a*a, a/(1-p*a)
    assert B % p**5 >= p
    print("sampler quotient rounded up, remainder", a*B, B % p**5)
    show("F, G, OOD, subfield", a, b, c, p*a)
    show("OOD exhaustion, duplicate, scan exhaustion", 3*(p*a)**16, 3*c,
         comb(64, 44)*Q(q-1, N)**44)
    show("lifting and folds", (29*caps[0]+L+sum(caps[1:]))*b)
    single = 133*24 + (2*133+1) + (2*133-1)
    H = Q(comb(thresholds[1]-1, q), comb(N, q))
    rows = [
        L*(single*a)**2, 32*L*a, 10*L*a, 4*L*a, L*a, 10*27*L*a,
        comb(L, 2)*(1024*c)**3, (29*caps[0]+2*L)*b, 7*L*a,
        (caps[1]+6*L)*b, (caps[2]+6*L)*b, H, 2*(q-1)*a, a, 6*2*a
    ]
    R = sum(rows)
    show("rows in order", *rows)
    show("sum", R)
    assert max(rows) == H and R < Q(1, 2**133)
    return H, R


def counts():
    parents = [sum(min(q, 1 << max(0, level-unused)) for level in range(21))
               for unused in (0, 0, 2)]
    slots = [v+1-q for v in parents]
    # One absorption, a variable number of output blocks and one advance per row,
    # except for the scan, which advances once per block.
    blocks = [1]*27 + [48, 58, 1, 2, 2, 8, 1, 1] + [1]*6
    transcript = 2 + sum(2+x for x in blocks) + (8-1)
    reads = transcript + 3*q + sum(parents)
    print("parents, siblings, transcript, total", parents, slots, transcript, reads)
    assert reads == 1369 and slots == [347, 347, 307]
    sem = 64+28*5+20*(1+270+120)
    prefix = 16+sem+90*20+(1+12+64)*40+32
    wire = prefix+q*(512+160+160+96)+32*sum(slots)+6*80+q*20
    print("semantic, through final message, proof", sem, prefix, wire)
    assert wire == 65372
    return reads


def extraction():
    geom = 3*6+(2+1+6)*3
    ext = 4*29*2 + 2*(16+6) + 2*(64-1)
    k, width = 256, 256+4*27
    interp = k*(27*16+7*3+255) + k*width*(1+2*(k-1))
    permutations = 1+3*2+2+24+21
    perm = 9*(6*4*5+4*(5+6))+8*24*4+22*(4+23+2*24)
    check = permutations*perm + 10+3*22+20
    scan = geom+ext
    mixed = N*scan + interp + check
    base = N*(geom+ext*(4*(25+16+4+8)+10)) + interp + check
    edges = N*3*22*256
    reduction = base+edges+N*(63*66+546+2*194)+permutations
    print("scan, matrix cells/bytes, interpolation", geom, ext, k*width, k*width*4, interp)
    print("permutation, transfer, mixed, base, edges, reduction", perm, check, mixed,
          base, edges, reduction)
    assert mixed == 985435588 and base == 187300613572 and reduction < 2**38
    # Factor out failures common to all terms of the binomial tail.
    n, limit, good = 65536, k-1, 25488-(k-1)
    bad = N-good
    num = sum(comb(n, i)*good**i*bad**(limit-i) for i in range(limit+1))
    num *= bad**(n-limit)
    assert num << 260 < N**n
    draws = Q(k*N, good) + Q(N, 1 << 260)
    expected = draws*scan+interp+check
    print("fallback bits, expected ceilings", 21*n-log2(num), float(draws), float(expected))
    assert draws < 21277 and expected < 57519257
    r = 4*N*comb(6, 2)
    cols = sum(range(5*101951, 0, -1024))
    print("dense example rows, columns, cells, full elimination bound",
          r, cols, r*cols, r*cols*(2*r-1))


def campaign(H, R, reads):
    def J(s, w=256):
        return Q(s*(3*s+1), 2 << w)

    def pose(t):
        atom = Q(p**14, p**24-t)
        return ((9*comb(t, 2)+7*t)*atom,
                t*(Q(1, p**10-t)+Q(1, p**14-t)+atom))

    for queries in [0, 2**64, 2**80, 2**96, 2**120]:
        s = queries+reads
        terms = [queries*H+R, J(s), *pose(4096*s+2**38)]
        show(f"Q={queries}", *terms, sum(terms))
    for scale in [1, reads]:
        def envelope(work, semantic=True, width=256):
            return work*R + J(scale*work, width) + (sum(pose(work)) if semantic else 0)

        for exponent in [64, 80, 96, 120]:
            show(f"scale {scale} W=2^{exponent}", envelope(2**exponent))
        for semantic in [False, True]:
            lo, hi = 0, 2**128
            while hi-lo > 1:
                mid = (lo+hi)//2
                if 2*envelope(mid, semantic) < 1:
                    lo = mid
                else:
                    hi = mid
            assert 2*envelope(lo, semantic) < 1 <= 2*envelope(hi, semantic)
            w = next(i for i in range(256, 320) if 2*envelope(2**128, semantic, i) < 1)
            print("include Poseidon, last W, log2, width, aligned, extra bytes",
                  semantic, lo, log2(lo), w, 8*((w+7)//8), ((w+7)//8-32)*1004)


def array(src, name):
    body = src.split("const "+name+":", 1)[1].split("=", 1)[1].split(";", 1)[0]
    return [int(x, 0) for x in re.findall(r"0x[0-9a-f]+|(?<!M)\b[0-9]+", body)]


def geometry(src):
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c-b*d) % p, (a*d+b*c) % p

    g = (2, 1268011823)
    assert sum(i*i for i in g) % p == 1

    def power(e):
        acc = (1, 0)
        for digit in bin(e)[2:]:
            acc = mul(acc, acc)
            if digit == "1":
                acc = mul(acc, g)
        return acc

    assert power(2**30) == (p-1, 0)
    for name, length, shift, start in [("TABLE_A", 11, 19, 128), ("TABLE_B", 10, 9, 0)]:
        values = array(src, name)
        assert len(values) == 2 << length
        for j in range(1 << length):
            rev = int(format(j, f"0{length}b")[::-1], 2)
            assert tuple(values[2*j:2*j+2]) == power(start+(rev << shift))
    print("domain factors verified", 2048+1024)


def copies(src):
    # Expected (row, pattern) pairs, with variant or append-bit selectors.
    edges = []

    def edge(x, a, y, b, kind=0, level=0):
        edges.append((kind, level, x, a, y, b))

    for j in (1, 25, 27, 30):
        edge(16*j+11, 0, 16*j+16, 0, int(j == 27))
    edge(11, 1, 28, 1)
    edge(12, 1, 412, 1)
    edge(28, 5, 412, 5)
    edge(44, 6, 428, 6)
    for i, j in enumerate((44, 460, 508)):
        edge(j, 10, 1008+2*i, 11, int(i == 1))
    edge(1008, 11, 1014, 7)
    edge(1010, 11, 1014, 8)
    edge(1012, 11, 1015, 8)
    edge(1014, 9, 1015, 7)
    edge(64, 4, 1017, 3)
    edge(913, 7, 1017, 12)
    edge(507, 1, 1018, 3, 1)
    edge(459, 1, 540, 1, 1)
    edge(507, 1, 540, 1, 2)
    edge(1018, 3, 528, 4)
    for i in range(20):
        node = (34+i)*16
        edge(node-5, 1, node+12, 1, 3, i)
        edge(node-5, 1, node, 4, 4, i)
    prev = 43
    for i, block in enumerate([*range(4, 25), 54, 55, 56]):
        row = 913+4*i
        edge(prev, 1, row, 2)
        edge(row+1, 1, 16*block+12, 1)
        edge(row+1, 4, 16*block, 4)
        prev = 16*block+11
    fields = re.findall(r"CopyLink24 \{ tag: ([^}]+)", src)
    assert len(edges) == len(fields) == 133
    names = "GL_LOCALS GL_OFFSETS GPL_LOCALS GPL_OFFSETS GPL_PATS TAG_OFFSETS TAG_BLOCKS TAG_VALS"
    gl, go, pl, po, pat, off, blocks, tags = [array(src, name) for name in names.split()]
    occupied = set()
    for i, raw in enumerate(fields):
        tag, wk, wl, *ends = map(int, re.findall(r"\d+", raw))
        assert tag == 0x44000000+i
        assert (wk, wl, ends[0], ends[2], ends[5], ends[7]) == edges[i]
        for side in (0, 1):
            row, slot, pattern, a, b = ends[5*side:5*side+5]
            group = slot+2*side
            assert slot in (0, 1) and (row, group) not in occupied
            occupied.add((row, group))
            assert go[group] <= a < go[group+1] and po[group] <= b < po[group+1]
            assert gl[a] == pl[b] == row % 16 and pat[b] == pattern
            assert any((blocks[k], tags[k]) == (row//16, tag) for k in range(off[a], off[a+1]))
    active = set()
    for groups, local in [
        ([63], [0, 2, 4, 6, 7, 9, 10]), ([27, 30], [11]), ([26, 53, 56], [0, 12]),
        ([0, 1, 25], [11, 12]), ([2, *range(4, 25), 28, 31, *range(33, 53), 54, 55], [0, 11, 12]),
        (range(57, 63), [1, 2, 5, 6, 9, 10, 13, 14])
    ]:
        active.update(16*x+y for x in groups for y in local)
    assert {x for x, _ in occupied} == active and len(tags) == len(occupied)
    print("links, occupied slots, active rows", len(edges), len(occupied), len(active))


def poseidon(src):
    initial, final, inner, shifts, roots = [
        array(src, name) for name in ("EXTERNAL_INITIAL_24", "EXTERNAL_FINAL_24",
                                      "INTERNAL_24", "INTERNAL_SHIFTS_24", "PAIR_EMPTY_ROOTS_24")]
    # SHA-256 of the 214 constants as little-endian u32s from p3-mersenne-31 0.6.1.
    rc = b"".join(x.to_bytes(4, "little") for x in initial+final+inner)
    assert sha256(rc).hexdigest() == "685f5ef6bef59f6ef4016add44c48d798690f4bc3e991599275621d9d113e1f8"
    assert shifts == list(range(23))

    def external(s):
        m = [2, 3, 1, 1]
        a = [sum(m[(j-i) % 4]*s[i//4*4+j] for j in range(4)) for i in range(24)]
        return [(u+sum(a[i % 4::4])) % p for i, u in enumerate(a)]

    def permute(s):
        s = external(s)
        for constants in (initial, final):
            for i in range(0, 96, 24):
                s = external([pow(v+c, 5, p) for v, c in zip(s, constants[i:i+24])])
            if constants is initial:
                for c in inner:
                    s[0] = pow(s[0]+c, 5, p)
                    s = [(sum(s)+d*v) % p for d, v in zip([-2]+[2**j for j in shifts], s)]
        return s

    digest = [0]*10
    assert len(roots) == 210
    for i in range(21):
        assert digest == roots[10*i:10*i+10]
        if i < 20:
            digest = permute(digest*2+[0, 0, 0, 0x41531005])[:10]
    print("Poseidon2 constants and empty roots verified", len(rc)//4, len(roots)//10)


def source(root):
    manifest = Path(__file__).with_name("v2-record-sources.sha256").read_text().splitlines()
    assert len(manifest) == 30
    for line in manifest:
        digest, name = line.split()
        assert sha256((root/name).read_bytes()).hexdigest() == digest, name
    stmt = root/"crates/aspis-statement/src"
    geometry((root/"crates/aspis-r1-cost-probe/src/fast_domain.rs").read_text())
    copies((stmt/"pool_v1/f5w24_copy.rs").read_text())
    poseidon((stmt/"poseidon24.rs").read_text())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    field()
    campaign(*bounds(), counts())
    extraction()
    if len(sys.argv) == 2:
        source(Path(sys.argv[1]))
    elif len(sys.argv) > 2:
        raise SystemExit("usage: referee128.py [source]")
