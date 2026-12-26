"""Evaluate the scan-ordered model on the public V2-PIN-1 withdrawal.

The input is the public statement, the two verifier claims and the proof.
Only the SHA-256 of the measured sequence is needed for comparison.
"""
import ast
import re
import struct
import sys
from dataclasses import dataclass
from hashlib import sha256
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from p11_entries import P, Quintic as F, Pair, inactive, indices, line, row

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@dataclass(frozen=True)
class G:
    lo: F
    hi: F = F(0)

    def __add__(self, b):
        if isinstance(b, G):
            return G(self.lo + b.lo, self.hi + b.hi)
        return G(self.lo + b, self.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + b * -1

    def __mul__(self, b):
        if isinstance(b, G):
            return G(self.lo*b.lo - self.hi*b.hi, self.lo*b.hi + self.hi*b.lo)
        return G(self.lo*b, self.hi*b)

    __rmul__ = __mul__


def le(x):
    return int.from_bytes(x, 'little')


def words(data):
    out = list(struct.unpack(f'<{len(data)//4}I', data))
    assert all(i < P for i in out)
    return out


def fields(data):
    assert len(data) % 20 == 0
    return [F(words(data[i:i+20])) for i in range(0, len(data), 20)]


def pairs(xs):
    assert len(xs) % 2 == 0
    return [G(a, b) for a, b in zip(xs[::2], xs[1::2])]


def digest(x):
    return sha256(x).digest()


def poly(coeff, x):
    y = coeff[-1]
    for a in reversed(coeff[:-1]):
        y = y*x + a
    return y


def restore(raw, prior, point):
    return poly([raw[0], prior - sum(raw) - raw[0], *raw[1:]], point)


def selectors(x):
    out = [F(1)]
    for v in x:
        out = [z for a in out for z in (a*(1-v), a*v)]
    return out


def parameters(name):
    src = (ROOT / 'lean436/P6/Parameters.lean').read_text()
    data = src.split('def ' + name + ' :', 1)[1].split(':=', 1)[1].split('\n\n', 1)[0]
    return ast.literal_eval(data.strip().replace('⟨', '(').replace('⟩', ')'))


def transcript(pub, x, claims):
    assert len(x) == 65372 and x[:16] == b'ASPIS5BG\x02' + bytes(7)
    assert len(pub) == 2037 and len(claims) == 80
    header = b'UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21\0\xf5\x07\0\0'
    keys = []
    frames = {}
    body, draw = {}, {}

    def ask(data):
        keys.append(data)
        return digest(data)

    state = ask(header + pub + x[16:48])
    cursor = 48
    offsets = {30: (8040, 1800), 31: (9840, 40), 32: (9880, 240),
               33: (10120, 272), 34: (10392, 2560), 35: (0, 0)}
    for r in [*range(28), *range(30, 36), *range(49, 56)]:
        tag = b''
        if r <= 27:
            code, n = (1, 32) if r == 4 else (0, 0) if r < 16 else (
                (2, 20) if r == 16 else (2, 540) if r < 27 else (3, 2400))
            tag = bytes([code])
            assert x[cursor:cursor+5] == tag + struct.pack('<I', n)
            off = cursor + 5
            cursor = off+n
        elif r >= 49:
            off, n = 64472 + 80*(r-50), 80
        else:
            off, n = offsets[r]
        part = claims if r == 49 else x[off:off+n]
        assert len(part) == n
        if r != 4:
            words(part[32:] if r == 33 else part)
        body[r] = part
        frames[len(keys)] = r
        d = ask(state + bytes([0, 160+r]) + tag + struct.pack('<I', n) + part)

        def coin(*suffix):
            v = le(ask(d + bytes([1, *suffix])))
            return F(v // P**i % P for i in range(5))

        if r == 27:
            draw[r] = [coin(j, 0) for j in range(3)]
            assert all(any(v[1:]) for v in draw[r]) and len(set(draw[r])) == 3
            state = ask(b'UNPROVED:V2:F5G:PRIVATE-SALTED:P3\x02' + ask(d + bytes([2, 0, 0, 0])))
            continue
        if r == 34:
            queries, residues = [], []
            for block in range(8):
                data = ask(d + b'\x01')
                d = ask(d + b'\x02')
                block_words = struct.unpack('<8I', data)
                residues.extend(v % 2**21 for v in block_words)
                for i, raw in enumerate(block_words):
                    if len(queries) == 21:
                        break
                    u = raw % 2**21
                    if u not in queries:
                        queries.append(u)
                else:
                    continue
                break
            assert block == 2 and len(queries) == 21 and i == 5
            assert [len(set(residues[:j])) for j in (7, 15, 23)] == [7, 15, 23]
            assert queries == residues[:21]
            state = d
            continue
        if r == 30:
            draw[r] = [G(F(1))] + [G(coin(i, 0), coin(i, 1)) for i in range(1, 30)]
        elif r in (32, 33):
            draw[r] = G(coin(0), coin(1))
        else:
            draw[r] = coin()
        state = ask(d + b'\x02')
    assert cursor == 8040 and len(keys) == 190
    check_routes(keys, frames)
    return keys, body, draw, queries


def check_routes(keys, frames):
    # Reconstruct the producer chain and P5/Reserve.locate for this trace.
    # Every suffix accepted by P5/Grammar.position begins with 1.
    producers, slots, chain = {}, set(), []
    for i, k in enumerate(keys):
        if 33 <= len(k) <= 35 and k[32] == 1:
            j, scan = producers[k[:32]], 0
            while keys[j][32:] == b'\x02':
                j, scan = producers[keys[j][:32]], scan+1
            r, args = frames[j], k[33:]
            assert scan < 8 and (not scan or r == 34)
            stage, col, offset = r, 0, 0
            if r == 34:
                offset = scan
            elif r == 27:
                col, offset = args
                assert col < 3 and offset == 0
            elif r == 30:
                a, b = args
                assert 1 <= a < 30 and b < 2
                col = 2*(a-1)+b
            elif r in (32, 33):
                col, = args
                assert col < 2
            else:
                assert not args
                for first, last in [(0, 3), (5, 14), (17, 26), (50, 55)]:
                    if first <= r <= last:
                        stage, col = first, r-first
                        if first in (0, 5):
                            for row_no in range(r, first, -1):
                                advance = keys[producers[keys[j][:32]]]
                                assert advance[32:] == b'\x02'
                                j = producers[advance[:32]]
                                assert frames[j] == row_no-1
                            if first == 0:
                                j = producers[keys[j][:32]]
                                assert j == 0
            slot = (j, stage, col, offset)
            assert slot not in slots
            slots.add(slot)
        else:
            if i:
                previous = k[34:] if k.startswith(b'UNPROVED:V2:') else k[:32]
                assert producers[previous] == chain[-1]
            chain.append(i)
            producers[digest(k)] = i
    assert len(slots) == 104 and len(chain) == 86
    assert [frames[j] for j in chain if j in frames] == [*range(28), *range(30, 36), *range(49, 56)]
    print('86 state producers and 104 distinct coin reservations passed')


def double(x):
    return (2*x*x - 1) % P


def circle(u):
    return Pair((2, 1268011823)) ** (128 + 512*int(f'{u:021b}'[::-1], 2))


def openings(x, queries, keys):
    trees = [{}, {}, {}]
    hints = []
    for i, u in enumerate(queries):
        b = x[12952+928*i:12952+928*(i+1)]
        words(b[:672])
        words(b[736:896])
        leaves = [b'\x10q'+b[:512]+b[672:704], b'\x10\xf1'+b[512:672]+b[704:736],
                  b'\x10r'+b[736:928]]
        for tree, pos, leaf in zip(trees, (u, u, u//4), leaves):
            assert tree.setdefault(pos, leaf) == leaf
        a, c = circle(u)
        lx, ly = (double(circle(u//4*4+j)[0]) for j in (0, 3))
        hints.append(words(x[64952+20*i:64972+20*i]))
        assert all(d*v % P == 1 for d, v in zip((a, c, lx, ly, double(lx)), hints[-1]))

    def merge(ids, positions):
        current = [{} for _ in ids]
        offsets = [32440, 43544, 54648]
        used = 0
        for u in sorted(positions):
            for table, j in zip(current, ids):
                k = trees[j][u]
                keys.append(k)
                table[u] = digest(k)
        for _ in range(21):
            parents = [{} for _ in ids]
            for i in sorted({v//2 for v in current[0]}):
                for v in (2*i, 2*i+1):
                    if v not in current[0]:
                        for table, j in zip(current, ids):
                            off = offsets[j] + used*32
                            table[v] = x[off:off+32]
                        used += 1
                for table, dst in zip(current, parents):
                    k = b'R\x02' + table[2*i] + table[2*i+1]
                    keys.append(k)
                    dst[i] = digest(k)
            current = parents
        for result, j in zip(current, ids):
            root = [16, 73, 10120][j]
            assert result == {0: x[root:root+32]}
            capacity = [347, 347, 307][j]
            assert used <= capacity and not any(x[offsets[j]+32*used:offsets[j]+32*capacity])
        return used

    assert merge([0, 1], queries) == 327
    assert merge([2], [u//4 for u in queries]) == 287
    return hints


def fixture():
    data = (HERE / 'withdrawal.bin').read_bytes()
    pub, claims, x = data[:2037], data[2037:2117], data[2117:]
    assert digest(x).hex() == 'f4725dc30cf8b86333ab82701fe196239e03fbe3a24309196832283a9ed4d923'
    keys, body, draw, queries = transcript(pub, x, claims)
    scan = (HERE / 'FixtureScan.lean').read_text()
    recorded_blocks = re.findall(r'\| [012] => some ([0-9]+)', scan)
    assert list(map(int, recorded_blocks)) == [le(digest(keys[i])) for i in (160, 162, 164)]
    assert queries == ast.literal_eval(scan.split('def residues', 1)[1].split(':=', 1)[1].split('def indices')[0].strip())
    hints = openings(x, queries, keys)
    assert len(keys) == len(set(keys)) == len(set(map(digest, keys))) == 1254
    assert sum(map(len, keys)) == 107775
    recorded = digest(''.join(k.hex()+'\n' for k in keys).encode()).hex()
    print('ordered request file SHA-256', recorded)
    assert recorded == 'b780a12c8619b831d1823ab155645c0e69052359821d4914116a9d6ab98fd314'
    producers = {digest(k): i for i, k in enumerate(keys)}
    assert all(producers.get(k[:32], -1) < i for i, k in enumerate(keys))
    print('queries in scan order', *queries)
    return pub, claims, x, body, draw, queries, hints


def dual(vec, alpha):
    return [poly([a, d, c, b], alpha)*pow(4, -1, P)
            for a, b, c, d in zip(vec[::4], vec[1::4], vec[2::4], vec[3::4])]


def multilinear(values, points):
    for r in points:
        values = [a + (b-a)*r for a, b in zip(values[::2], values[1::2])]
    assert len(values) == 1
    return values[0]


def weights(draw):
    x = [draw[j] for j in range(17, 27)]
    successor = [v + prod(x[i+1:])*(1-2*v) for i, v in enumerate(x)]
    flip = [1-v if i in (6, 7) else v for i, v in enumerate(x)]
    tables = list(map(selectors, (x, successor, flip)))
    ood = []
    for t in draw[27]:
        inv = (1+t*t)**(P**5-2)
        ood.append(((1-t*t)*inv, 2*t*inv))
    out = []
    for j in range(1024):
        mask = F(0)
        if j in indices:
            i, h = indices[j]
            mask = x[i]**h
        cols = [F(int(inactive(j))), *(table[row(j)] for table in tables), mask]
        cols.extend(line(a, j//2, 9)*(b if j%2 else 1) for a, b in ood)
        out.append(G(poly(cols, draw[31])))
    return dual(dual(out, draw[32]), draw[33])


def algebra(claims, x, body, draw, queries, hints):
    def batch(data):
        return sum(g*f for g, f in zip(draw[30], data, strict=True))

    answers = fields(body[27] + body[30])
    batched = [batch(answers[j:j+30]) for j in range(0, 210, 30)]
    start = poly(pairs(fields(body[31])) + batched, draw[31])
    q = pow(4, -1, P)
    for r in (32, 33):
        coeff = pairs(fields(body[r][-240:]))
        coeff.insert(4, start*q - coeff[0])
        assert (coeff[0] + coeff[4])*4 == start
        start = poly(coeff, draw[r])
    left, right, nodes = [], [], []
    for i, u in enumerate(queries):
        ix, iy, lx, ly, iz = hints[i]
        leaf = x[12952+928*i:12952+928*(i+1)]
        # The common dsM factor cancels in the scaled inverse.
        def fibre(k):
            raw = leaf[128*k:128*(k+1)]
            return batch(words(raw[:108]) + fields(leaf[512+40*k:552+40*k]) + fields(raw[108:]))
        a, b, c, d = map(fibre, range(4))
        mixed = poly([a+b+c+d, (a-b-c+d)*iy, (a+b-c-d)*ix,
                      (a-b+c-d)*ix*iy], draw[32])*q
        vs = pairs(fields(leaf[736:896]))
        left.append(mixed - vs[u%4])
        a, b, c, d = vs
        right.append(poly([a+b+c+d, (a-b)*lx+(d-c)*ly, (a+b-c-d)*iz,
                           ((a-b)*lx-(d-c)*ly)*iz], draw[33])*q)
        nodes.append(double(pow(iz, -1, P)))
    assert poly(left, draw[35]) == G(F(0))
    end, rhs = pairs(fields(claims))
    assert start == end
    assert poly(right, draw[35]) == rhs
    current = end + rhs*draw[49]
    for r in range(50, 56):
        current = restore(pairs(fields(body[r])), current, draw[r])
    pts = [draw[r] for r in range(50, 56)]
    final = multilinear(pairs(fields(body[34])), pts)
    wt = weights(draw)
    for j in range(64):
        query = poly([F(line(z, j, 6)) for z in nodes], draw[35])
        wt[j] += query*draw[49]
    assert current == final*multilinear(wt, pts)
    print('both fold claims, scan-ordered residual and final product passed')
    return [answers[i:i+30] for i in range(0, 120, 30)]


def pack(xs):
    return poly(xs, F([0, 1, 0, 0, 0]))


def poseidon(alpha, z, y, x):
    full, partial = parameters("fullConstants"), parameters("partialConstants")
    local = selectors(alpha[6:])
    block = sum(selectors(alpha[:6])[:57])

    def external(a):
        m = []
        for i in range(0, 24, 4):
            v = a[i:i+4]
            m.extend(sum(v) + v[k] + 2*v[(k+1)%4] for k in range(4))
        return [v + sum(m[i%4::4]) for i, v in enumerate(m)]

    def rounds(a, constants):
        for c in constants:
            a = external([(v+k)**5 for v, k in zip(a, c)])
        return a

    def internal(a, u, k):
        v = (u+k)**5
        s = v + sum(a[1:24])
        return [s-2*v] + [s + 2**(i-1)*a[i] for i in range(1, 24)]

    first = rounds(external([v + (x[i] if i < 14 else 0) for i, v in enumerate(z[:24])]), full[:2])
    second = rounds(z, [[sum(local[r]*full[j+d][i] for r, j in [(1, 2), (9, 4), (10, 6)])
                         for i in range(24)] for d in range(2)])
    four, two = z, z
    diff = []
    for d, u in enumerate([z[0], *z[24:27]]):
        k = sum(local[r+2]*partial[4*r+d] for r in range(4))
        four = internal(four, u, k)
        if d < 3:
            diff.append(z[24+d]-four[0])
    for d in range(2):
        k = sum(local[r+6]*partial[16+2*r+d] for r in range(3))
        two = internal(two, two[0], k)
    w = sum(local[2:6])
    cases = [(local[0], first), (local[1]+local[9]+local[10], second),
             (w, four), (sum(local[6:9]), two)]
    return [block*sum(k*(pack(y[i:i+4])-pack(a[i:i+4])) for k, a in cases)
            for i in range(0, 24, 4)] + [block*w*pack(diff)]


def payment(pub, sel, z, y, x):
    assert pub[:16] == b'ASF24V01ASP24WD1'
    assert all(any(pub[i:i+32]) for i in (16, 48, 176, 256))
    asset, amount, fee = [le(pub[i:i+4]) for i in (88, 172, 252)]
    assert (asset, amount, fee) == (77, 700, 37)
    assert pub[208:212] == pub[320:324] == bytes(4)
    assert pub[324] == pub[132] & 7 and pub[325:333] == pub[80:88]
    n = le(pub[341:349])
    assert le(pub[333:341]) == n == 5 and le(pub[1189:1197]) == n+1
    carry = next(j for j in range(20) if not n >> j & 1)
    empty = parameters("emptyRoots")

    def tree(start, count):
        words(pub[start:start+40])
        front = [words(pub[i:i+40]) for i in range(start+40, start+840, 40)]
        assert all(count >> j & 1 or v == empty[j] for j, v in enumerate(front))
        return front

    front, after = tree(349, n), tree(1197, n+1)
    for j in range(20):
        if j != carry:
            assert after[j] == (front[j] if j > carry and n >> j & 1 else empty[j])

    # Accumulate the nonzero rows of P6/Lanes before linear packing.
    acc = [F(0)]*96

    def add(r, start, values):
        for i, v in enumerate(values):
            acc[start+i] += sel[r]*v

    for b in range(57):
        node = 4 <= b < 25 or 33 <= b < 57
        fixed = b in (3, 27, 28, 29, 32)
        if node:
            add(16*b, 0, z[:10] + [0]*10 + z[20:23] + [z[23]-0x41531005])
        elif fixed or b in (0, 1, 25, 30):
            dom, length = (0, 0) if fixed else (1, 10) if b == 0 else (2, 20) if b == 25 else (3, 22)
            add(16*b, 0, z[:14] + [z[14]-(0x41530000+dom if dom else 0), z[15]-length] + z[16:24])
        k = 0 if fixed else 6 if b == 26 else 8 if b in (2, 31) else 10 if b == 0 or node else 14
        add(16*b+12, 24+k, z[k:24])
    bit = z[0]
    for r in (1017, 1018):
        add(r, 0, [bit*(bit-1), z[11]*z[1]-bit] + [(1-bit)*v for v in z[1:12]]
            + [z[12]*(1-bit) if r == 1017 else bit])
    for r in range(913, 1008, 4):
        add(r, 24, [bit*(bit-1)] + [(1-bit)*(y[i]-z[i+1]) for i in range(10)]
            + [bit*(y[i+10]-z[i+1]) for i in range(10)])

    def bits(v, total):
        return [a*a-a for a in v] + [total-sum(2**i*a for i, a in enumerate(v))]

    for r in (1008, 1010, 1012):
        add(r, 48, bits(z[:10]+y[:10]+x[:10], z[10]) + [y[10], x[10]])
    add(1014, 48, bits(z[3:19]+y[2:16], z[2]) + [0, 0, z[0]-z[1]-z[2], y[0]-y[1]-fee])

    def diff(r, start, values):
        add(r, 84, [z[start+i]-v for i, v in enumerate(values)])

    for b, offset in [(56, 92), (26, 132), (31, 212), (53, 1197)]:
        diff(16*b+11, 0, words(pub[offset:offset+40]))
    diff(16*(33+carry)+11, 0, after[carry])
    for j in range(20):
        r = 16*(34+j)
        if n >> j & 1:
            diff(r+12, 0, front[j])
        else:
            diff(r, 10, empty[j])
    add(44, 94, [z[7]-asset])
    add(508, 95, [z[7]-asset])
    add(1010, 95, [z[10]-amount])
    return [pack(acc[i:i+4]) for i in range(0, 96, 4)]


def helper(n, sel, active, z, gamma, beta, h):
    slots = [[beta, F(0)] for _ in range(4)]
    for i, (kind, level, src, dst) in enumerate(parameters("edges")):
        bit = n >> level & 1
        enabled = (True, False, True, not bit, bit)[kind]
        for side, (r, slot, start, width) in enumerate((src, dst)):
            entry = slots[side*2+slot]
            value = poly([F(0x44000000+i)] + [z[(start+j)%27] for j in range(width)], gamma)
            entry[0] -= sel[r]*value
            if enabled:
                entry[1] += sel[r]
    (u, a), (v, b), (w, c), (t, d) = slots
    pd, cd = u*v, w*t
    pn, cn = a*v+b*u, c*t+d*w
    return active*pd*cd*(pd*(h*cd+cn)-cd*pn)


def semantic(pub, body, draw, answers):
    z, y, x, mask = answers
    alpha = [draw[r] for r in range(17, 27)]
    sel = selectors(alpha)
    active = sum(sel[r] for r in range(1024) if not inactive(row(r)))
    lanes = poseidon(alpha, z, y, x) + payment(pub, sel, z, y, x)
    for i in range(2):
        lanes.append(helper(le(pub[341:349]), sel, active, z, draw[2*i], draw[2*i+1], z[27+i]))
    assert len(lanes) == 33
    eq = prod((1-draw[5+i])*(1-v)+draw[5+i]*v for i, v in enumerate(alpha))
    mu, eta = draw[15], draw[16]
    terminal = mask[29]+eta*(eq*poly(lanes, draw[4])+(mu+mu*mu*(1-active))*(z[27]+mu*mu*z[28]))
    current = fields(body[16])[0]
    for r in range(17, 27):
        current = restore(fields(body[r]), current, draw[r])
    assert current == terminal
    print('withdrawal validation and 33-lane semantic endpoint passed')


if __name__ == '__main__':
    pub, claims, x, body, draw, queries, hints = fixture()
    semantic(pub, body, draw, algebra(claims, x, body, draw, queries, hints))
