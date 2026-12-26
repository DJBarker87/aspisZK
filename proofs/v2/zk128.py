#!/usr/bin/env python3
"""Exact privacy accounting for the binary 21-query design. See ZK128.md."""
import argparse
import ast
import hashlib
import re
import struct
import subprocess
import tempfile
from fractions import Fraction as Rat
from math import comb, log2
from pathlib import Path

P = 2**31 - 1
F = P**5
U = 2**256
N, QRY = 2**21, 21
HERE = Path(__file__).resolve().parent
ACTIVE = [6144, 6144, 6145, 0] + [6145]*21 + [
    6144, 4097, 2048, 6145, 0, 2048, 6145, 0] + [6145]*20 + [
    4097, 6145, 6145, 4097] + [26214]*6 + [1749]
B63 = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0]
J = range(1024)


def row(j):
    return sum(((j >> (2*d)) & 3) << (2*t) for d, t in enumerate([3, 4, 2, 0, 1]))


def free(r, col):
    b, i = divmod(r, 16)
    if col >= 24:
        return b >= 57 or i not in range(2, 6)
    if b < 57:
        return i >= 13
    if b < 63:
        return col >= [0, 11, 20, 0][i % 4]
    return col >= B63[i]


def selected(j):
    return (64 <= j < 320 or j >= 960) and j % 16 < 14


I = [1 - (ACTIVE[row(j)//16] >> (row(j) % 16) & 1) for j in J]
S = [j for j in J if not selected(j)]
H = [j for j in J if I[j]]
B = [j for j in J if free(row(j), 0) and j != 1023]


def layout():
    assert len(ACTIVE) == 64 and sorted(map(row, J)) == list(J)
    assert len(S) == 744 and len(H) == 817 and I[1023]
    assert all(I[j] for j in J if selected(j))
    assert all(free(row(j), c) for c in range(27) for j in B+[1023])
    draws = sum(free(r, c) for r in range(1023) for c in range(27))
    print('base common, base draws, D balance row', len(B), draws, row(next(j for j in S if I[j])))
    return draws


# The matrix entries are small specialisations of polynomials. Only the
# optimised Rust helper performs finite-field elimination.
ELIM = r"""
use std::io::{self, Read};
const P: u64 = (1 << 31) - 1;
fn pow(mut a: u64, mut n: u64) -> u64 {
    let mut x = 1;
    while n > 0 {
        if n & 1 == 1 { x = x * a % P; }
        a = a * a % P;
        n >>= 1;
    }
    x
}
fn main() {
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes).unwrap();
    let mut words = bytes.chunks_exact(4).map(|w| u32::from_le_bytes(w.try_into().unwrap()) as u64);
    let m = words.next().unwrap() as usize;
    let n = words.next().unwrap() as usize;
    let mut a: Vec<_> = words.collect();
    assert!(a.len() == m*n && a.iter().all(|&x| x < P));
    let mut r = 0;
    let mut product = 1;
    for j in 0..n {
        let Some(i) = (r..m).find(|&i| a[i*n+j] != 0) else {continue};
        for k in 0..n { a.swap(i*n+k, r*n+k); }
        let pivot = a[r*n+j];
        product = product * pivot % P;
        let inv = pow(pivot, P-2);
        let (head, rest) = a.split_at_mut((r+1)*n);
        let top = &mut head[r*n..];
        for x in &mut top[j..] { *x = *x * inv % P; }
        for row in rest.chunks_exact_mut(n) {
            let f = row[j];
            if f == 0 { continue; }
            for k in j..n { row[k] = (row[k] + (P-f)*top[k]) % P; }
        }
        r += 1;
    }
    println!("{r} {product}");
}
"""


def basis(x, bits):
    v = [1]
    for _ in range(bits):
        v += [u*x % P for u in v]
        x = (2*x*x-1) % P
    return v


def weights(i):
    # Each conjugate in the trace minor is an independent formal variable.
    x = [17 + 37*i + k*k for k in range(10)]
    succ, carry = x.copy(), 1
    for k in reversed(range(10)):
        succ[k] = (x[k] + carry - 2*x[k]*carry) % P
        carry = carry*x[k] % P
    flip = x.copy()
    for k in (6, 7):
        flip[k] = 1-x[k]
    for point in (x, succ, flip):
        v = [1]
        for t in reversed(point):
            v = [z*(1-t) % P for z in v] + [z*t % P for z in v]
        yield [v[row(j)] for j in J]
    mask = [0]*1024
    for k, t in enumerate(x):
        start = (64 if k < 8 else 704) + 32*k
        for h in range(28):
            mask[start+h+2*(h//14)] = pow(t, h, P)
    assert all(bool(mask[j]) == selected(j) for j in J)
    yield mask
    for t in range(7+3*i, 10+3*i):
        inv = pow(t*t+1, -1, P)
        a, b = (1-t*t)*inv % P, 2*t*inv % P
        yield [z for v in basis(a, 9) for z in (v, v*b % P)]


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d) % P, (a*d+b*c) % P


def powers(x):
    return [(1, 0), x, mul(x, x), mul(mul(x, x), x)]


def fold_rows(raw, nodes, alpha, beta):
    a, b = powers(alpha), powers(beta)
    for block in range(64):
        v = [(0, 0)]*1024
        for s in range(16):
            v[16*block+s] = mul(a[s % 4], b[s//4])
        yield v
    for node in nodes:
        for s in range(4):
            v = [(0, 0)]*1024
            for k in range(64):
                for t in range(4):
                    v[16*k+4*s+t] = mul(a[t], (node[4*k], 0))
            yield v
    w = [sum(pow(43, k, P)*r[j] for k, r in enumerate(raw)) % P for j in J]
    # Omit the common invertible 1/4 factors in each dual contraction.
    dual = [tuple(sum(w[4*i+t]*a[-t % 4][h] for t in range(4)) % P
                  for h in range(2)) for i in range(256)]
    for r in range(7):
        v, u = [(0, 0)]*1024, [(0, 0)]*1024
        for j in J:
            i, t = divmod(j, 4)
            if 0 <= r-t < 4:
                v[j] = (w[4*i+(t-r) % 4], 0)
            if 0 <= r-i % 4 < 4:
                u[j] = mul(a[t], dual[4*(i//4)+(i-r) % 4])
        yield v
        yield u


PINS = {
    'trace': (119, 186465390, '8d5a2ad3e6bce3a924b4d49fef4a3df34703745776e17ebe86d2479309efbeb0'),
    'helper': (209, 531141074, '7e3cf62ca7e8dca6b909597141398a52591973116fc4e6d66009a99094fe7bc0'),
    'D': (319, 1778379911, '28a6f8448749f810fe0661278128c038e9f187f1f6864f0f1c5452b7cf94cac6'),
}


def minors():
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        exe = Path(d)/'rank'
        subprocess.run(['rustc', '--edition=2021', '-O', '-C', 'overflow-checks=yes',
                        '-o', str(exe), '-'], input=ELIM.encode(), check=True)

        def check(label, rows, cols):
            buf = bytearray(struct.pack('<II', len(rows), len(cols)))
            pack = struct.Struct('<%dI' % len(cols)).pack
            for r in rows:
                buf.extend(pack(*(r[j] for j in cols)))
            result = subprocess.check_output([str(exe)], input=buf)
            data = (*map(int, result.split()), hashlib.sha256(buf).hexdigest())
            assert data == PINS[label], (label, data)
            print(label, len(rows), len(cols), *data)

        nodes = [basis(101+i, 8) for i in range(QRY)]
        leaves = [[node[j//4] if j % 4 == s else 0 for j in J]
                  for node in nodes for s in range(4)]
        trace = [r for i in range(5) for r in weights(i)] + leaves
        check('trace', [[(r[j]-I[j]*r[-1]) % P for j in J] for r in trace], B)
        raw = [I, *weights(0)]
        indiv = raw+leaves
        real = list(fold_rows(raw, nodes, (23, 0), (31, 0)))
        check('helper', indiv+[[x for x, y in r] for r in real], H)
        both = list(fold_rows(raw, nodes, (23, 11), (31, 13)))
        check('D', indiv+[[x[h] for x in r] for r in both for h in (0, 1)], S)


a = Rat((U+F-1)//F, U)
c = a/(1-P*a)


def rank_bound():
    indiv = 8 + 4*QRY
    folded = 64 + 4*QRY + 14
    links = 2*QRY
    hmax = indiv + folded - links - 3
    dmax = indiv + 2*folded - 7 - 2*links - 5
    joint = 3*indiv + 2*folded - 2*links - 6
    assert (hmax, dmax, joint) == (209, 320, 510)
    assert (PINS['helper'][0], PINS['D'][0]) == (hmax, dmax-1)
    assert 2*hmax+indiv-1 == joint-1
    assert PINS['trace'][0] == 7*5+4*QRY
    # After clearing the three OOD denominators in a fold row.
    wdeg = 10+55+10+27+3*1024
    fdeg = 3*1024+55+7+6
    trace = 5*wdeg
    helper = wdeg+64*6+4*QRY*3+14*fdeg
    mask = wdeg+128*6+8*QRY*3+21*fdeg
    line = (4+8+12)*QRY*255
    print('degrees (trace, helper, D, line)', trace, helper, mask, line)
    # Query variables last in the polynomial, sampled without replacement.
    trace_loss = Rat(trace, P)*(F*a)**10*(F*c)**3
    # All four F coordinates of the two folds have atom at most a.
    assert (trace, helper, mask, line) == (15870, 47770, 70386, 128520)
    loss = Rat(line, N-QRY+1) + trace_loss + (helper+mask)*c + 2*a
    redraw = 3*(P*a)**16 + 3*c
    scan = comb(64, 44)*Rat(20, N)**44
    print('minor union, retry cap^8, scan bits',
          float(loss), float((loss+redraw)**8), -log2(float(scan)))
    assert (loss+redraw)**8 < Rat(1992, 10**13) and scan < Rat(1, 2**679)
    return loss+redraw, scan


EXTRA = """f950ea9afa01500b9ff40c13f715eec4aaf088b38a50ed5f5a535858ef38be25  crates/aspis-prover/src/state_only_entropy.rs
5e8e1268ccb7ff574e0f882ac901d5010f7cec7ed31f04f35920e85ec77addd3  crates/aspis-prover/src/state_only_hiding.rs
6f9f030ea3add192358330f8012c81884a1f599e7dcd6b95ca837a5584ecd451  crates/aspis-core/src/state_only_private_merkle.rs
7d11e79f83fe7b8a620c63140bf2768fcd757a59f80d7002065927c734b91282  crates/aspis-core/src/state_only_hiding.rs
c051071e1c2312ea84cde57fd3df88a374aeb75b6b5d512de29bd0578d2923fb  crates/aspis-statement/src/pool_v1/f5_poseidon.rs
4f99965b5fdfd3fffcad2700a0b2ecb932a4e0eef6d10dfad8218716663f8c79  crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs
23e8a3b54e5f5e2152febcf94d88156467a2750a34ae5847a8d238849145bcd1  crates/aspis-r1-cost-probe/src/transport.rs
7f3a3dab32fd7c28f93e78b1757b15bcafc7c91b92e725f7284298b6950b2ed3  crates/aspis-r1-cost-probe/src/weights.rs
ad0f32108562607b9454ac911471a8bebe6306ce98c69eed742c8f8f3985c554  crates/aspis-core/src/r0/merkle.rs"""


def source_checks(root):
    manifest = (HERE/'v2-record-sources.sha256').read_bytes()
    assert hashlib.sha256(manifest).hexdigest() == '2c7f32bad8406b2073ceda12f262d4f497249695f0a9b19e9e76fe10dde3f299'
    entries = manifest.decode().splitlines()+EXTRA.splitlines()
    for line in entries:
        digest, name = line.split()
        assert hashlib.sha256((root/name).read_bytes()).hexdigest() == digest, name
    probe = root/'crates/aspis-r1-cost-probe/src'
    stmt = root/'crates/aspis-statement/src/pool_v1'
    copy = (stmt/'f5w24_copy.rs').read_text()
    weights_src = (probe/'f5w24_weights.rs').read_text()

    def array(text, name):
        return ast.literal_eval(re.search(r'const '+name+r': .*? = (\[.*?\]);', text, re.S)[1])

    assert array(copy, 'ACTIVE_ROW_MASKS_24') == ACTIVE
    assert array((stmt/'f5w24_trace.rs').read_text(), 'B63_FREE') == B63
    groups = array(weights_src, 'S2_INACTIVE_GROUPS')
    masks = array(weights_src, 'S2_INACTIVE_MASKS')
    assert [masks[groups[j//16]] >> (j % 16) & 1 for j in J] == I
    patterns = [(0, 24), (0, 10), (1, 10), (2, 10), (10, 10), (10, 4), (0, 6)]
    patterns += [(k, 1) for k in [0, 1, 2, 6, 10, 12]]
    endpoints = re.findall(r'[pc]_row: (\d+), [pc]_slot: \d+, [pc]_pat: (\d+)', copy)
    assert len(endpoints) == 266
    for r, pat in endpoints:
        start, size = patterns[int(pat)]
        assert all(not free(int(r), c0) for c0 in range(start, start+size))
    assert {int(r) for r, _ in endpoints} == {row(j) for j in J if not I[j]}
    entropy = (root/'crates/aspis-prover/src/state_only_entropy.rs').read_text()
    prover = (probe/'f5w24_prover.rs').read_text() + (stmt/'f5w24_trace.rs').read_text()
    legacy = (root/'crates/aspis-prover/src/state_only_hiding.rs').read_text()
    # Lengths of domain strings plus fixed-width fields following the tag.
    def domain_len(src, name):
        return len(re.search(r'const '+name+r': &\[u8\] =\s*b"([^"]+)"', src)[1])

    def tagged(suffix, width):
        tag = 'UNPROVED:V2:'+suffix
        assert 'b"'+tag+'"' in prover
        return len(tag)+width

    public = 8+316+1+8+8+2*(8+40*21)
    context = 1+32+32+8+8
    assert public == 2037 and context == 81
    assert tagged('F5W24:RETRY', 33) == 56
    assert [tagged('F5W24:fixture-'+x, 32+public+1) for x in
            ('leaf-seed', 'mask-nonce', 'field-entropy')] == [2105, 2106, 2109]
    assert tagged('F5W24:PRIVATE-ATTEMPT', public+1+context) == 2152
    assert [tagged(x, 32+context) for x in
            ('F5H:H1-PAD', 'F5H:H2-PAD', 'F5W24:MASK-D')] == [135, 135, 137]
    assert tagged('F5W24:LEAF-SALTS', 32+context+1) == 142
    assert tagged('F5W24:TRACE-NOISE', 32+8) == 69
    assert domain_len(entropy, 'LEAF_SALT_DOMAIN')+3*32+1+4 == 138
    assert domain_len(legacy, 'MASK_EXPAND_DOMAIN')+32+8 == 79
    assert domain_len(legacy, 'MASK_SEED_DOMAIN')+64+context == 182
    assert domain_len(entropy, 'POOL_V1_SOURCE_SEED_DOMAIN')+64+context == 184
    pool = sum(domain_len(entropy, 'POOL_V1_PRIVATE_'+k)
               for k in ('ATTEMPT_BINDING_DOMAIN', 'WIRE_DESCRIPTOR'))+32+context
    assert pool == 280
    print('checked hashes, copy endpoints', len(entries), len(endpoints))


def wire():
    sem = 32+28*5+32+20+10*27*20+120*20
    proofs = 16+sem+90*20+40+2*240+32+64*40
    leaf = 4*(27*4+20) + 4*2*20 + 4*40 + 3*32
    parents = [sum(min(QRY, 2**i) for i in range(h))+21-h for h in (21, 21, 19)]
    slots = [x+1-QRY for x in parents]
    assert slots == [347, 347, 307] and leaf == 928 and sem == 8024
    proofs += QRY*leaf + 32*sum(slots) + 6*80 + QRY*20
    calls = 1 + 27*3 + 50 + 1 + 60 + 3 + 8 + 17 + 3 + 7*3
    assert proofs == 65372 and calls == 245
    print('wire, transcript calls, parents', proofs, calls, parents)
    return calls


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def privacy(draws, retry, scan):
    assert draws == 8250 and U % F >= P
    live = 1023+2*(len(H)-1)
    rem = U % F
    bias = Rat(rem*(F-rem), F*U)
    assert U % P and live == 2655
    legacy = 3773+10*1024+4*(1024+1024-214-1)
    # Couple away a second consecutive all-rejected trace block. For the
    # optional exact sampler allow two blocks per row before charging failure.
    cap = 2**28
    calls = 8*(9*N-3 + 2*legacy + 2*draws + 2*3072 + wire() + 64)
    assert calls == 151520064 < cap
    tail = 8*(Rat(3, U) + Rat(legacy+draws, 2**496))
    redraw_tail = 8*3072*Rat(rem, U)**2
    rank = 8*272*a
    print('F remainder, live samples, legacy, calls', rem, live, legacy, calls)
    print('bits per draw, bias union, rank, tail, redraw tail',
          *(round(bits(t), 9) for t in (bias, live*bias, rank, tail, redraw_tail)))

    def oracle(q):
        return Rat(cap*cap+2*cap*(q+1), U)

    print('Q, oracle, current with fresh seed, exact sampler (bits)')
    for q in (0, 2**64, 2**96, 2**112, 2**120, 2**128):
        common = rank + tail + oracle(q)
        print(q, *(f'{bits(min(1, t)):.6f}' for t in
                   (oracle(q), common+live*bias, common+redraw_tail)))
    assert rank + tail + oracle(2**96) + redraw_tail < Rat(1, 2**128)
    # First-attempt distinguishing gap with known seed, testing all 21 leaves.
    match = Rat(comb(255, QRY), comb(N, QRY))
    gap = 1-retry-scan-match-2*(tail+oracle(0))
    print('public seed match bits, separating gap lower bound', bits(match), float(gap))
    assert gap > Rat(9387, 10000)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--minors', action='store_true', help='compile and run the optimised rank checks in a capped build scope')
    parser.add_argument('--source', type=Path, help='source directory reconstructed by prepare_v2_record.sh')
    args = parser.parse_args()
    if args.source:
        source_checks(args.source)
    privacy(layout(), *rank_bound())
    if args.minors:
        minors()
