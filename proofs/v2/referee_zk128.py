#!/usr/bin/env python3
"""Independent arithmetic and rank checks for the binary 21-query prover.

Run without arguments for rational bounds. Supply --source for a reconstructed
tree. Run --ranks and --sampler only inside the capped build-host scope.
"""
import argparse
from array import array
from fractions import Fraction as Rat
from hashlib import sha256
from math import comb, log2, prod
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

P = 2**31 - 1
F = P**5
U = 2**256
N = 2**21
Q = 21
R = U % F
I = range(1024)
ROW = [sum(((j >> (2*k)) & 3) << (2*d) for k, d in enumerate((3, 4, 2, 0, 1))) for j in I]
START = [64 + 32*i for i in range(8)] + [960, 992]
MASK = {s + k + 2*(k//14): (i, k) for i, s in enumerate(START) for k in range(28)}


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def bounds():
    large = U // F + 1
    assert P <= R < F
    a = Rat(large, U)
    c = Rat(large, U - P*large)
    # Each circle monomial has weight at most 512 including y.
    circle = 2 * (1 + sum(2**i for i in range(9)))
    successor = sum(range(1, 11))
    w = 10 + successor + 10 + 27 + 3*circle
    v = 3*circle + successor + 7 + 2*3
    folded = 64*6 + 4*Q*3
    degrees = (5*w, w + folded + 14*v, w + 2*folded + 21*v)
    line = (4+8+12)*Q*(256-1)
    assert degrees == (15870, 47770, 70386) and line == 128520
    delta = (Rat(line, N-Q+1) + Rat(degrees[0], P)*(F*a)**10*(F*c)**3
             + sum(degrees[1:])*c + 2*a)
    retry = delta + 3*(P*a)**16 + comb(3, 2)*c
    scan = comb(64, 64-Q+1)*Rat(Q-1, N)**(64-Q+1)
    # Exact count of length-64 words with fewer than Q distinct indices.
    counts = [1] + [0]*(Q-1)
    for _ in range(64):
        counts = [0] + [j*counts[j] + (N-j+1)*counts[j-1] for j in range(1, Q)]
    exact_scan = Rat(sum(counts), N**64)
    assert exact_scan <= scan < Rat(1, 2**679)
    assert Rat(61291, 10**6) < delta < Rat(61292, 10**6)
    assert retry**8 < Rat(1992, 10**13)
    print(f"degrees {degrees}, line {line}, delta {float(delta):.17g}")
    print(f"eight rejections <= {float(retry**8):.12g}, scan bits {bits(scan):.6f} "
          f"(exact {bits(exact_scan):.6f})")
    legacy = 3773 + 10*1024 + 4*(1024+1024-214-1)
    blocks = 1 + 27*3 + (2+3*16) + 1 + (2+29*2) + 3 + 2*4 + 17 + 3 + 7*3
    sites = 8*(3*(3*N-1) + 2*(legacy+8250+3072) + blocks + 64)
    cap = 2**28
    assert sites == 151520064 < cap
    t0 = 8*(Rat(3, U) + Rat(legacy+8250, (P+1)**16))
    t1 = 8*3072*Rat(R, U)**2
    d = R*(Rat(large, U)-Rat(1, F))
    surviving = 1023 + 2*(1024-207-1)
    print(f"sites <= {sites}, R {R}, d bits {bits(d):.9f}, double reject bits {bits(t1):.9f}")
    print("reads        J         reduction       rejection   (-log2)")
    for power in (None, 64, 96, 112, 120, 128):
        reads = 0 if power is None else 2**power
        joint = Rat(cap**2 + 2*cap*(reads+1), U)
        common = joint + t0 + 8*(10*27+2)*a
        old, new = common + surviving*d, common + t1
        label = "0" if not reads else f"2^{power}"
        print(f"{label:6} {bits(joint):14.9f} {bits(old):15.9f} {bits(new):15.9f}")
        if power == 96:
            assert Rat(1, 2**131) < new < Rat(100013, 100000*2**131)
        if not reads:
            gap = 1-retry-scan-Rat(comb(255, Q), comb(N, Q))-2*(t0+joint)
            assert gap > Rat(9387, 10000)
            print(f"known seed gap lower bound {float(gap):.12f}")
    parents = [sum(min(Q, 2**i) for i in range(h)) + 21-h for h in (21, 21, 19)]
    slots = [n+1-Q for n in parents]
    semantic = 2*32 + 28*5 + (1+10*27+4*30)*20
    opening = 4*(27*4+20+2*20+40) + 3*32
    size = (16 + semantic + 90*20 + 40 + 2*6*40 + 32 + 64*40
            + Q*opening + sum(slots)*32 + 6*2*40 + Q*5*4)
    assert (slots, semantic, opening, size) == ([347, 347, 307], 8024, 928, 65372)
    print(f"parents {parents}, slots {slots}, proof bytes {size}")


def free(row, col):
    b, r = divmod(row, 16)
    if col >= 24:
        return b >= 57 or r not in range(2, 6)
    if b < 57:
        return r >= 13
    if b < 63:
        return col >= (0, 11, 20, 0)[r % 4]
    return col >= (11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0)[r]


def numbers(source, name):
    block = source.split("const " + name + ":", 1)[1].split("=", 1)[1].split("]", 1)[0]
    return [int(x, 0) for x in re.findall(r"0x[0-9a-f_]+|[0-9_]+", block)]


def sources(root):
    def manifest(kind):
        path = root / f"v2-{kind}-sources.sha256"
        return {name: h for h, name in map(str.split, path.read_text().splitlines())}

    record, fixed = manifest("record"), manifest("zkfix")
    pin = "aec14cfe0a0eb8e870996b64bc2f0adb92a32f588e11864c6b848dd263bf0892"
    assert sha256((root / "v2-zkfix-sources.sha256").read_bytes()).hexdigest() == pin
    for name, h in fixed.items():
        assert sha256((root / name).read_bytes()).hexdigest() == h, name
    shared = len(record.items() & fixed.items())
    print(f"hashes {len(fixed)}, identical record entries {shared}/{len(record)}")
    probe = root / "crates/aspis-r1-cost-probe/src"
    prover = (probe / "f5w24_prover.rs").read_text()
    limbs = numbers(prover, "UNIFORM_F_LIMIT_LE_U64")
    assert len(limbs) == 4 and sum(w << (64*i) for i, w in enumerate(limbs)) == U-R
    assert "hash.digest(&[col_seed, &row_le, &[1u8]])" in prover
    assert "try_sample_f_uniform(&block1).ok_or(Error::Semantic)" in prover
    assert "getrandom::fill(&mut master_seed).map_err(|_| Error::Entropy)?" in prover
    assert 'feature = "deterministic-test-seed", target_arch = "wasm32"' in (probe / "lib.rs").read_text()
    assert "crypto.getRandomValues(tmp.subarray" in (root / "speed_chrome_worker.js").read_text()
    # Check the coefficients of (2^32)^i = 2^i (p+1)^i in the digit extractor.
    core = (root / "crates/aspis-core/src/field/quintic.rs").read_text()
    sampler = core.split("pub fn ordinary_sample_f(", 1)[1].split("Quintic([", 1)[0]
    expressions = re.findall(r"let a = (.*?);", sampler)
    assert len(expressions) == 5
    for k, expr in enumerate(expressions):
        expected = ["carry"] if k else []
        for i in range(k, 8):
            factor = comb(i, k)*2**i
            expected.append((f"{factor} * " if factor > 1 else "") + f"x{i}")
        assert expr == " + ".join(expected)
    copy = (root / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs").read_text()
    widths = [(0, 24), (0, 10), (1, 10), (2, 10), (10, 10), (10, 4), (0, 6)]
    widths += [(i, 1) for i in (0, 1, 2, 6, 10, 12)]
    active = set()
    links = re.findall(r"CopyLink24 \{ tag: (.*?) \}", copy)
    assert len(links) == 133
    for link in links:
        fields = dict(re.findall(r"(\w+): (\d+)", link))
        for side in ("p", "c"):
            row = int(fields[side+"_row"])
            active.add(row)
            start, size = widths[int(fields[side+"_pat"])]
            assert all(not free(row, i) for i in range(start, start+size))
    assert len(active) == 207 and 1023 not in active
    assert sum(free(r, c) for r in range(1023) for c in range(27)) == 8250
    weights = (probe / "f5w24_weights.rs").read_text()
    groups = numbers(weights, "S2_INACTIVE_GROUPS")
    masks = numbers(weights, "S2_INACTIVE_MASKS")
    actual = numbers(copy, "ACTIVE_ROW_MASKS_24")
    inactive = [int(r not in active) for r in ROW]
    assert sorted(ROW) == list(I) and len(MASK) == 280 and all(inactive[j] for j in MASK)
    for j, r in enumerate(ROW):
        assert inactive[j] == (masks[groups[j//16]] >> (j%16)) & 1
        assert 1-inactive[j] == (actual[r//16] >> (r%16)) & 1
    print("threshold, digit coefficients, 266 endpoints, 8250 draws and balance masks agree")
    return inactive


def tensor(factors):
    values = [1]
    for x in factors:
        values += [x*v % P for v in values]
    return values


def doubles(x, n):
    for _ in range(n):
        yield x
        x = (2*x*x-1) % P


def endpoint_rows(i):
    x = [17+37*i+k*k for k in range(10)]
    carry = [prod(x[k+1:]) % P for k in range(10)]
    succ = [(b+c-2*b*c) % P for b, c in zip(x, carry)]
    flip = [1-b if k in (6, 7) else b for k, b in enumerate(x)]
    for point in (x, succ, flip):
        yield [prod(b if r & (512 >> k) else 1-b for k, b in enumerate(point)) % P
               for r in ROW]
    mask = [0]*1024
    for j, (k, power) in MASK.items():
        mask[j] = pow(x[k], power, P)
    yield mask
    for t in range(7+3*i, 10+3*i):
        inv = pow(1+t*t, -1, P)
        yield tensor([2*t*inv % P, *doubles((1-t*t)*inv % P, 9)])


def observations(inactive, lines):
    rows = [inactive, *endpoint_rows(0)]
    for line in lines:
        basis = tensor(doubles(line, 8))
        for t in range(4):
            row = [0]*1024
            row[t::4] = basis
            rows.append(row)
    assert len(rows) == 92
    return rows


# At the chosen inputs all G arithmetic reduces to pairs over M with Y^2 = -1.
def mul(u, v):
    x, y = u
    a, b = v
    return ((x*a-y*b) % P, (x*b+y*a) % P)


def powers(z):
    return [(1, 0), z, mul(z, z), mul(mul(z, z), z)]


def batch_columns(w, first, second):
    """Evaluate L on every unit vector, keeping the actual dual factors of 1/4."""
    a, b = powers(first), powers(second)
    quarter = pow(4, -1, P)
    dual = (0, 3, 2, 1)
    weights = [sum(43**i*r[j] for i, r in enumerate(w[:8])) % P for j in I]
    folded = []
    for i in range(0, 1024, 4):
        terms = [mul(a[dual[k]], (quarter*weights[i+k], 0)) for k in range(4)]
        folded.append(tuple(sum(c) % P for c in zip(*terms)))
    for j in I:
        block, offset = divmod(j, 16)
        s, t = divmod(offset, 4)
        v = [(0, 0)]*162
        v[block] = mul(a[t], b[s])
        for i in range(Q):
            # Multiples of four in the first line basis omit its two lowest bits.
            v[64+4*i+s] = mul(a[t], (w[8+4*i][16*block], 0))
        for k in range(4):
            v[148+t+dual[k]] = (quarter*weights[j-t+k] % P, 0)
            v[155+s+dual[k]] = mul(mul(a[t], folded[4*block+k]), (quarter, 0))
        yield v


def joint_groups(w, batch):
    def column(j, lane):
        g = [(1, 0), (0, 1), (5, 7)][lane]
        v = [0]*(3*len(w))
        v[lane*92:lane*92+92] = [r[j] for r in w]
        for z in batch[j]:
            v.extend(mul(z, g))
        return v

    spares = (column(j, k) for k in range(3) for j in I
              if (w[0][j] if k < 2 else j not in MASK))
    selected = (column(j, 2) for j in MASK)
    active = (column(j, k) for k in range(2) for j in I if not w[0][j])
    return spares, selected, active


# Incremental column echelon form. Each new pivot records a nonzero minor
# in insertion order. Products depend on ordering and row scaling.
ELIMINATE = r"""
use std::io::{self, Read};

const P: u64 = (1 << 31) - 1;
fn inverse(mut x: u64) -> u64 {
    let mut a = 1;
    let mut n = P-2;
    while n > 0 {
        if n & 1 != 0 { a = a*x % P; }
        x = x*x % P;
        n >>= 1;
    }
    a
}

fn main() {
    let mut args = std::env::args().skip(1).map(|s| s.parse::<usize>().unwrap());
    let n = args.next().unwrap();
    let mut input = io::stdin().lock();
    let mut buf = vec![0u8; n*4];
    let mut pivots = vec![Vec::<u64>::new(); n];
    let (mut rank, mut det) = (0, 1);
    for count in args {
        for _ in 0..count {
            input.read_exact(&mut buf).unwrap();
            let mut v: Vec<u64> = buf.chunks_exact(4)
                .map(|b| u32::from_ne_bytes(b.try_into().unwrap()) as u64).collect();
            for j in 0..n {
                let x = v[j];
                if x == 0 { continue; }
                if pivots[j].is_empty() {
                    det = det*x % P;
                    let scale = inverse(x);
                    for t in &mut v[j..] { *t = *t*scale % P; }
                    pivots[j] = v;
                    rank += 1;
                    break;
                }
                for (t, &u) in v[j..].iter_mut().zip(&pivots[j][j..]) {
                    *t = (*t + (P-x)*u) % P;
                }
            }
        }
        println!("{} {}", rank, det);
    }
    assert_eq!(input.read(&mut buf).unwrap(), 0);
}
"""


def ranks(inactive, binary):
    def measure(name, n, sizes, groups):
        data = array("I")
        assert data.itemsize == 4 and len(sizes) == len(groups)
        for count, columns in zip(sizes, groups):
            before = len(data)
            for v in columns:
                assert len(v) == n
                data.extend(v)
            assert len(data)-before == count*n
        run = subprocess.run([binary, str(n), *map(str, sizes)], input=data.tobytes(),
                             stdout=subprocess.PIPE, check=True)
        pairs = [tuple(map(int, line.split())) for line in run.stdout.splitlines()]
        print(name, "ranks and minor products", pairs)
        assert len(pairs) == len(sizes) and all(d for _, d in pairs)
        return [r for r, _ in pairs]

    lines = list(range(101, 101+Q))
    w = observations(inactive, lines)
    trace = w[8:] + [r for i in range(5) for r in endpoint_rows(i)]
    common = [j for j in I if ROW[j] != 1023 and all(free(ROW[j], c) for c in range(27))]
    assert len(common) == 221 and ROW[-1] == 1023
    base = ([(r[j]-inactive[j]*r[-1]) % P for r in trace] for j in common)
    assert measure("trace", 119, [221], [base]) == [119]

    def single(real):
        for j, v in enumerate(batch_columns(w, (23, 0 if real else 11), (31, 0 if real else 13))):
            prefix = [r[j] for r in w]
            if real and inactive[j]:
                assert all(y == 0 for x, y in v)
                yield prefix + [x for x, y in v]
            if not real and j not in MASK:
                yield prefix + [x for z in v for x in z]

    assert measure("helper", 254, [817], [single(True)]) == [209]
    assert measure("D spares", 416, [744], [single(False)]) == [319]
    for repeated in (False, True):
        # Opposite line nodes have identical second-line abscissae.
        if repeated:
            w = observations(inactive, lines[:-1]+[P-lines[0]])
        batch = list(batch_columns(w, (23, 11), (31, 13)))
        result = measure("shared folded leaf" if repeated else "joint", 600,
                         [2378, 280, 414], joint_groups(w, batch))
        if repeated:
            assert result[0] < 509 and result[0]+1 == result[1] == result[2]
        else:
            assert result == [509, 510, 510]


def sampler(root):
    """Run the reconstructed Rust functions with controlled 32-byte answers."""
    field = (root / "crates/aspis-core/src/field/quintic.rs").read_text()
    prover = (root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs").read_text()
    start = field.index("pub fn ordinary_sample_f(")
    rust = """
const P_U64: u64 = (1 << 31) - 1;
#[derive(Debug)]
pub struct Quintic([u32;5]);
type F = Quintic;
#[derive(Debug)]
pub enum Error { Semantic }
pub trait Digest32 { fn digest(&self, parts: &[&[u8]]) -> [u8;32]; }
""" + field[start:field.index("\n}", start)+2]
    rust += prover[prover.index("pub const UNIFORM_F_LIMIT_LE_U64:"):prover.index("fn derive_f5_column")]
    rust += r"""
struct Mock<'a>(&'a std::cell::Cell<usize>, &'a [u8]);
impl Digest32 for Mock<'_> {
    fn digest(&self, parts: &[&[u8]]) -> [u8;32] {
        let n = self.0.get();
        assert!(n <= 1);
        let mut expected = vec![93u8;32];
        expected.extend([0x56, 0x03, 0, 0]);
        if n == 1 { expected.push(1); }
        assert_eq!(parts.concat(), expected);
        self.0.set(n+1);
        self.1[n*32..n*32+32].try_into().unwrap()
    }
}
fn main() {
    use std::io::Read;
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    for pair in input.chunks_exact(64) {
        let calls = std::cell::Cell::new(0);
        let result = sample_f_uniform_row(Mock(&calls, pair), &[93;32], 854);
        match result {
            Ok(v) => println!("{} {:?}", calls.get(), v.0),
            Err(Error::Semantic) => println!("{} Semantic", calls.get()),
        }
    }
}
"""
    limit = U-R
    cases = [(limit, limit), (U-1, U-1)]
    values = [0, 1, F-1, F, limit-F, limit-1, limit, limit+1, U-1]
    for k in (64, 128, 192):
        edge = (limit >> k) << k
        values.extend([edge-1, edge, min(U-1, edge+2**k-1)])
    values.extend(int.from_bytes(sha256(i.to_bytes(4, "little")).digest(), "little")
                  for i in range(1024))
    cases.extend((x, 1) for x in values)
    cases.extend((limit, x) for x in values)
    data = b"".join(x.to_bytes(32, "little") for pair in cases for x in pair)
    with TemporaryDirectory(dir=".") as folder:
        binary = Path(folder).resolve() / "sample"
        compile_rust(binary, rust)
        results = subprocess.check_output([binary], input=data).decode().splitlines()
    assert len(results) == len(cases)
    for (x, y), result in zip(cases, results):
        value = x if x < limit else y
        answer = str([(value // P**j) % P for j in range(5)]) if value < limit else "Semantic"
        assert result == f"{1 if x < limit else 2} {answer}", (x, y, result)
    print(f"Rust sampler and hash inputs agree on {len(cases)} pairs")


def worker(root):
    """Exercise the actual worker and its import with a stand-in wasm instance."""
    js = r"""
const assert = require("node:assert/strict");
const vm = require("node:vm");
const messages = [];
const memory = {buffer: new SharedArrayBuffer(64)};
let get, tmp, calls = 0;
class Instance {
    constructor(module, {env}) {
        get = env.host_getrandom;
        this.exports = {self_test: () => 1, set_threads: () => {},
            prove_withdrawal: () => get(16, 32), shutdown_pool: () => {}};
    }
}
const ctx = {self: {postMessage: m => messages.push(m)}, WebAssembly: {Instance},
    crypto: {getRandomValues: v => {tmp = v; v.fill(++calls);}}, performance};
vm.runInNewContext(require("node:fs").readFileSync(0, "utf8"), ctx);
(async () => {
    await ctx.self.onmessage({data: {role: "coord_init", memory, threads: 1}});
    for (let i = 1; i <= 2; ++i) {
        assert.equal(get(16, 32), 0);
        assert.ok(new Uint8Array(memory.buffer, 16, 32).every(x => x === i));
        assert.ok(tmp.every(x => x === 0));
    }
    ctx.crypto = undefined;
    assert.equal(get(16, 32), -1);
    ctx.crypto = {getRandomValues: () => {throw Error("forced entropy exception")}};
    await ctx.self.onmessage({data: {role: "coord_run"}});
    assert.match(messages.at(-1).error, /forced entropy exception/);
    console.log("worker copied two fills, wiped temporaries, returned -1 on absence and posted a thrown exception");
})().catch(e => {console.error(e); process.exitCode = 1;});
"""
    subprocess.run(["node", "-e", js], input=(root / "speed_chrome_worker.js").read_bytes(), check=True)


def compile_rust(binary, rust):
    subprocess.run(["rustc", "+1.94.1", "--edition=2021", "-O",
                    "-C", "overflow-checks=yes", "-C", "codegen-units=1",
                    "-o", binary, "-"], input=rust.encode(), check=True)


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--ranks", action="store_true")
    parser.add_argument("--sampler", action="store_true")
    parser.add_argument("--worker", action="store_true")
    args = parser.parse_args()
    if (args.ranks or args.sampler or args.worker) and not args.source:
        parser.error("implementation checks require --source")
    bounds()
    if args.source:
        inactive = sources(args.source)
        if args.worker:
            worker(args.source)
        if args.sampler:
            sampler(args.source)
        if args.ranks:
            with TemporaryDirectory(dir=".") as folder:
                binary = Path(folder).resolve() / "eliminate"
                compile_rust(binary, ELIMINATE)
                ranks(inactive, binary)


if __name__ == "__main__":
    main()
