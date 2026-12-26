"""Check the PIN-5 witness guards and draw inventory in a reconstructed tree."""
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
root = Path(sys.argv[1])
for path in (here.parent / "pin5/pin5-prover-sources.sha256", here / "sampler.sha256"):
    for row in path.read_text().splitlines():
        digest, name = row.split()
        assert sha256((root / name).read_bytes()).hexdigest() == digest, name

pool = root / "crates/aspis-statement/src/pool_v1"
probe = root / "crates/aspis-r1-cost-probe/src"
trace = (pool / "f5w24_trace.rs").read_text()
prover = (probe / "f5w24_prover.rs").read_text()
legacy = (pool / "pair_forest_hiding.rs").read_text()
copy = (pool / "f5w24_copy.rs").read_text()

for variant in ("transfer", "withdrawal"):
    start = trace.index(f"pub fn build_{variant}_trace_24(")
    before = trace[start:trace.index("let mut trace = Trace24::zero()", start)]
    assert re.search(r"\|\| change\.value == 0.*?\{\s*return Err\(\(\)\);\s*\}", before, re.S)
    print(variant, "zero change refused at line", trace.count("\n", 0, start + before.index("change.value == 0")) + 1)

def array(text, name):
    values = re.search(rf"const {name}: .*? = \[([^\]]+)\]", text, re.S)[1]
    return [int(t) for t in values.split(",") if t.strip()]

threshold = array(trace, "B63_FREE")
mask = array(copy, "ACTIVE_ROW_MASKS_24")
tau = array((probe / "transport.rs").read_text(), "TAU")
assert tau == [3, 4, 2, 0, 1]
assert "const MAX_ATTEMPTS: u8 = 8;" in prover
assert 'b"UNPROVED:V2:F5W24:RETRY", master_seed, &[attempt]' in prover
assert 'b"UNPROVED:V2:F5W24:LEAF-SALTS", nonce, ctx_bytes, &[tag]' in prover
assert "hash.digest(&[seed, &(u as u32).to_le_bytes()])" in prover
assert 'b"UNPROVED:V2:F5W24:TRACE-NOISE", seed, &counter.to_le_bytes()' in trace
assert "hash.digest(&[col_seed, &row_le, &[1u8]])" in prover
assert "FOREST_COPY_ACTIVE_ROWS_V1: usize = 214;" in legacy
assert "FOREST_RELATION_FREE_MASK_CELLS_V1: usize = 3_773;" in legacy
reserve = 3773 + 10 * 1024 + 4 * 1024 + 4 * (1024 - 214 - 1)
assert reserve == 21345

def free(row, col):
    b, i = divmod(row, 16)
    if col >= 24:
        return b >= 57 or not 2 <= i <= 5
    if b < 57:
        return i >= 13
    if b < 63:
        return col >= (0, 11, 20, 0)[i % 4]
    return col >= threshold[i]

def s2(j):
    return sum((j >> (2*d) & 3) << (2*tau[d]) for d in range(5))

def inactive(j):
    r = s2(j)
    return mask[r // 16] & (1 << (r % 16)) == 0

sites = [(c, r) for c in range(27) for r in range(1023) if free(r, c)]
rows = [j for j in range(1024) if inactive(j)]
selected = [j for j in range(1024) if (64 <= j < 320 or j >= 960) and j % 16 < 14]
assert len(sites) == 8246 and len(rows) == 811 and len(selected) == 280
assert all(s2(s2(j)) == j for j in range(1024))
assert max(map(s2, rows)) == 1023 and min(set(rows) - set(selected)) == 0
assert len({(c, s2(j)) for c in range(3) for j in (rows if c < 2 else range(1024))}) == 2646
print("legacy", reserve, "trace", len(sites), "F rows", 3*1024, "inactive", len(rows))
print("D balance row", s2(0), "helper balance row", s2(1023))
print("trace sites SHA-256", sha256("".join(f"{c} {r}\n" for c, r in sites).encode()).hexdigest())
