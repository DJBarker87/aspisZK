"""Protocol-preserving overlay 4: skip g[0] = 1 multiplications in Prepared::from_point.

Replaces j = 0..29 with initialising each accumulator from column 0 (since
g[0] == E::ONE) and summing j = 1..29, eliminating four E::mul and two
E::mul_qm31 calls without increasing SBF register pressure. (DenseDot in this
function increased CU by +808 to +4,212 CU due to stack spills and was rejected.)
"""
from pathlib import Path

p = Path('crates/aspis-r1-cost-probe/src/verifier.rs')
s = p.read_text()

old = '''        let mut parts=[E::ZERO;7];
        parts[0]=v.inactive;
        for row in 0..4 {
            for j in 0..29 {parts[1+row]=parts[1+row].add(g[j].mul(values[29*row+j]));}
        }
        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {
            for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul_qm31(field(bytes,j).c0()));}
        }'''

new = '''        let mut parts=[E::ZERO;7];
        parts[0]=v.inactive;
        for row in 0..4 {
            let mut acc = values[29*row];
            for j in 1..29 { acc = acc.add(g[j].mul(values[29*row+j])); }
            parts[1+row] = acc;
        }
        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {
            let mut acc = E::from_qm31(field(bytes,0).c0());
            for j in 1..29 { acc = acc.add(g[j].mul_qm31(field(bytes,j).c0())); }
            parts[5+i] = acc;
        }'''

assert s.count(old) == 1
s = s.replace(old, new, 1)
p.write_text(s)
print('Applied rest_opt4_batch.py cleanly.')
