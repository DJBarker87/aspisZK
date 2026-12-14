"""Factor the terminal tensors. Preserve all eight coordinates."""
from pathlib import Path
import runpy, ast, re
runpy.run_path('terminal.py')
import terminal_digits

root = Path('crates/aspis-r1-cost-probe/src')
p=root/'weights.rs'
s=p.read_text()
masks=ast.literal_eval(re.search(r'S2_INACTIVE_MASKS:.*?=(\[.*?\]);',s)[1])
# Collect common columns, then rows, of the fixed 12 by 16 incidence matrix.
lines=[]
cache={}
def total(terms):
    if len(terms)==1: return terms[0]
    key=tuple(terms)
    if key not in cache:
        a=total(terms[:-1])
        v=f's{len(cache)}'
        lines.append(f'        let {v}={a}.add({terms[-1]});')
        cache[key]=v
    return cache[key]
cols=[total([f'groups[{g}]' for g,m in enumerate(masks) if m>>i&1]) for i in range(16)]
rows=[]
for b in range(4):
    row=cols[4*b:4*b+4]
    terms=[]
    for x in dict.fromkeys(row):
        bits=[i for i,y in enumerate(row) if y==x]
        terms.append(x if bits==[0] else x+'.mul('+total([f'ap0[PERM[{i}]]' for i in bits])+')')
    rows.append(total(terms))
out=total([x if b==0 else f'{x}.mul(ap1[PERM[{b}]])' for b,x in enumerate(rows)])
i=s.index('        let mut m=',s.index('    fn inactive_tensor('))
j=s.index('        Ok(total.mul_m31',i)
s=s[:i]+'\n'.join(lines)+f'\n        let total={out};\n'+s[j:]
i=s.index('    let k=powers::<7>',s.index('fn kappa_sum('))
j=s.index('\n}',i)
s=s[:i]+'''    let mut sum=parts[6];
    for kind in (0..6).rev(){sum=sum.mul(kappa).add(parts[kind]);}
    sum'''+s[j:]
p.write_text(s)
p=root/'one_tx.rs'
s=p.read_text()
i=s.index('    let digits = core::array',s.index('fn equality_tables('))
j=s.index('    Ok((eq, digits))',i)
digits=s[i:j]
s=s[:i]+s[j:]
s=s.replace('    eq[0] = E::ONE;\n    let mut n = 1;\n    for b in 0..6 {',digits.replace('let digits =','let digits: [[E;4];3] =')+'''    eq[..4].copy_from_slice(&digits[0]);
    let mut n = 4;
    for b in 2..6 {''',1)
s=s.replace('query_weight_mle_pairs(p, geometry, &r)?','query_weight_mle_pairs(p, geometry, &r, &digits)?')
s=s.replace('fn query_weight_mle_pairs(p: &Prepared, geometry: &QueryGeometry, r: &[E; 6])','fn query_weight_mle_pairs(p: &Prepared, geometry: &QueryGeometry, r: &[E; 6], digits: &[[E;4];3])')
s=s.replace('let ab = a.mul(b);\n        [limbs','let ab = digits[q][3];\n        [limbs')
assert 'eq[..4].copy_from_slice' in s and 'ab = digits[q]' in s
p.write_text(s)
