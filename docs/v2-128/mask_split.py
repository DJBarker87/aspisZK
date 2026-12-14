"""Leave two free K coefficients in each block of 16 after two folds."""
from pathlib import Path
src = Path('crates/aspis-r1-cost-probe/src')
p=src/'r1_wire.rs'
p.write_text(p.read_text().replace('v2-mask10','v2-mask14'))
p=src/'host_semantic.rs'
s=p.read_text().replace('c[32*i+27]','c[32*i+29]').replace('c[32*i+j]', 'c[32*i+j+2*(j/14)]')
p.write_text(s)
p=src/'weights.rs'
s=p.read_text().replace('j%32<28 { self.points[0][j/32].pow((j%32) as u64)', 'j%16<14 { self.points[0][j/32].pow((j%16+14*((j/16)%2)) as u64)')
s=s.replace('In the second block only 12 entries are live.', 'Each block uses 14 entries.')
i=s.index('        let low=a[PERM[0]]',s.index('fn mask_weight('))
j=s.index('    }\n    sum.mul_m31',i)
p.write_text(s[:i]+"""        let first=a[PERM[0]].add(a[PERM[1]].mul_qm31(x));
        let low=first.add(a[PERM[2]].add(a[PERM[3]].mul_qm31(x)).mul_qm31(x2));
        let high=b[PERM[0]].add(b[PERM[1]].mul_qm31(x4)).add(b[PERM[2]].mul_qm31(x8));
        let x12=x4.mul(x8);
        let block=low.mul(high).add(first.mul(b[PERM[3]]).mul_qm31(x12));
        let pair=eq[2*i].add(eq[2*i+1].mul_qm31(x12.mul(x2)));
        sum=sum.add(block.mul(pair));
"""+s[j:])
