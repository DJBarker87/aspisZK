"""Reserve positions zero and one for balancing the second fold."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
p=src/'weights.rs'
s=p.read_text().replace("j%16<14 { self.points[0][j/32].pow((j%16+14*((j/16)%2)) as u64)", "j%16>=2 { self.points[0][j/32].pow((j%16-2+14*((j/16)%2)) as u64)")
i=s.index('        let first=a[PERM[0]]',s.index('fn mask_weight('))
j=s.index('        let pair=',i)
p.write_text(s[:i]+"""        let last=a[PERM[2]].add(a[PERM[3]].mul_qm31(x));
        let low=a[PERM[0]].add(a[PERM[1]].mul_qm31(x)).add(last.mul_qm31(x2));
        let high=b[PERM[1]].add(b[PERM[2]].mul_qm31(x4)).add(b[PERM[3]].mul_qm31(x8));
        let x12=x4.mul(x8);
        let block=last.mul(b[PERM[0]]).add(low.mul(high).mul_qm31(x2));
"""+s[j:])
p=src/'r1_wire.rs'
p.write_text(p.read_text().replace('v2-mask14','v2-shift2'))
p=src/'host_semantic.rs'
s=p.read_text().replace('c[32*i+29]','c[32*i+31]').replace('c[32*i+j+2*(j/14)]','c[32*i+2+j+2*(j/14)]').replace('c[32*i]','c[32*i+2]')
p.write_text(s)
