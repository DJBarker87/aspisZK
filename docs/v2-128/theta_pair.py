"""Apply to the optimized dual-mask S2 tree."""
from pathlib import Path
src=Path("crates/aspis-r1-cost-probe/src")
p=src/'r1_wire.rs'
s=p.read_text()
assert s.count('self.wide[(row-3) as usize]')==2
s=s.replace('v2-shift2','v2-theta-pair').replace('WideExact; 12]', 'WideExact; 13]').replace('WideExact::ZERO; 12]', 'WideExact::ZERO; 13]')
s=s.replace('(3..=14).contains(&row)', '(2..=14).contains(&row)').replace('self.wide[(row-3) as usize]', 'self.wide[if row==2 {12} else {(row-3) as usize}]')
p.write_text(s)
p=src/'../../aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs'
s=p.read_text()
i=s.index('fn composition_parts(')
j=s.index('    let invalid_amount',i)
k=s.index('    let prepared_theta',j)
end=s.index('fn terminal_parts(',k)
signature=s[i:j]
pair=signature.replace('fn composition_parts(', 'fn composition_pair(').replace('    theta: QM31,','    theta: QM31,\n    other: QM31,').replace('        QM31,','        aspis_core::field::WideExact,',1)
wrapper=signature+"""    let (value,c1,m,g,h,a)=composition_pair(public,claims,point,lambda,chi,theta,theta)?;
    Ok((value.c0(),c1,m,g,h,a))
}

"""
tail=s[k:end].replace('    let mut composition = copy.residual;', '''    let second = PreparedQm31Multiplier::new(other);
    let mut high = copy.residual;
    let mut composition = copy.residual;''')
for lanes in ('semantic','poseidon'):
    entry='        composition = prepared_theta.mul(composition).add('+lanes+'[index]);'
    assert entry in tail
    tail=tail.replace(entry,entry+'\n        high = second.mul(high).add('+lanes+'[index]);')
tail=tail.replace('        composition,','        aspis_core::field::WideExact::new(composition,high),')
s=s[:i]+wrapper+pair+s[j:k]+tail+s[end:]
i=s.index('        pub fn terminal_v2(')
j=s.index('        pub fn terminal_qm31(',i)
t=s[i:j].replace('WideExact;12]', 'WideExact;13]').replace('super::composition_parts(', 'super::composition_pair(').replace('c.chi, c.theta)', 'c.chi, wide[12].c0(), wide[12].c1())').replace('eq.mul_qm31(composition)', 'eq.mul(composition)')
assert 'wide[12].c1()' in t
p.write_text(s[:i]+t+s[j:])
