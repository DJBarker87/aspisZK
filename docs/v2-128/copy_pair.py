"""Apply to the paired-theta tree. The G column holds a second helper on active rows."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
p=src/'r1_wire.rs'
s=p.read_text().replace('v2-theta-pair','v2-copy-pair')
s=s.replace('WideExact; 13]', 'WideExact; 15]').replace('WideExact::ZERO; 13]', 'WideExact::ZERO; 15]')
s=s.replace('(2..=14).contains(&row)','row<=14').replace('if row==2 {12} else {(row-3) as usize}', 'if row==2 {12} else if row<2 {13+row as usize} else {(row-3) as usize}')
p.write_text(s)
p=src/'host_semantic.rs'
s=p.read_text().replace("helper: impl FnOnce(QM31, QM31)", "helper: impl FnMut(QM31, QM31)",1)
s=s.replace('        helper: impl FnMut','        mut helper: impl FnMut',1)
s=s.replace('        let c2_root = commitments.c2([h1, g])?;',"""        let mut second = helper(transcript.wide[13].c1(),transcript.wide[14].c1())?;
        if second.len()!=1024 {return Err(Error::Public);}
        for i in 0..1024 {
            if aspis_core::r0::opening::inactive(i).map_err(|_|Error::Public)? {
                second[i]=g[i];
            }
        }
        let g:&[QM31;1024]=second.as_slice().try_into().map_err(|_|Error::Public)?;
        if state_only_copy_helper_sum(g)!=Some(QM31::ZERO) {return Err(Error::Public);}
        let c2_root = commitments.c2([h1, g])?;""",1)
s=s.replace('c[32*i+2+', 'c[64+32*i+').replace('c[32*i+2]', 'c[64+32*i]').replace('c[32*i+31]', 'c[64+32*i+29]')
p.write_text(s)
p=src/'weights.rs'
s=p.read_text().replace('j<320 && j%16>=2 { self.points[0][j/32].pow((j%16-2+', 'j>=64 && j<384 && j%16<14 { self.points[0][(j-64)/32].pow((j%16+')
i=s.index('        let last=a[PERM[2]]',s.index('fn mask_weight('))
j=s.index('        sum=sum.add(block',i)
s=s[:i]+"""        let first=a[PERM[0]].add(a[PERM[1]].mul_qm31(x));
        let low=first.add(a[PERM[2]].add(a[PERM[3]].mul_qm31(x)).mul_qm31(x2));
        let high=b[PERM[0]].add(b[PERM[1]].mul_qm31(x4)).add(b[PERM[2]].mul_qm31(x8));
        let x12=x4.mul(x8);
        let block=low.mul(high).add(first.mul(b[PERM[3]]).mul_qm31(x12));
        let pair=eq[4+2*i].add(eq[5+2*i].mul_qm31(x12.mul(x2)));
"""+s[j:]
p.write_text(s)
p=src/'../../aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs'
s=p.read_text().replace("lambda,chi,theta,theta)?","lambda,chi,theta,theta,lambda,chi)?")
s=s.replace("    other: QM31,\n) -> Result<","    other: QM31,\n    lambda2: QM31,\n    chi2: QM31,\n) -> Result<",1)
s=s.replace("    let mut high = copy.residual;", """    let mut high = evaluate_with_selectors(
        &openings.z, selected_claim(claims,0,SELECTED_G_COLUMN), &selectors,
        lambda2, chi2, public.transition.live_snapshot.next_pair_index,
        copy_variant(public.variant),
    ).residual;""",1)
s=s.replace('WideExact;13]', 'WideExact;15]').replace("let (composition, _, _, _, h, active)", "let (composition, _, _, g, h, active)")
s=s.replace('wide[12].c0(), wide[12].c1())','wide[12].c0(), wide[12].c1(), wide[13].c1(), wide[14].c1())')
s=s.replace("""            Ok(eq.mul(composition).add(mu.mul_qm31(h))
                .add(mu.mul(mu).mul_qm31(QM31::ONE.sub(active).mul(h))))""","""            let coefficient = mu.add(mu.mul(mu).mul_qm31(QM31::ONE.sub(active)));
            Ok(eq.mul(composition).add(coefficient.mul(E::new(h,g))))""")
p.write_text(s)
p=src/'prover_guard4.rs'
p.write_text(p.read_text().replace('super::split_rank(w,public_weights,','super::split_rank(w,public_weights,gamma,'))
p=src/'prover.rs'
s=p.read_text().replace('weights:&[E], alpha:[E;2], queries:&[u32])->bool','weights:&[E], gamma:E, alpha:[E;2], queries:&[u32])->bool')
i=s.index('    let used = |j: usize|',s.index('fn split_rank('))
r=Path("copy_rank.py").read_text()
r=r[r.index('    // Individual values'):r.index('    println!("G+D')]
r=r.replace('p.gamma','gamma').replace('assert_eq!(joint.len(),442);','if joint.len()!=442 {return false;}').replace('let inv=pivot[j].try_inv().unwrap();','let Some(inv)=pivot[j].try_inv() else {return false};')
s=s[:i]+"""    let selected=|j:usize| (64..384).contains(&j) && j%16<14;
    let active=|j:usize| w.raw(0,j)==K::ZERO;
    if (64..384).any(|j| selected(j) && active(j)) {return false;}
"""+r+"""    ranks==[366,368,368]
}
"""
p.write_text(s.replace('    let split=true;',''))
