"""Reduce SBF frame sizes and reuse the equality table from final_sumcheck_checks."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
pool=Path('crates/aspis-statement/src/pool_v1')
p=pool/'point_terminal.rs'
s=p.read_text().replace('&[QM31; POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_CLAIMS_V1]','&[[QM31;29];3]').replace('claims[point * POOL_V1_PAIR_FOREST_SELECTED_TERMINAL_COLUMNS_V1 + column]','claims[point][column]')
s=s.replace('        let selected=core::array::from_fn(|i|claims[i/28][i%28]);','').replace('composition_pair(public,&selected,','composition_pair(public,claims,')
s=s.replace('        [QM31; 16],\n        [QM31; STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS],\n','').replace('        openings.z,\n        mask_only,\n','').replace('(composition,_,_,g,h,active)','(composition,g,h,active)')
i=s.index('    let mask_only =',s.index('fn composition_pair('))
j=s.index('    let selectors =',i)
s=s[:i]+s[j:]
i=s.index('    let openings = StateOnlyPoseidonOpenings',s.index('fn composition_pair('))
j=s.index('    let selectors =',i)
s=s[:i]+'''    let openings=alloc::boxed::Box::new(StateOnlyPoseidonOpenings {
        z:claims[0][..16].try_into().unwrap(),
        succ_z:claims[1][..16].try_into().unwrap(),
        xor12_z:claims[2][..16].try_into().unwrap(),
    });
'''+s[j:]
p.write_text(s)
p=src/'point_verify.rs'
s=p.read_text().replace('pub fn read_state','#[inline(never)]\npub fn read_state').replace('[E;116],[u8;32]','alloc::vec::Vec<E>,[u8;32]')
i=s.index('                let p=wire::decode_values')
j=s.index('\n            }',i)
s=s[:i]+'''                running=wide_round(row,payload,running,x)?;'''+s[j:]
i=s.index('    let values=wire::decode_values')
j=s.index('    let terminal=',i)
s=s[:i]+'''    let mut values=alloc::vec::Vec::with_capacity(116);
    for (value,chunk) in tail[5..].chunks_exact(32).enumerate() {
        values.push(E::from_le_bytes(chunk).ok_or(Error::NonCanonical{row:25,value})?);
    }
    let claims:&[[E;29];3]=values[..87].as_chunks::<29>().0.try_into().unwrap();
'''+s[j:]
s=s.replace('terminal_point(&claims,','terminal_point(claims,').replace('Ok((alpha,values))','Ok((alpha,values.try_into().unwrap()))')
orig=(src/'r1_semantic.rs').read_text()
i=orig.index('fn wide_round(')
s+='\n#[inline(never)]\n'+orig[i:orig.index('\n}',i)+2].replace('alpha:QM31','alpha:E')+'\n'
p.write_text(s)
p=src/'weights.rs'
s=p.read_text()
i=s.index('        let mut parts=',s.index('pub fn mle_at(&self,fold:'))
j=s.index('\n    }',i)
s=s[:i]+'''        self.at_table(fold,kappa,r,&eq,&digits)
    }
    #[inline(never)]
    pub fn at_table(&self,fold:[E;2],kappa:E,r:[E;6],eq:&[E;64],digits:&[[E;4];3])->Result<E,Error>{
        let a=powers::<4>(fold[0]);
        let b=powers::<4>(fold[1]);
'''+s[i:j].replace('&eq','eq').replace('&digits','digits')+s[j:]
s=s.replace('    pub fn mle_at(&self,fold:', '    #[cfg(feature="prover")]\n    pub fn mle_at(&self,fold:')
p.write_text(s)
p=src/'one_tx.rs'
p.write_text(p.read_text().replace('weights.mle_at(p.alpha,p.kappa,r)?','weights.at_table(p.alpha,p.kappa,r,eq,&digits)?'))
# Keep the two host audit entry points compilable without oversized SBF frames.
p=pool/'point_copy.rs'
s=p.read_text()
i=s.index('    let mut high = [QM31::ZERO; 64];',s.index('pub fn pool_v1_pair_forest_copy_lane_boolean_extraction_v1'))
j=s.index('    Some(evaluate_with_selectors(',i)
s=s[:i]+'''    let mut selectors = boolean_selectors();
    selectors.high[usize::from(selected_row >> 4)] = QM31::ONE;
    selectors.low[usize::from(selected_row & 15)] = QM31::ONE;
'''+s[j:]
s+='''
#[inline(never)]
fn boolean_selectors() -> alloc::boxed::Box<Selectors> {
    let mut s=Selectors::boxed_at_point(&[QM31::ZERO;10]); s.high.fill(QM31::ZERO); s.low.fill(QM31::ZERO); s
}
'''
p.write_text(s)
p=pool/'point_poseidon.rs'
s=p.read_text().replace('    let leading = leading_pair(openings);','    let leading = boxed_leading_pair(openings);')
s+='''
#[inline(never)]
fn boxed_leading_pair(openings:&StateOnlyPoseidonOpenings)->alloc::boxed::Box<[QM31;16]> {
    alloc::boxed::Box::new(leading_pair(openings))
}
'''
p.write_text(s)
