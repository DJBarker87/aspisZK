"""Reuse all selector, tag and weight work between the two evaluations."""
from pathlib import Path
src=Path('crates/aspis-statement/src/pool_v1')
p=src/'pair_forest_copy_terminal.rs'
s=p.read_text()
cfg='#[cfg(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit")]'
start=s.index('fn finish_selector_tensor_basis(')
end=s.index('pub(crate) fn evaluate_with_selectors(', start)
head=s[start:end]
helper=head[:head.index('    (\n        finish_pattern_basis_values')]
helper=helper.replace('fn finish_selector_tensor_basis(', 'fn prepare_both(').replace('    patterns: &[QM31; POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1],\n','').replace('-> ([QM31; 4], [QM31; 4])', '-> ([QM31; 4], [QM31; 4], [QM31;26])')
s+='\n'+cfg+'\n#[inline(never)]\n'+helper+"""    (values,weights,pattern_selectors)
}
"""+cfg+"""
#[inline(never)]
pub(crate) fn evaluate_both(
    openings:&[QM31;POSEIDON2_WIDTH], helpers:[QM31;2], selectors:&Selectors,
    lambdas:[QM31;2], chis:[QM31;2], append_index:u64, variant:PoolV1PairForestCompiledVariantV1
)->([QM31;2],QM31) {
    let mut scratch=vec![QM31::ZERO; COPY_SELECTOR_TENSOR_SCRATCH];
    for link in constants::COPY_LINKS.iter() {
        let weight=link_weight(*link,append_index,variant);
        accumulate_endpoint_selector_tensor_basis(&mut scratch,0,link.producer,link.tag,weight,selectors);
        accumulate_endpoint_selector_tensor_basis(&mut scratch,2,link.consumer,link.tag,weight,selectors);
    }
    let (tags,weights,coeff)=prepare_both(&scratch,selectors);
    let active=selectors.active();
    let mut result=[QM31::ZERO;2];
    for i in 0..2 {
        let patterns=pattern_values(openings,lambdas[i]);
        let values=finish_pattern_basis_values(tags,coeff,&patterns);
        let row=CopyRowExtension {
            producer_values:[values[0],values[1]],consumer_values:[values[2],values[3]],
            producer_weights:[weights[0],weights[1]],consumer_weights:[weights[2],weights[3]],
        };
        result[i]=active.mul(copy_residual(row,helpers[i],chis[i]));
    }
    (result,active)
}
"""
p.write_text(s)
p=src/'pair_forest_semantic_terminal.rs'
s=p.read_text()
i=s.index('    let copy = evaluate_with_selectors(')
j=s.index('    let mut index = semantic.len()',i)
s=s[:i]+"""    let g=selected_claim(claims,0,SELECTED_G_COLUMN);
    let variant=copy_variant(public.variant);
    let append=public.transition.live_snapshot.next_pair_index;
    #[cfg(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit")]
    let ([mut composition,mut high],active)=super::pair_forest_copy_terminal::evaluate_both(
        &openings.z,[h1_z,g],&selectors,[lambda,lambda2],[chi,chi2],append,variant);
    #[cfg(not(feature = "pool-v1-pair-forest-copy-selector-tensor-basis-audit"))]
    let ([mut composition,mut high],active)={
        let lo=evaluate_with_selectors(&openings.z,h1_z,&selectors,lambda,chi,append,variant);
        let hi=evaluate_with_selectors(&openings.z,g,&selectors,lambda2,chi2,append,variant);
        ([lo.residual,hi.residual],lo.active)
    };
    let prepared_theta = PreparedQm31Multiplier::new(theta);
    let second = PreparedQm31Multiplier::new(other);
"""+s[j:]
p.write_text(s.replace("        copy.active,", "        active,",1))
