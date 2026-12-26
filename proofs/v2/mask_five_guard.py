"""Apply after opening_point.py. Reject before publishing if masking lacks rank.

The measured five-coordinate fixtures fail this sufficient criterion. Retrying
is bounded and does not establish witness-independent rejection probabilities.
"""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
s=Path('mask_five.rs').read_text().replace('aspis_r1_cost_probe::','crate::')
(src/'mask_five.rs').write_text(s)
p=src/'lib.rs'
s=p.read_text()
assert 'pub mod mask_five;' not in s
p.write_text(s+'\n#[cfg(feature="prover")] pub mod mask_five;\n')
p=src/'prover.rs'
s=p.read_text()
i=s.index('// BEGIN POINT EXPERIMENT')
a=s[:i];b=s[i:]
old='    publish_compact(&LogicalProof{'
assert b.count(old)==1
b=b.replace(old,'''    // D(alpha), G(alpha) are individually visible. Full hiding of arbitrary
    // compatible round polynomials permits only the two K constraints of M(alpha).
    let ranks=crate::mask_five::ranks(&w,&weights,gamma,[alpha0,alpha1],&queries);
    if !crate::mask_five::hiding_rank(ranks) {return Err(Error::Rejected);}
'''+old)
p.write_text(a+b)

p=src.parent/'examples/opening_fixture.rs'
s=p.read_text()
old='    assert_eq!(raw.len(),102039);'
assert old in s
p.write_text(s.replace(old,old+'\n    aspis_r1_cost_probe::mask_five::check_compact(f.public(),&raw,hash).expect("fixture masking rank rejected");'))
