"""Apply after fix_ood.py and fix_mask.py. Enforces the repaired 562-entry rank guard.

Inserts the exact fixed-challenge K-linear rank check before publish_compact in
prover.rs and checks cached compact fixtures in fix_mask_fixture.rs.
"""
from pathlib import Path

src = Path("crates/aspis-r1-cost-probe/src")
s = Path("fix_mask_five.rs").read_text().replace("aspis_r1_cost_probe::", "crate::")
(src / "mask_five.rs").write_text(s)

p = src / "lib.rs"
s = p.read_text()
assert "pub mod mask_five;" not in s
p.write_text(s + '\n#[cfg(feature="prover")] pub mod mask_five;\n')

p = src / "prover.rs"
s = p.read_text()
i = s.index("// BEGIN POINT EXPERIMENT")
a, b = s[:i], s[i:]
old = "    publish_compact(&LogicalProof{"
assert b.count(old) == 1
b = b.replace(
    old,
    """    // Repaired 562-entry mask guard: require quotient rank 4 (558 free K dims -> 540
    // conditioned round-mask dims) and full compensation for active G copy rows.
    let ranks=crate::mask_five::ranks(&w,&weights,gamma,[alpha0,alpha1],&queries);
    if !crate::mask_five::hiding_rank(ranks) {return Err(Error::Rejected);}
"""
    + old,
)
p.write_text(a + b)
