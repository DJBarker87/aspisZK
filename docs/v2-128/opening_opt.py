"""Use the existing byte-equivalent fast sampler in the point reader."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/point_verify.rs')
s=p.read_text()
a='aspis_core::r0_transcript::ordinary_sample(&block)'
assert a in s
p.write_text(s.replace(a,'crate::sampler::ordinary_sample(&block)'))
