"""Remove products by the constant coefficient of a powers table."""
from pathlib import Path
p=Path("crates/aspis-r1-cost-probe/src/weights.rs")
s=p.read_text()
assert "pub const PERM:[usize;4]=[0,3,2,1]" in s
assert "last.mul(b[PERM[0]])" in s
s=s.replace("last.mul(b[PERM[0]])","last")
s=s.replace("  p=p.mul(x);","  p=if i==1 { x } else { p.mul(x) };",1)
p.write_text(s)
