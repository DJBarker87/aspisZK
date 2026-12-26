"""Use the fixed size dot products after the opening canonicality scan."""
import runpy; runpy.run_path("terminal.py")
import terminal_digits
from pathlib import Path

p = Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s = p.read_text()
for a,b in [('c[k]', 'signed[k]'), ('power', 'h[k]')]:
    old = 'match dots[k].push('+a+', '+b+') { Ok(()) => {}, Err(_) => return Err(Error::Parse) }'
    assert s.count(old) == 1
    s = s.replace(old, 'dots[k].push_lean('+a+', '+b+');')
old = 'match dot.push(value, scalar) { Ok(()) => Ok(()), Err(_) => Err(Error::Parse) }'
assert s.count(old) == 1
s = s.replace(old, 'dot.push_lean(value, scalar); Ok(())')
s = s.replace('dot.push(product, power).map_err(|_| Error::Parse)?;', 'dot.push_lean(product, power);')
p.write_text(s)
