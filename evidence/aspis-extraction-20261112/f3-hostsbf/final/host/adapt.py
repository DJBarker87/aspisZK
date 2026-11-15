# Status: target not yet established
from pathlib import Path
import os
w=Path('/home/dombarker/project-offloads/future-version-20261111'); s=w/'f3f/src'
def put(p,t):
 p=Path(p); q=p.with_name(p.name+'.new'); q.write_text(t); os.replace(q,p)
for rel in ['crates/aspis-statement/src/lib.rs','programs/aspis-pool/src/lib.rs']:
 p=s/rel; rej=p.with_name(p.name+'.rej').read_text(); added='\n'.join(l[1:] for l in rej.splitlines() if l.startswith('+') and not l.startswith('+++'))+'\n'; put(p,p.read_text()+added)
# Restore the original verifier production file, apply only the digest and module additions,
# and use a feature-gated copy of the actual admitted entry to observe all returns.
p=s/'programs/r1-cost-probe/src/lib.rs'; orig=(w/'r2ib/src-d634ff96a62/programs/r1-cost-probe/src/lib.rs').read_text()
patched=p.read_text(); module=patched[patched.index('/// LANE F3 MEASUREMENT BUILD ONLY'):]
t=orig.replace('        hashv(parts).to_bytes()','        #[cfg(feature = "f3-digest-log")] return crate::f3::logged(parts, hashv(parts).to_bytes()); hashv(parts).to_bytes()',1)
t=t.replace('            *out = hashv(parts).to_bytes();\n        }','            *out = hashv(parts).to_bytes();\n        } #[cfg(feature = "f3-digest-log")] crate::f3::log(parts, out);',1)
start=t.index('pub fn process_r1_cost_probe_instruction'); brace=t.index('{',start); depth=1; end=brace+1
while depth:
 depth += (t[end]=='{')-(t[end]=='}'); end+=1
fn=t[start:end]; measured=fn[:fn.index('{')+1]+'\ncrate::f3::enter(program_id, accounts, data); let result = (|| {\n'+fn[fn.index('{')+1:-1]+'\n})(); crate::f3::exit(result)\n}'
t=t[:start]+'#[cfg(not(feature = "f3-digest-log"))]\n'+fn+'\n#[cfg(all(feature = "pool-adapter", feature = "f3-digest-log"))]\n'+measured+t[end:]+ '\n'+module
put(p,t)
# Remove patch backup/reject files only in our tree.
for p in s.rglob('*'):
 if p.is_file() and p.suffix in ['.orig','.rej']: p.unlink()
