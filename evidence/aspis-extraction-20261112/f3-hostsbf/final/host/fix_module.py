# Status: target not yet established
from pathlib import Path
import os
p=Path('/home/dombarker/project-offloads/future-version-20261111/f3f/src/programs/r1-cost-probe/src/lib.rs');t=p.read_text();start=t.index('pub mod f3 {');b=t.index('{',start);end=b+1;depth=1
while depth:
 depth+=(t[end]=='{')-(t[end]=='}');end+=1
q=p.with_suffix('.new');q.write_text(t[:end]+'\n');os.replace(q,p)
