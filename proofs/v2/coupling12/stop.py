"""Specialise the eight-step driver proof at the balanced decision."""
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
t = (base/'coupling/Stopping.lean').read_text()
t = t.replace('import Running','import Rank12\nimport Publication11')
t = t.replace('namespace V2.Coupling','namespace V2.Coupling.R3.Stop12')
t = t.replace('end V2.Coupling','end V2.Coupling.R3.Stop12')
t = t[:t.index('/-- Retain')] + t[t.index('variable (e :'):]
t = t.replace('StrictRank.publishes ', 'StrictRank.publishes12 ')
# Reference only the stopping predicates from the isolated campaign.
defs = []
for start,stop in [('def verdict (','def needed ('),('def finish : Outcome','def Consistent {')]:
    a, = [s for p in Path('../balanced/src').glob('B12*.lean') if start in (s := p.read_text())]
    defs.append(a[a.index(start):a.index(stop,a.index(start))])
i = t.index('/-- Only attempts')
t = t[:i]+'open Honest\n'+''.join(defs)+t[i:]
# The original parameters are e,w,l. Lean drops unused parameters.
t = re.sub(r'\b(live|verdict|finish|AtLive)\b',lambda m:m[0]+'12' if t[m.start()-1]!='.' else m[0],t)
Path('src/Stop12.lean').write_text(t)
