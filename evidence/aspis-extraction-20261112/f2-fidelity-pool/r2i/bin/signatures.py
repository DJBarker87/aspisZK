#!/usr/bin/env python3
"""Status: target not yet established. Compare declarations, including planted mismatch."""
import re,sys
from pathlib import Path
def decls(p):
 return {m[1]:' '.join(m[2].split()) for m in re.finditer(r'^axiom\s+(\S+)(.*?)(?=\n\n|\Z)',p.read_text(),re.M|re.S)}
a,b=map(Path,sys.argv[1:]); old={};new={}
for n in ('TypesExternal_Template.lean','FunsExternal_Template.lean'):
 old.update(decls(a/n));new.update(decls(b/n))
def changes(x,y):
 return [(k,x.get(k),y.get(k)) for k in sorted(x.keys()|y.keys()) if x.get(k)!=y.get(k)]
print('Status: target not yet established')
plant=dict(new); plant[next(iter(old))]=': PLANTED'
assert any(c[2]==': PLANTED' for c in changes(old,plant));print('PLANT FIRED: retained signature replaced')
print('old rows',len(old),'new rows',len(new))
for k,x,y in changes(old,new): print(k,'\n old:',x,'\n new:',y)
