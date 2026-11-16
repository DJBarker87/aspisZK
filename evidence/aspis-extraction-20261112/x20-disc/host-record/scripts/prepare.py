#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import shutil,re,json,hashlib,difflib
W=Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'x20'; B=W/'x3/aeneas-src/backends/lean'; L=D/'aeneas-lib'
D.mkdir(exist_ok=True); L.mkdir(exist_ok=False)
for p in B.iterdir():
 if p.name in ['Aeneas','AeneasMeta']:
  shutil.copytree(p,L/p.name)
 elif p.suffix=='.lean' or p.name in ['lean-toolchain','lake-manifest.json']:
  shutil.copy2(p,L/p.name)
f=L/'Aeneas/Data/Discriminant.lean'; old=f.read_text(); a='public instance $binders:bracketedBinder* :'; b='public instance $(mkIdent (Name.mkStr declName "instDiscriminant")):ident $binders:bracketedBinder* :'
assert old.count(a)==1; f.write_text(old.replace(a,b))
(D/'one-hunk.diff').write_text(''.join(difflib.unified_diff(old.splitlines(True),f.read_text().splitlines(True),fromfile='a/Aeneas/Data/Discriminant.lean',tofile='b/Aeneas/Data/Discriminant.lean')))
mods={str(p.relative_to(L).with_suffix('')).replace('/','.'):p for p in L.rglob('*.lean') if p.name!='lakefile.lean'}
deps={m:re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)',p.read_text(),re.M) for m,p in mods.items()}
affected={'Aeneas.Data.Discriminant'}
while True:
 n=affected|{m for m,ds in deps.items() if set(ds)&affected}
 if n==affected: break
 affected=n
order=[]
def visit(m):
 if m in order:return
 for x in deps[m]:
  if x in affected:visit(x)
 order.append(m)
for m in sorted(affected):visit(m)
(D/'library-order.json').write_text(json.dumps(order,indent=2))
(D/'packages-path.txt').write_text(':'.join(str(p/'.lake/build/lib/lean') for p in sorted((B/'.lake/packages').iterdir()) if p.is_dir())+'\n')
(D/'source-inputs.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in sorted(mods.values())))
print('affected',len(order)); print('\n'.join(order))
