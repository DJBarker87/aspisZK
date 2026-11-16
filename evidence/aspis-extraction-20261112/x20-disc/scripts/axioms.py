#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import os,json,re,subprocess
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20';B=W/'x3/aeneas-src/backends/lean';T=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean';PK=(D/'packages-path.txt').read_text().strip();A=D/'axioms';A.mkdir(exist_ok=False)
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 raw=W/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}/Funs.lean';s=raw.read_text()
 defs=list(re.finditer(r'^(?:noncomputable )?def\s+(\S+)',s,re.M));used=[]
 for i,m in enumerate(defs):
  body=s[m.end():defs[i+1].start() if i+1<len(defs) else len(s)]
  if 'read_discriminant' in body:used.append(ns+'.'+m.group(1))
 targets=used[:12]
 for m in defs:
  n=ns+'.'+m.group(1)
  if len(targets)>=12:break
  if n not in targets:targets.append(n)
 assert len(targets)>=10 and used
 (A/f'{prog}-targets.json').write_text(json.dumps({'targets':targets,'direct_discriminant_users':used},indent=2))
 src=A/f'{prog}.lean';src.write_text('module\nimport '+ns+'.Funs\nset_option pp.fullNames true\n'+''.join('#print axioms '+n+'\n' for n in targets))
 logs=[]
 for mode,base,lib in [('old',W/f'x7/runs/d634ff96a62/{prog}/native/out',B/'.lake/build/lib/lean'),('new',D/f'native/{prog}/out',D/'aeneas-objs')]:
  log=A/f'{prog}-{mode}.log';cmd=[str(T),'-j1','-M7000','-DElab.async=false','-DmaxErrors=100000','-R',str(A),str(src)]
  with log.open('w') as f:rc=subprocess.run(['/usr/bin/time','-v','-o',str(A/f'{prog}-{mode}.time')]+cmd,cwd=A,env={**os.environ,'PATH':'/usr/bin:/bin','LEAN_PATH':str(base)+':'+str(lib)+':'+PK},stdout=f,stderr=subprocess.STDOUT).returncode
  assert rc==0 and ': error' not in log.read_text(),log
  logs.append(log.read_text())
 def gate(a,b):assert a==b
 try:gate(logs[0],logs[1]+'planted extra axiom\n')
 except AssertionError:print('G-axioms',prog,'plant REJECTED',flush=True)
 else:raise RuntimeError('plant accepted')
 gate(*logs);print('G-axioms',prog,'real PASS',len(targets),'targets; direct discriminant users',len(used),flush=True)
