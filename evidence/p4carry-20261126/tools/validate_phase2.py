#!/usr/bin/env python3
"""Check the exact additive set, source hashes, import edges and audit status."""
import csv, hashlib, pathlib, subprocess
R=pathlib.Path(__file__).resolve().parents[3]; E=R/'evidence/p4carry-20261126'
def read(n):
 with (E/n).open() as f:return list(csv.DictReader(f,delimiter='\t'))
c=read('CLOSURE-2.tsv');m=read('MANIFEST-ADD-P4-66.tsv');o=read('ORDER-ADD-P4-66.tsv');status=read('STATUS-2.tsv');audit=read('AUDIT-2-66.tsv')
assert len(c)==2941 and len(m)==768 and len(status)==324 and all(r['status']=='compiled' for r in status)
assert {r['module'] for r in m}=={r['module'] for r in c if r['kind']=='carry'}
assert [r['module'] for r in m]==[r['module'] for r in o]
pos={r['module']:i for i,r in enumerate(m)}; names={r['module'] for r in c}
proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def committed(p):
 proc.stdin.write(('HEAD:'+p+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split();assert len(h)==3,(p,h)
 d=proc.stdout.read(int(h[2]));assert proc.stdout.read(1)==b'\n';return d
for r in c:
 data=committed(r['path']) if r['kind']=='selected' else (R/r['path']).read_bytes()
 assert hashlib.sha256(data).hexdigest()==r['sha256'],r['module']
 for d in r['imports'].split(','):
  if not d or d.startswith(('Mathlib.','Lean.','Init.','Aeneas.','Std.')) or d in ('Mathlib','Lean','Init','Aeneas','Std','all'):continue
  assert d in names,(r['module'],d)
  if r['module'] in pos and d in pos:assert pos[d]<pos[r['module']]
proc.terminate()
assert len(audit)==11 and all(r['status']=='ok' and 'sorryAx' not in r['axioms'] for r in audit)
print('manifest rows',len(m),'selected plus carry closure',len(c),'missing imports 0, order valid, hashes match, audits',len(audit))
