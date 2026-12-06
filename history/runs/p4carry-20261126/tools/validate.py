#!/usr/bin/env python3
"""Validate current carry tables and successful source bindings."""
import csv,hashlib,pathlib,re
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/p4carry-20261126'
def read(p):
 with p.open(newline='') as f:return list(csv.DictReader(f,delimiter='\t'))
carry=read(E/'CARRY.tsv');built=read(E/'MANIFEST-ADD-P4-66.tsv');failed=read(E/'FAILED-P4-66.tsv');order=read(E/'ORDER-ADD-P4-66.tsv');headers=read(E/'HEADERS.tsv');audit=read(E/'AUDIT-66.tsv')
selected=set()
for p in [*sorted((R/'evidence/unify-20261125').glob('MANIFEST*-66.tsv')),R/'evidence/epschk66-20261126/MANIFEST-ADD-66.tsv']:
 selected.update(r['module'] for r in read(p))
cn={r['module'] for r in carry};bn={r['module'] for r in built};fn={r['module'] for r in failed}
assert len(cn)==len(carry) and len(bn)==len(built) and len(fn)==len(failed)
assert not (bn&fn) and bn|fn==cn and not (cn&selected)
assert [r['module'] for r in order]==[r['module'] for r in built]
pos={r['module']:i for i,r in enumerate(order)}
for r in built:
 data=(R/r['source_path']).read_bytes();assert hashlib.sha256(data).hexdigest()==r['sha256'],r['module']
 imports=[x for line in re.findall(r'^import[ \t]+([^\n]+)',data.decode(),re.M) for x in line.split() if x!='all']
 assert ','.join(imports)==r['imports'],r['module']
 for dep in imports:
  if dep in pos:assert pos[dep]<pos[r['module']],(r['module'],dep)
assert len(headers)==len(carry) and all(r['status']=='same' for r in headers)
assert len(audit)==6 and all(r['status']=='ok' for r in audit)
print('carry',len(carry),'compiled',len(built),'failed',sum(r['status']=='failed' for r in failed),'blocked',sum(r['status']=='blocked' for r in failed))
print('compiled hashes and imports match; dependency order valid; header comparisons unchanged; root audits',len(audit))
