#!/usr/bin/env python3
"""Check exact theorem statement preservation for every repaired source."""
import csv,hashlib,io,pathlib,re,subprocess,sys
e=pathlib.Path('evidence/unify-20261125');sys.path.insert(0,str(e/'tools'));sys.argv=['prepare.py','library']
from prepare import DECL,clean,header
def show(rev,p):return subprocess.check_output(['git','show',rev+':'+p],text=True)
manifest={r['module']:r for r in csv.DictReader((e/'MANIFEST.tsv').open(),delimiter='\t')}
original={r['module']:r for r in csv.DictReader(io.StringIO(show('a0c636c2ff1',str(e/'MANIFEST.tsv'))),delimiter='\t')}
out=[]
for r in csv.DictReader((e/'UNIFY-REPAIRS.tsv').open(),delimiter='\t'):
 m=r['module'];old=show(original[m]['commit'],original[m]['source_path']);new=show(r['commit'],manifest[m]['source_path'])
 def statements(s):return [(x[1],x[2],header(s,x[2].split('.')[-1])) for x in DECL.finditer(clean(s)) if x[1] in ('theorem','lemma')]
 a,b=statements(old),statements(new);assert a==b,('theorem statement changed',m)
 assert hashlib.sha256(new.encode()).hexdigest()==r['new_sha256']
 out.append(dict(module=m,theorem_statements=len(a),exact_statement_text='unchanged',new_sha256=r['new_sha256'],added_premises='none',status=r['status']))
with (e/'REPAIR-INVARIANTS.tsv').open('w') as f:
 w=csv.DictWriter(f,['module','theorem_statements','exact_statement_text','new_sha256','added_premises','status'],delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(out)
print('exact theorem statements unchanged:',sum(r['theorem_statements'] for r in out),'in',len(out),'repaired sources')
