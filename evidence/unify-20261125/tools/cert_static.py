#!/usr/bin/env python3
"""Record the seven additional shared import differences, without Lean."""
import csv,difflib,hashlib,io,pathlib,re,subprocess,sys
e=pathlib.Path('evidence/unify-20261125');sys.path.insert(0,str(e/'tools'));sys.argv=['prepare.py','library']
from prepare import clean,header,DECL
table=lambda s:list(csv.DictReader(io.StringIO(s),delimiter='\t'))
pack={r['module']:r for r in table(subprocess.check_output(['git','show','931f76314fe:evidence/repro-20261124/instance/MANIFEST.tsv'],text=True))}
selected={r['module']:r for name in ['MANIFEST.tsv','MANIFEST-cert-prereqs.tsv'] for r in table((e/name).read_text())}
rows=[]
for m in 'AspisRR142Modes AspisRR145Coupling AspisRR146Core AspisRR148OffAlias AspisRR149Graphs AspisRR150Path AspisRR151Path'.split():
 r=pack[m];q=selected[m];old=subprocess.check_output(['git','show','931f76314fe:'+r['selected_source']],text=True);new=pathlib.Path(q['source_path']).read_text()
 assert hashlib.sha256(old.encode()).hexdigest()==r['sha256'];assert hashlib.sha256(new.encode()).hexdigest()==q['sha256']
 def remove_imports(s):return re.sub(r'(?m)^\s*(?:public\s+)?import\s+[^\n]+\n','',clean(s)).strip()
 same=remove_imports(old)==remove_imports(new)
 headers=lambda s:[header(s,match[2]) for match in DECL.finditer(clean(s)) if match[1] in ['theorem','lemma']]
 hs=headers(old)==headers(new)
 assert same and hs,m
 rows.append(dict(module=m,classification='import-only',packaged_commit='931f76314fe',packaged_path=r['selected_source'],packaged_sha256=r['sha256'],selected_commit=q['commit'],selected_path=q['source_path'],selected_sha256=q['sha256'],nonimport_code_unchanged='true',theorem_headers_unchanged='true',diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='PACKAGED',tofile='SELECTED'))))
with (e/'UNIFY-DIFF-cert.tsv').open('w') as f:
 w=csv.DictWriter(f,list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print('seven shared modules: import-only; nonimport code and theorem headers unchanged')
