#!/usr/bin/env python3
import json,re,subprocess,hashlib
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round5');H=Path('/tmp/rebuild-x20-round5/host-inputs');E='evidence/aspis-extraction-20261112/';rev='3b29d43dbc4f9ad740c2c9969735258caa3cc6bf'
sha=lambda b:hashlib.sha256(b).hexdigest()
x19_table=E+'x19-pkg/packaged/shared-names.tsv';table=subprocess.check_output(['git','show',rev+':'+x19_table]).decode().splitlines();decisions={l.split('\t')[0]:dict(zip(table[0].split('\t'),l.split('\t'))) for l in table[1:]}
inputs=json.loads(subprocess.check_output(['git','show',rev+':'+E+'x19-pkg/packaged/inputs.json']))['sha256']
rows=[];names=[]
def block(s,name):
 m=re.search(r'^axiom\s+'+re.escape(name)+r'(?=\s|$)',s,re.M);assert m,name
 start=s.rfind('/--',0,m.start());end=s.find('\n\n',m.end());end=len(s) if end<0 else end
 return s[start:end],s[:m.start()].count('\n')+1,s[:start].count('\n')+1
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 dump=H/f'x19/final01-work/dump/{prog}.log';assert sha(dump.read_bytes())==inputs['/home/dombarker/project-offloads/future-version-20261111/x19/final01-work/dump/'+prog+'.log']
 oldtypes={r['name']:r for m in re.finditer(r'X19JSON (\{.*\})',dump.read_text()) for r in [json.loads(m[1])]}
 for mod in ['TypesExternal','FunsExternal']:
  raw=H/f'x7/runs/cand-ad4956469732/{prog}/aeneas/raw/{ns}/{mod}_Template.lean';txt=raw.read_text();expected=next(v for k,v in inputs.items() if k.endswith(f'/{prog}/aeneas/raw/{ns}/{mod}_Template.lean'));assert sha(raw.read_bytes())==expected
  for name in re.findall(r'^axiom\s+(\S+)',txt,re.M):
   decision=decisions[name];shared=decision['decision']=='shared';new=name if shared else ns+'.'+name
   packed=H/f'x20/joint/src/{"AspisShared" if shared else ns}/{mod}.lean';oldblock,oldline,oldstart=block(txt,name);newblock,newline,newstart=block(packed.read_text(),name)
   source=next((l.strip() for l in oldblock.splitlines() if 'Source:' in l),None)
   row=dict(program=prog,old_name=name,new_name=new,raw_template_host_path=str(raw.relative_to(H)),raw_template_sha256=sha(raw.read_bytes()),raw_template_axiom_line=oldline,raw_template_block_line=oldstart,raw_source_line=source,packaged_committed_path=E+'x20-disc/host-record/joint-sources/'+str(packed.relative_to(H/'x20/joint/src')),packaged_axiom_line=newline,packaged_block_line=newstart,raw_block_sha256=sha(oldblock.encode()),packaged_block_sha256=sha(newblock.encode()),declaration_block_identical=oldblock==newblock,raw_printed_type=oldtypes[name]['type'],x19_shared_names_path=x19_table,x19_shared_names_sha256=sha(('\n'.join(table)+'\n').encode()),x19_row=decision)
   rows.append(row);names.append(new)
assert all(r['declaration_block_identical'] for r in rows)
(D/'external-map-inputs.json').write_text(json.dumps(rows,indent=2)+'\n')
# Match X19's pretty-printer options exactly; no source/type normalization here.
code='''module
import AspisX1.FunsExternal
import AspisX2.FunsExternal
open Lean Elab Command Meta
set_option pp.fullNames true
set_option format.width 100000
run_cmd do
  let env ← getEnv
  let names : List Name := [NAMES]
  for n in names do
    let some ci := env.find? n | throwError "missing {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    logInfo m!"ROUND5_EXTERNAL {Json.compress (Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)])}"
'''.replace('NAMES',', '.join('`'+n for n in sorted(set(names))))
(D/'ExternalTypeAudit.lean.txt').write_text(code)
print('external program entries',len(rows),'unique packaged names',len(set(names)))
