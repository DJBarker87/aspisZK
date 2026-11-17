from pathlib import Path
import subprocess,json,hashlib,re,tarfile
R=Path('docs/research/future-version/refine/rebuild-x20/round8'); D=Path('/tmp/rebuild-x20-round8');D.mkdir(exist_ok=True)
rev=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
paths=subprocess.check_output(['git','diff','--name-only','ac47293cd0f',rev,'--','docs/research/future-version/lean'],text=True).splitlines()
landing=json.loads(Path('docs/research/future-version/refine/RR-LEAN-ROUND28-FINAL.json').read_text()); attempts=json.loads(Path('docs/research/future-version/refine/RR-LEAN-ROUND28-COMPILES.json').read_text())
order=['AdversaryBudget','MemoPaidMass','SemanticPaid','ResidualJoin','VerifierPrefixMass']; rows=[]
for suffix in order:
 m='AspisRR28'+suffix;p='docs/research/future-version/lean/refine/'+m+'.lean';assert p in paths
 b=subprocess.check_output(['git','show',rev+':'+p]);h=hashlib.sha256(b).hexdigest();l=next(x for x in landing if x['file']==m+'.lean');assert h==l['sha256']
 a=next(x for x in attempts if x['attempt']==l['successful_attempt']);assert a['source_sha256']==h and int(a['exit'])==0
 assert not re.search(rb'\b(sorry|admit|axiom|native_decide|ofReduceBool)\b',b)
 out=D/'src'/(m+'.lean');out.parent.mkdir(exist_ok=True);out.write_bytes(b)
 rows.append(dict(module=m,path=p,source_sha256=h,imports=re.findall(r'^import (\S+)',b.decode(),re.M),landing_attempt=a['attempt'],landing_stdout=a['receipt']['stdout.log'],print_count=len(re.findall(rb'^#print axioms ',b,re.M))))
assert len(paths)==len(rows)
plan=dict(revision=rev,upstream=subprocess.check_output(['git','rev-parse','origin/future-version'],text=True).strip(),previous_frozen='ac47293cd0f8a503795a45c21b711a23f72e7fc2',modules=rows,review='Symbolic structural inductions and named bounds; no generated recurrence cells or large concrete reductions. No theorem/model/hypothesis edits. All five files match successful landing hashes.')
(R/'plan.json').write_text(json.dumps(plan,indent=2)+'\n');(D/'plan.json').write_text(json.dumps(plan))
with tarfile.open(D/'input.tar.gz','w:gz') as t:
 t.add(D/'src',arcname='src');t.add(D/'plan.json',arcname='plan.json')
print(rev,[(r['module'],r['print_count']) for r in rows])
