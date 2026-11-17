"""Classify retained failed attempts without launching any work."""
from pathlib import Path
import json,subprocess,hashlib,re
rec=Path(__file__).parent;rs=json.loads((rec/'P3-JOIN-R43-COMPILES.json').read_text());rows=[]
for r in rs:
 if r['exit']==0:continue
 mod=Path(r['target']).stem;path='docs/research/future-version/lean/refine/'+mod+'.lean';reported=r['source_revision']
 def matches(rev):
  p=subprocess.run(['git','show',rev+':'+path],capture_output=True)
  return p.returncode==0 and hashlib.sha256(p.stdout).hexdigest()==r['sha256']
 valid=matches(reported);actual=reported
 if not valid:
  candidates=subprocess.check_output(['git','log','--format=%H','HEAD','--',path],text=True).splitlines()
  actual=next(rev for rev in candidates if matches(rev))
 out=r['receipt_files'].get('stdout.log','')
 errors=re.findall(r'^.*error(?:\([^\n]*?\))?:.*$',out,re.M)
 rows.append(dict(attempt=r['attempt'],target=r['target'],exit=r['exit'],sha256=r['sha256'],reported_source_revision=reported,reported_revision_hash_matches=valid,source_revision_verified_by_hash=subprocess.check_output(['git','rev-parse',actual],text=True).strip(),errors=errors[:30],memory_events=r['receipt_files'].get('memory_events'),accepted=False))
assert len([r for r in rows if not r['reported_revision_hash_matches']])==1
result=dict(policy='Failed attempts are retained, never accepted proof or accepted axiom audits. None installed an overlay object.',failures=rows,
 procedural_exception='PARSE-r43-reader-4 relaunched the earlier failed reader bytes after a transfer failed. Its requested revision was inaccurate; the source hash identifies the committed earlier variant. It is not accepted validation. The launcher now requires a committed-source hash/revision manifest before every compile.',
 mathematical_failures='No counterexample to the requested final check was found. Failed elaborations exposed missing imports, finite-index/branch normalization, whole-expression reduction, carry alias matching, duplicate opacity aliases, and proof syntax. Replacements use named symbolic predecessors, finite projection lemmas, and bounded shapes. No memory cap or elaborator/kernel limit was raised.')
(rec/'P3-JOIN-R43-FAILURES.json').write_text(json.dumps(result,indent=2)+'\n')
print(len(rows),'failed attempts retained; one stale-source procedural exception; no accepted failures')
