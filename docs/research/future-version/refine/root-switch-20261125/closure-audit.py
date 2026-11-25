#!/usr/bin/env python3
"""Audit full project dependency source hashes against the accepted experiment."""
from pathlib import Path
import json,subprocess,hashlib,collections
O=Path('docs/research/future-version/refine/root-switch-20261125');E=Path(__import__('sys').argv[1]);plan=json.loads((O/'FOCUSED-PLAN.json').read_text());proc=subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def blob(rev,p):
 proc.stdin.write((rev+':'+p+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split()
 if len(h)!=3:return None
 b=proc.stdout.read(int(h[2]));proc.stdout.read(1);return b

def sha(b):return hashlib.sha256(b).hexdigest() if b is not None else None
basehash=json.loads((E/'E-S1-FINGERPRINTS.json').read_text())['source_hashes'];output=[];mismatch=[]
for label,rev in [('S1','5cc3a4f02447'),('S2','d6c7451ac875'),('S3','139ee4df0a71')]:
 targets={r['module'] for r in json.loads((E/('E-plan.json' if label=='S1' else 'E-'+label+'-plan.json')).read_text())}
 graph=plan['graph'] if label=='S1' else json.loads((E/('E-'+label+'-graph.json')).read_text());mapping=plan['mapping'] if label=='S1' else json.loads((E/('E-'+label+'-sources.json')).read_text())
 seen=set();todo=list(targets)
 while todo:
  n=todo.pop()
  if n in seen or n not in mapping:continue
  seen.add(n);todo+=graph.get(n,[])
 accepted={r['module']:r for r in __import__('csv').DictReader((O/'EVIDENCE.tsv').open(),delimiter='\t') if r['set']==label}
 for n in sorted(seen):
  p=plan['mapping'].get(n,mapping[n]);bh=plan['sha256'].get(n) or sha(blob('HEAD',p));expected=basehash.get(n) if label=='S1' else sha(blob(rev,mapping[n]))
  if n in accepted:expected=accepted[n]['scratch sha256']
  elif label!='S1' and n in basehash:
   old=blob('5cc3a4f02447',mapping[n]);frozen=blob(rev,mapping[n]);
   if frozen==old:expected=basehash[n]
  if bh!=expected:mismatch.append({'set':label,'module':n,'branch_sha256':bh,'scratch_sha256':expected,'target':n in targets})
 output.append({'set':label,'project_import_closure':len(seen),'mismatches':sum(r['set']==label for r in mismatch)})
proc.stdin.close();proc.wait();d={'sets':output,'mismatches':mismatch,'method':'All project dependencies reachable from measured cones; S1 accepted full source map, S2/S3 pinned source plus inherited S1 edits and final accepted module hashes. Packages are reused from the accepted environment, not freshly rebuilt.'};(O/'IMPORT-CLOSURE-AUDIT.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps(d,indent=2))
