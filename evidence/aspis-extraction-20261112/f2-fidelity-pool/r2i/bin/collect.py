#!/usr/bin/env python3
"""Status: target not yet established. Collect public-input evidence; exclude keys and caches."""
from pathlib import Path
import shutil,hashlib,json,re,os,csv
W=Path.home()/'project-offloads/future-version-20261111';D=W/'f2/r2i';E=D/'evidence';E.mkdir()
def copy(p,q=None):
 q=E/(q or p.relative_to(D));q.parent.mkdir(parents=True,exist_ok=True)
 if p.is_dir():shutil.copytree(p,q)
 else:shutil.copy2(p,q)
for n in ('full-runs.done','adversarial-runs.done'):assert (D/n).exists(),n
for p in D.rglob('*keypair*.json'):p.chmod(0o600)
for p in D.glob('*.log'):copy(p)
for n in ('plants','return-units','synthetic-origin','adversarial','adversarial-v2'):copy(D/n)
for n in ('gen-inputs.sha256','gen-outputs.sha256','gen-steps.txt','replay.txt','unit-replay.txt','seq.log','worst.log'):copy(D/'full'/n)
# seq/worst JSON include public states/logs and explicit compute figures.
for n in ('seq.json','worst.json'):copy(D/'full'/n)
for n in ('run-unit','run-s1'):copy(D/'full'/n)
for n in ('compare.txt','runs.txt','inputs.sha256','exe.sha256'):copy(D/'full/run-s2'/n)
for n in ('inputs.sha256','exit.txt','lean-version.txt','link.txt','link.time'):
 copy(D/'build'/n)
for p in (D/'build').glob('*.log'):copy(p)
for n in ('FROZEN_COMMIT','FROZEN_ARCHIVE_SHA256','FROZEN_TREE_SHA256'):copy(D/'tree-f75314f3394'/n)
selected=set()
for group in ('fix','extra','worst'):
 for p in (D/f'full/specs/{group}').glob('*.json'):copy(p);selected.add(p.name.removesuffix('.spec.json'))
for p in (D/'full/specs/seq').glob('*.json'):
 if int(p.name.split('-')[1]) in (0,1,2,3,4,254,255,256,257):copy(p);selected.add(p.name.removesuffix('.spec.json'))
for n in selected:
 for suffix in ('fixture','rust'):copy(D/f'full/fx/{n}.{suffix}')
 copy(D/f'full/run-s2/{n}.lean')
copy(D/'full/unit');copy(D/'full/specs/unit')
for n in ('controls.v1','standin_build.preliminary','adversarial.preliminary','f2_decode_result.preliminary.rs','adversarial_runs.v1.sh'):copy(D/'bin'/n,'history/'+n)
copy(D/'standin/src/lib.preliminary','history/standin-lib.preliminary.rs')
copy(D/'standin/Cargo.lock','standin-Cargo.lock')
copy(D/'standin/src/return.bin','return.bin')
with (E/'standin-elfs.sha256').open('w') as f:
 for p in sorted(D.glob('standin-out*/*/*.so')):f.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n')
for p in sorted(W.glob('receipts/F2R-*')):
 if p.name!='F2R-collect-1':copy(p,'receipts/'+p.name)
# Metrics from the actual replay outputs, not inherited JSON labels.
compute=[]
for p in sorted((D/'full/fx').glob('*.rust')):
 m=re.search(r'compute (\d+);',p.read_text().splitlines()[0]);assert m
 compute.append((p.stem,int(m[1])))
with (E/'replay-compute.tsv').open('w') as f:
 f.write('# Status: target not yet established\nfixture\ttransaction_compute\n')
 for n,c in compute:f.write(f'{n}\t{c}\n')
seq=[c for n,c in compute if n.startswith('seq-')];assert len(seq)==258
for p in (D/'full/specs/seq').glob('*.json'):assert json.loads(p.read_text()).get('compute_budget_limit') is None
steps=json.loads((D/'full/seq.json').read_text())['results'][0]['steps'];assert len(steps)==258
assert all(s['error'] is None and s['fits_1400000'] for s in steps)
results={}
for name in ('run-unit','run-s1','run-s2'):
 lines=(D/f'full/{name}/compare.txt').read_text().splitlines();assert all('IDENTICAL' in l for l in lines);results[name]=len(lines)
lines=(D/'adversarial-v2/run/compare.txt').read_text().splitlines();assert len(lines)==12 and all('IDENTICAL' in l for l in lines);results['adversarial']=len(lines)
results.update(status='target not yet established',seq_count=len(seq),seq_max_compute=max(seq),worst={n:c for n,c in compute if '-N' in n},footprint_bytes=sum(p.stat().st_size for p in D.rglob('*') if p.is_file()))
(E/'summary.json').write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(results,indent=2))
with (E/'outputs.sha256').open('w') as f:
 for p in sorted(E.rglob('*')):
  if p.is_file() and p.name!='outputs.sha256':f.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(E))+'\n')
