#!/usr/bin/env python3
import pathlib,json,hashlib,re
def put(p, text):
 q=p.with_name(p.name+'.new');q.write_text(text);q.replace(p)
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/bind';out=[]
for line in (L/'records/compiles.jsonl').read_text().splitlines():
 d=json.loads(line);r=W/'receipts'/d['attempt']
 for f in ['time.log','limits.txt','exit','scope_wall','cgroup_memory_peak','memory_events','admission.log']:
  d['receipt_'+f if f=='exit' else f]=(r/f).read_text() if (r/f).exists() else 'MISSING'
 stdout=(r/'stdout.log').read_text();d['axioms_output']='\n'.join(re.findall(r"'[^']+' (?:depends on axioms: \[[^]]*\]|does not depend on any axioms)",stdout))
 d['errors']='\n'.join(x for x in stdout.splitlines() if 'error' in x.lower());out.append(d)
put(L/'records/compile-receipts.json', json.dumps(out,indent=2)+'\n')
put(L/'records/input-hashes.json', json.dumps({str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [W/'p0/env/r33-import-graph.tsv',W/'x6/run/result.tsv',W/'p0/env/compiles.jsonl']},indent=2)+'\n')
print(len(out),'receipts')
