from pathlib import Path
import re,json
root=Path('docs/research/future-version'); out={}
files=[root/'refine/P3-JOIN-R18-STATEMENTS.txt',root/'refine/P0-ABS-R7-DRAFTS.json',root/'refine/P1-ACC-ROUND12-AXIOMS.json',root/'refine/P0-ENV.md']
required=['AspisRefine.Stage2.rust_failure_bound_oca_six_ctx','AspisRefine.Stage2.deployed_acceptance_oca_six','AspisRefine.Join.hfirst_oca_proved','AspisRefine.Pool.terminal_process_final_step','AspisR33.FailureBoundModel.failure_bound40P_model','AspisR33.FailureBoundModel.failure_le_per_query_model']
for f in files:
 text=f.read_text();strings=[text]
 if f.suffix=='.json':
  data=json.loads(text)
  def walk(d):
   if isinstance(d,str):strings.append(d)
   elif isinstance(d,list):
    for x in d:walk(x)
   elif isinstance(d,dict):
    for k,v in d.items():
     if k in required and isinstance(v,list) and all(isinstance(x,str) for x in v):out[k]=dict(record=str(f),axioms=sorted(v))
     walk(v)
  walk(data)
 for s in strings:
  for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s):
   if m[1] in required or m[1].startswith('AspisR33.Correspondence.'):out[m[1]]=dict(record=str(f),axioms=sorted(x.strip() for x in m[2].split(',') if x.strip()))
print('baseline sets:',len(out));assert set(required)<=set(out),set(required)-set(out)
Path('/tmp/rebuild-x20/axioms-baselines.json').write_text(json.dumps(out,indent=2))
