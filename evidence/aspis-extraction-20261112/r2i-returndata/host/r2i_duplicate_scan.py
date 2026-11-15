#!/usr/bin/env python3
"""Status: target not yet established. Reuse EFX duplicates unchanged, on new externals.
The only extra effect classification is the decision-B combined CPI/output boundary.
No inventory or source-model fidelity conclusion follows from a silent bounded scan.
"""
import csv,json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import audit
run,out=map(Path,sys.argv[1:]);out.mkdir(parents=True,exist_ok=True)
effects=[]
for p in ['verifier','pool']:
 for row in csv.DictReader((run/p/'externals.tsv').open(),delimiter='\t'):
  kind,_,_=audit.classify(row)
  if 'invoke_for_return_data_v1' in row['lean_name']:kind='changes'
  effects.append(dict(program=p,lean_name=row['lean_name'],kind=kind))
plant=out/'duplicate-boundary-plant.lean'
plant.write_text('''/-- [aspis_pool::r2i_duplicate_plant]:
    Source: 'programs/aspis-pool/src/account_write.rs', lines 192:1-200:1 -/
def r2i_duplicate_plant := do
  let before ← account_write.invoke_for_return_data_v1 ix infos
  let value ← account_write.invoke_for_return_data_v1 ix infos
  match before with
  | none => ok value
  | some _ => ok value
''')
planted=audit.duplicates(plant,effects,'pool')
assert len(planted)==1,planted
result={'status':audit.STATUS,'planted':planted,'unmodified':{}}
for p,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 result['unmodified'][p]=audit.duplicates(run/p/'aeneas/raw'/ns/'Funs.lean',effects,p)
(out/'duplicate-scan.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
assert all(not x for x in result['unmodified'].values())
