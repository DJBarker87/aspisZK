"""Generator/manifest checks only. No Lean replay or runtime rerun."""
from pathlib import Path
import subprocess,hashlib,json,re
rec=Path(__file__).parent;src=rec.parent/'lean/refine';root=Path.cwd()
files=list(src.glob('AspisPinnedProduct*.lean'))+[src/'AspisPinnedFinalProduct.lean'];before={p:p.read_bytes() for p in files}
# Duplicate entries in an explicit simp-only set are the sole accepted style
# difference. Preserve accepted source bytes and their receipts in every case.
def normalize(b):
 s=b.decode()
 def dedup(m):return 'simp only ['+','.join(dict.fromkeys(x.strip() for x in m[1].split(',')))+']'
 return re.sub(r'simp only \[([^\n]*)\]',dedup,s)
commands=[];differences=[]
try:
 cmd=['python3',str(rec/'P3-JOIN-R43-GENERATE.py'),'--check'];r=subprocess.run(cmd,capture_output=True,text=True);commands.append(dict(command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr));assert r.returncode==0
 for step in ['SHAPES','QUERIES','ASSEMBLE','CIRCLES','GROUPS','POINTS','INDEX-PROOFS']:
  cmd=['python3',str(rec/f'P3-JOIN-R43-{step}.py')];r=subprocess.run(cmd,capture_output=True,text=True);commands.append(dict(command=cmd,exit=r.returncode,stdout=r.stdout,stderr=r.stderr));assert r.returncode==0
 for p,b in before.items():
  if p.read_bytes()!=b:
   assert normalize(p.read_bytes())==normalize(b),'Unexpected regeneration difference: '+str(p)
   differences.append(p.name)
finally:
 for p,b in before.items():
  if p.read_bytes()!=b:
   t=p.with_suffix('.lean.check-new');t.write_bytes(b);t.replace(p)
assert all(p.read_bytes()==b for p,b in before.items())
# The ordinary generated chunks contain single fixed eight-limb operations.
# Structural chunks simplify only finite indices and named symbolic rules.
bad=[]
for p in files:
 text=p.read_text()
 if re.search(r'\bsorry\b|\badmit\b|native_decide|ofReduceBool|^\s*(?:private\s+)?axiom\s',text,re.M):bad.append(p.name)
assert not bad,bad
original='ea976ef67b607cd4895de3663cc24d4e05965f87:evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/transfer-settle-recording.json'
data=subprocess.check_output(['git','show',original])
row=dict(commands=commands,source_revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
  numeric_generator='Exact --check comparison; accepted prefix source style is preserved from 1c10ebb79b6.',
  structural_generators='Equivalent regeneration check; differences may only be duplicate identifiers in explicit simp-only sets. All accepted source bytes were restored unchanged.',
  equivalent_style_differences=differences,source_hashes={p.name:hashlib.sha256(b).hexdigest() for p,b in before.items()},
  prohibited_constructs=bad,input_artifact=original,input_sha256=hashlib.sha256(data).hexdigest(),
  f1b_measurement_receipt='P3-JOIN-R35-F1B.json; F1B-program-1; MEASURED, not proved; not rerun',
  next_consumer='AspisRefine.PinnedArithmetic.pinned_input_final_product_of_recorded',
  resource_gate='Every compile uses FV_CAP_G=8 fv_slot.sh; 6 GiB MemoryHigh, 8 GiB MemoryMax, swap 0; HOLD checked before every launch; at most one lane scope.')
(rec/'P3-JOIN-R43-PREFLIGHT.json').write_text(json.dumps(row,indent=2)+'\n')
print('Numeric exact check and structural equivalent regeneration passed;',len(files),'source hashes preserved')
