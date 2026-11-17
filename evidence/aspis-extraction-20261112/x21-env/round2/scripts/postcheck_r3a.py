# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import copy, hashlib, json, re, sys
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x21env';J=D/'joint'; G=D/'gates-r3a'
sys.path.insert(0,str(W/'x7/bin'))
from fv_package_joint_r3a_delta import check_sources, check_externals, ALLOWED

def rows(p):
 rs=[json.loads(s) for s in p.read_text().splitlines()]; assert len(rs)==len({r['name'] for r in rs});return {r['name']:r for r in rs}
def inventory(a,b):
 removed={'AspisX2.vault.withdrawal_vault_authority_v1._proof_1'}
 assert a.keys()-b.keys()==removed and not b.keys()-a.keys(),'declaration inventory changed'
 parent='AspisX2.vault.withdrawal_vault_authority_v1'
 assert ('Lean.Expr.const `'+next(iter(removed))+' ') in a[parent]['value'], 'removed auxiliary not owned by changed body'
 changed=[]
 for n in b:
  assert a[n]['type']==b[n]['type'] and a[n]['levels']==b[n]['levels'], 'type/levels changed: '+n
  if a[n]['value']!=b[n]['value']: changed.append(n)
 assert set(changed)=={'AspisX2.'+n for n in ALLOWED},'unreviewed compiled bodies: '+repr(changed)
 return changed
old=rows(G/'x20-inventory.jsonl'); new=rows(G/'x21-inventory.jsonl')
# Calibrate compiled inventory checker on an added declaration and third changed value.
plants=[]
for label in ['added-declaration','third-body','changed-type']:
 planted=copy.deepcopy(new)
 if label=='added-declaration': planted['AspisX2.X21Planted']={'name':'AspisX2.X21Planted'}
 else:
  name=next(n for n in planted if n not in {'AspisX2.'+x for x in ALLOWED})
  planted[name]['value' if label=='third-body' else 'type']+='X21_PLANTED'
 try: inventory(old,planted)
 except AssertionError as e: plants.append(label+': FIRED '+str(e))
 else: raise RuntimeError('inventory plant escaped')
changed=inventory(old,new)
# Pin accepted external names to the unchanged generated axiom templates/wrappers.
allowed={'propext','Classical.choice','Quot.sound'}
for p in (J/'src').rglob('*.lean'):
 ns=p.parent.name+'.' if p.parent.name in ['AspisX1','AspisX2'] else ''
 allowed.update(ns+n for n in re.findall(r'^axiom\s+(\S+)',p.read_text(),re.M))
def axioms(log):
 found=[]
 for content in re.findall(r'depends on axioms: \[(.*?)\]',log,re.S):
  names=[n.strip() for n in content.split(',')]
  assert all(n in allowed for n in names), 'unapproved axioms: '+repr(set(names)-allowed)
  found.extend(names)
 assert found, 'missing #print axioms results'
 return sorted(set(found))
log=(W/'receipts/X21ENV-r3a2-changed-axioms/stdout.log').read_text()
try: axioms(log+"\n'plant' depends on axioms: [sorryAx]\n")
except AssertionError: plants.append('sorryAx: FIRED')
else: raise RuntimeError('axiom plant escaped')
accepted=axioms(log)
# Source-delta checker calibration, with a temporary copy of source text only.
import shutil
P=D/'delta-plant'; shutil.copytree(J/'src',P/'src')
p=P/'src/AspisX2/Funs.lean'; text=p.read_text(); n=next(n for n in old if n.startswith('AspisX2.') and ('def '+n[len('AspisX2.'):]) in text and n[len('AspisX2.'):] not in ALLOWED)
text=text.replace('def '+n[len('AspisX2.'):], 'def X21PlantedExtra',1);p.write_text(text)
try: check_sources(P/'src',W/'x19/final03/src')
except AssertionError as e: plants.append('source inventory: FIRED '+str(e))
else: raise RuntimeError('source plant escaped')
check_sources(J/'src',W/'x19/final03/src');check_externals(D/'runs/4d5140e0925',W/'x7/runs/d634ff96a62')
result={'status':'target not yet established','plants':plants,'compiled_declarations':len(new),'removed_generated_auxiliary':'AspisX2.vault.withdrawal_vault_authority_v1._proof_1 (referenced by old changed body; array-length obligation eliminated by approved body change)','changed_values':changed,'changed_types':[],'approved_axioms':accepted,'source_delta':'PASS','external_rows':'PASS'}
(G/'postcheck.json').write_text(json.dumps(result,indent=2)+'\n')
gates=json.loads((J/'gates.json').read_text());gates['inventory_and_axioms']='PASS';(J/'gates.json').write_text(json.dumps(gates,indent=2)+'\n')
print(json.dumps(result,indent=2))
