#!/usr/bin/env python3
"""Status: target not yet established. New input bytes derived from F2R specs."""
import copy,json
from pathlib import Path
W=Path.home()/'project-offloads/future-version-20261111'
D=W/'f2-r3a'; B=W/'f2/r2i/full/specs'
out=D/'extension/specs';out.mkdir(parents=True,exist_ok=True)
def load(p): return json.loads(p.read_text())
def save(s,name,change):
 s['name']=name;s['source']={'origin':'F2R3A byte extension of F2R fixtures','change':change}
 (out/(name+'.spec.json')).write_text(json.dumps(s,indent=2)+'\n')
s=load(B/'seq/seq-257-forest-checkpoint.spec.json')
keys=[a['key'] for a in s['instruction']['accounts'][1:9]]
lanes={a['key']:a for a in s['accounts'] if a['key'] in keys}
# Preserve every lane's identity, PDA bump, binding and ownership. Change only
# its tree image (offset 80), using already-recorded empty/occupied tree bytes.
empty=bytes.fromhex(lanes[keys[0]]['data_hex'])[80:]
occupied=bytes.fromhex(lanes[keys[2]]['data_hex'])[80:]
for n in range(9):
 t=copy.deepcopy(s)
 for a in t['accounts']:
  if a['key'] in keys:
   i=keys.index(a['key']);a['data_hex']=(bytes.fromhex(a['data_hex'])[:80]+(occupied if i<n else empty)).hex()
 save(t,f'checkpoint-occupied-{n}',f'first {n} of 8 lanes carry the recorded occupied lane-2 tree; remaining trees empty')
# All six successful head80 withdrawals: canonical, wrong (xor 1), and zero
# authority hints. Authority hint is the third byte of the final four bytes.
for p in sorted((B/'worst').glob('withdrawal-*.spec.json')):
 for label in ('canonical','wrong','zero'):
  t=load(p);b=bytearray.fromhex(t['instruction']['data_hex']);old=b[-2]
  if label=='wrong': b[-2]^=1
  if label=='zero': b[-2]=0
  t['instruction']['data_hex']=b.hex()
  # Canonical variants also change slot, making their input bytes new.
  t['slot']+=1
  save(t,f"{p.name.removesuffix('.spec.json')}-hint-{label}",f'authority hint {old} -> {b[-2]}; slot +1; other bytes retained')
print('generated',len(list(out.glob('*.spec.json'))),'new specs')
