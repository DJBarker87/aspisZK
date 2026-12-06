#!/usr/bin/env python3
"""Read the retained native challenge bytes; emit data, never arithmetic proofs."""
import hashlib,json,pathlib,struct
E=pathlib.Path(__file__).resolve().parents[1]
raw=(E/'cert/r007/issued-challenges.bin').read_bytes()
m=json.loads((E/'cert/r007/EXPORT.json').read_text())
entry=next(x for x in m['files'] if x['file']=='issued-challenges.bin')
assert len(raw)==entry['bytes']==680 and hashlib.sha256(raw).hexdigest()==entry['sha256']
a=struct.unpack('<170I',raw)
assert all(x<2147483647 for x in a[:148])
assert all(x<2**18 for x in a[148:])
def qm(v):return 'qm '+' '.join(map(str,v))
def wide(v):return '⟨'+qm(v[:4])+', '+qm(v[4:])+'⟩'
s=['import SatFields','','namespace PTOP.Satisfier.Payment','',
   '/-- Canonical four-limb decoding, in native little-endian tower order. -/',
   'def qm (a b c d : Nat) : F := ⟨⟨a,b⟩,⟨c,d⟩⟩','']
for i in range(29):s.append(f'def issuedQ{i} : F := {qm(a[4*i:4*i+4])}')
for i in range(4):s.append(f'def issuedE{i} : E := {wide(a[116+8*i:124+8*i])}')
s+=['def issuedQueries : List Nat := ['+','.join(map(str,a[148:]))+']',
    '', 'end PTOP.Satisfier.Payment','']
(E/'lean/SatIssuedData.lean').write_text('\n'.join(s))
print('Emitted 29 four-limb values, four wide values, and 22 queries from retained hash-checked bytes')
