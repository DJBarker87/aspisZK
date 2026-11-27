#!/usr/bin/env python3
"""Bind the new full native semantic-public export; perform no field arithmetic."""
import hashlib,json,pathlib,struct
E=pathlib.Path(__file__).resolve().parents[1]
r=E/'cert/r009'
m=json.loads((r/'EXPORT.json').read_text())
e=next(x for x in m['files'] if x['file']=='semantic-public.json')
raw=(r/e['file']).read_bytes();assert len(raw)==e['bytes'] and hashlib.sha256(raw).hexdigest()==e['sha256']
p=json.loads(raw);src=p['live_snapshot'];dst=p['candidate_afterstate']
assert p['variant']=='PrivateTransfer' and p['withdrawal_amount'] is None and p['destination'] is None
# Independently reserialize the exact Rust declaration order, including flags.
def words(v):
 assert all(0<=x<2147483647 for x in v)
 return b''.join(struct.pack('<I',x) for x in v)
serialized=(b'\0'+words(p['anchor'])+words(p['nullifier'])+words([p['asset_id']])+b'\1'+words(p['recipient'])+
 words(p['change'])+b'\0'+struct.pack('<Q',src['next_pair_index'])+
 b''.join(words(d) for d in src['frontier'])+words(dst['next_root'])+
 b''.join(words(d) for d in dst['next_frontier'])+bytes(p['pool'])+bytes(p['deployment_domain'])+b'\0')
assert serialized==(r/'public.bin').read_bytes()==(E/'cert/r007/public.bin').read_bytes()
s=['import SatDegreeCore','import SatFields','','noncomputable section',
 'namespace PTOP.Satisfier.Payment','open Aeneas Aeneas.Std ProverAspis','set_option autoImplicit false','']
def array(name,vs,typ,kind):
 assert len(vs)<=32
 size=len(vs)
 vals=[f'{v}#{kind}' for v in vs] if kind else vs
 s.extend([f'def {name} : Array {typ} {size}#usize :=',
           f'  Array.make {size}#usize ['+','.join(vals)+'] (by decide)',''])
for name,v in [('spPool',p['pool']),('spDeployment',p['deployment_domain'])]:array(name,v,'U8','u8')
for name,v in [('spAnchor',p['anchor']),('spNullifier',p['nullifier']),('spRecipient',p['recipient']),
               ('spChange',p['change']),('spSourceRoot',src['current_root']),('spNextRoot',dst['next_root'])]:array(name,v,'aspis_core.field.M31','u32')
for prefix,frontier in [('spBefore',src['frontier']),('spAfter',dst['next_frontier'])]:
 for i,d in enumerate(frontier):array(f'{prefix}{i}',d,'aspis_core.field.M31','u32')
 array(prefix,[f'{prefix}{i}' for i in range(20)],'(Array aspis_core.field.M31 8#usize)',None)
s+=['def semanticPublic : I3.DigestPublic where',
 '  variant := .PrivateTransfer','  pool := spPool','  deployment_domain := spDeployment',
 '  anchor := spAnchor','  nullifier := spNullifier',f'  asset_id := {p["asset_id"]}#u32',
 '  recipient := some spRecipient','  change := spChange','  withdrawal_amount := none','  destination := none',
 '  transition := { live_snapshot := {', '    pool := spPool','    deployment_domain := spDeployment',
 f'    sequence := {src["sequence"]}#u64',f'    next_pair_index := {src["next_pair_index"]}#u64',
 '    current_root := spSourceRoot','    frontier := spBefore },',
 f'    candidate_afterstate := {{ next_pair_index := {dst["next_pair_index"]}#u64,',
 '      next_root := spNextRoot, next_frontier := spAfter } }','',
 '/-- The actual emitted terminal polynomial attached to the fixture public record. -/',
 'def terminal := I3.terminal40 (I3.terminalTransport42 base (I3.canonicalEmbedding42 base)) semanticPublic','',
 'theorem semantic_index : semanticPublic.transition.live_snapshot.next_pair_index.val = 0 := by rfl',
 'theorem semantic_variant : semanticPublic.variant = .PrivateTransfer := by rfl','',
 '#print axioms terminal','#print axioms semantic_index','#print axioms semantic_variant',
 'end PTOP.Satisfier.Payment','end','']
(E/'lean/SatSemanticData.lean').write_text('\n'.join(s))
(E/'cert/SEMANTIC-BINDING.json').write_text(json.dumps({'semantic_public_sha256':e['sha256'],
 'public_bytes_sha256':hashlib.sha256(serialized).hexdigest(),'bytes':len(serialized),
 'source_snapshot_index':src['next_pair_index'],'afterstate_index':dst['next_pair_index'],
 'result':'full native public data reserializes to the retained proof public bytes; scan record'},indent=2)+'\n')
print('Emitted full semantic public record and terminal; reserialization matches retained 1520-byte input')
