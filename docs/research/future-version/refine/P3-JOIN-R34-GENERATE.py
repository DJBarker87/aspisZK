import json,hashlib,subprocess,base64
from pathlib import Path
out=Path('docs/research/future-version/lean/refine');rec=Path('docs/research/future-version/refine')
import sys
CHECK = '--check' in sys.argv
source_records=[]
def blob(rev,p):
 raw=subprocess.check_output(['git','show',rev+':'+p]);source_records.append(dict(revision=rev,path=p,sha256=hashlib.sha256(raw).hexdigest()));return raw
rev='ea976ef67b607cd4895de3663cc24d4e05965f87'; prefix='evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/'
plan=json.loads(blob(rev,prefix+'transfer-proof-plan.json'))
assert plan['off_nodes']==28359 and plan['off_certificate']==55431
raw=blob(rev,prefix+'transfer-settle-recording.json')
assert hashlib.sha256(raw).hexdigest()=='55f05521a34225fc7e69116b3f9cace38caedc99c13064555d8a2fdb7c3ec6f9'
recording=json.loads(raw); key='BXPm4FMDzSz9iyRui6DsMANWeSWhiQnSkRqwYCNgkVYf'
B=base64.b64decode(next(x for x in recording['pre']['accounts'] if x['key']==key)['data_base64'])
assert len(B)==56503 and hashlib.sha256(B).hexdigest()=='1f30732f887ce3bbd1bcfdeb1732a43f0461ce1061c953dce6258de98910089c'
b=B[688:]; assert len(b)==55815 and hashlib.sha256(b).hexdigest()=='bead4f8d77be4742705ff3a5748deb759f958ce3071332739059f6a3bb486d56'
def b58(s):
 alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';n=0
 for c in s:n=58*n+alphabet.index(c)
 return b'\0'*(len(s)-len(s.lstrip('1')))+n.to_bytes((n.bit_length()+7)//8,'big')
writes=[]
for f in [f'transfer-proof-upload-{i}-transaction.json' for i in range(15)]+['transfer-open-transaction.json']:
 tx=json.loads(blob(rev,prefix+f));assert tx['meta']['err'] is None
 msg=tx['transaction']['message'];keys=msg['accountKeys']
 for ix in msg['instructions']:
  if key not in [keys[a] for a in ix['accounts']]:continue
  d=b58(ix['data'])
  if len(d)<2 or d[0]!=1:continue
  start=2+d[1];offset=int.from_bytes(d[start:start+4],'little');payload=d[start+4:]
  writes.append((offset,payload))
writes.sort();cursor=0
for off,payload in writes:assert off==cursor;assert B[off:off+len(payload)]==payload;cursor+=len(payload)
assert len(writes)==16 and cursor==len(B)
fixture_raw=(rec/'r-bind/extracted-fixtures.json').read_bytes()
source_records.append(dict(path=str(rec/'r-bind/extracted-fixtures.json'),sha256=hashlib.sha256(fixture_raw).hexdigest()))
pub=bytes.fromhex(json.loads(fixture_raw)[0]['public_bytes_hex'])
assert len(pub)==1520 and hashlib.sha256(pub).hexdigest()=='56d20e1952fc1a35176502105d32c0ea55b4797fdc403d8b754225ffbc35338f'
raw=blob('12cac78c4605e422c6b91f1ed60983b245900976','evidence/aspis-extraction-20261112/f1-fidelity-verifier/r2ib/results/runs/s1/program/transfer-settle.lean.digests')
assert hashlib.sha256(raw).hexdigest()=='cc5f575e8a9ba98daa634ca42a6b2b128ae5e224c0dfe3d7a57ac138611e0453'
rows=[]
for line in raw.decode().splitlines():
 x,y=line.split('\t');rows.append(([bytes.fromhex(p) for p in x.split(',')],bytes.fromhex(y)))
assert len(rows)==1081 and len(set(b''.join(ps) for ps,o in rows))==1081
assert all(len(o)==32 for ps,o in rows)
# Validate every nonliteral reconstruction used by the emitted Lean generator.
assert b''.join(rows[0][0])==b'UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:P3'+b'\0'+len(pub).to_bytes(4,'little')+pub+b[16:48]
assert b''.join(rows[1][0])==rows[0][1]+bytes([0,160,0,0,0,0,0])
assert b''.join(rows[2][0])==rows[1][1]+b'\1'
assert b''.join(rows[3][0])==rows[1][1]+b'\2'
assert b''.join(rows[136][0])==bytes([16,113])+b[18375:18855]+b[18983:19015]
path=[];cur=rows[136][1]
for k in range(14):
 i,ps,o=next((i,ps,o) for i,(ps,o) in enumerate(rows) if len(ps)==3 and ps[0]==b'\x12' and cur in ps[1:]);slot=ps[1:].index(cur);sib=ps[2-slot];off=b.find(sib);assert off>=0
 path.append(dict(pair=i,slot=slot,sibling_offset=off,previous=136 if k==0 else path[-1]['pair']));cur=o

def lit(x):
 return '('+' ++ '.join('octets ['+','.join(map(str,x[a:a+128]))+']' for a in range(0,len(x),128))+')' if x else '[]'
def emit(p,s):
 if CHECK: assert p.read_text()==s, str(p)+' differs from regeneration'
 else: p.write_text(s)
def write(n,s): emit(out/(n+'.lean'),s)
head='set_option autoImplicit false\nnamespace AspisRefine.Pinned\nopen AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames\n'
end='end AspisRefine.Pinned\n'
write('AspisPinnedByteData','''import R1PublicInitFrame
import AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def octets (ns : List Nat) : Bytes := ns.map (fun n => ⟨n % 256, Nat.mod_lt _ (by omega)⟩)
def byteState (bs : Bytes) : State := fun i => bs[i.val]?.getD 0
theorem octets_length (ns : List Nat) : (octets ns).length = ns.length := List.length_map _
theorem byteState_bytes (bs : Bytes) (h : bs.length = 32) : bytes (byteState bs) = bs := by
  apply List.ext_getElem
  · simpa only [bytes, List.length_ofFn] using h.symm
  · intro i hi hj
    simp only [bytes, List.getElem_ofFn, byteState]
    exact List.getElem?_eq_getElem hj ▸ rfl
#print axioms byteState_bytes
end AspisRefine.Pinned
''')
write('AspisPinnedPublic','import AspisPinnedByteData\n'+head+'def publicBytes : Bytes := '+lit(pub)+'\ndef root : State := byteState ('+lit(b[16:48])+')\ntheorem publicBytes_length : publicBytes.length = 1520 := by\n  simp only [publicBytes, List.length_append, octets_length, List.length_cons, List.length_nil]\ntheorem root_bytes : bytes root = '+lit(b[16:48])+' := byteState_bytes _ (by rfl)\n'+end)
# split at every relevant slice endpoint, bounded by 1024 bytes
cuts={0,16,48,len(b),18375,18855,18983,19015}
for p in path:cuts.update([p['sibling_offset'],p['sibling_offset']+32])
cs=sorted(cuts);points=[0]
for a,z in zip(cs,cs[1:]):points.extend(range(a+1024,z,1024));points.append(z)
segs=list(zip(points,points[1:]));names=[]
for j,(a,z) in enumerate(segs): names.append(f'segment{j:03}')
for group in range((len(segs)+7)//8):
 s='import AspisPinnedPublic\n'+head
 for j in range(group*8,min(len(segs),(group+1)*8)):
  a,z=segs[j];expr='bytes root' if (a,z)==(16,48) else lit(b[a:z]);s+=f'-- stored proof [{a},{z})\ndef {names[j]} : Bytes := {expr}\ntheorem {names[j]}_length : {names[j]}.length = {z-a} := '+('bytes_length root' if (a,z)==(16,48) else 'by\n  simp only ['+names[j]+', List.length_append, octets_length, List.length_cons, List.length_nil]')+'\n'
 write(f'AspisPinnedProof{group:02}',s+end)
def cat(ns):return ' ++ '.join(ns+['[]'])
s=''.join(f'import AspisPinnedProof{i:02}\n' for i in range((len(segs)+7)//8))+head
s+='attribute [local irreducible] '+ ' '.join(names)+'\n'
s+='def proofSegments : List Bytes := ['+','.join(names)+']\n'
s+='def proofBytes : Bytes := proofSegments.flatten\n'
s+='theorem proofBytes_length : proofBytes.length = 55815 := by\n  change proofSegments.flatten.length = 55815\n  rw [List.length_flatten]\n  simp only [proofSegments, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, '+', '.join(n+'_length' for n in names)+']\n  omega\n'
selected=[(16,32),(18375,480),(18983,32)]+[(p['sibling_offset'],32) for p in path]
for a,size in selected:
 j=next(j for j,(x,z) in enumerate(segs) if x==a and z==a+size)
 s+=f'def before{a} : Bytes := (['+','.join(names[:j])+'] : List Bytes).flatten\n'
 s+=f'def after{a} : Bytes := (['+','.join(names[j+1:])+'] : List Bytes).flatten\n'
 s+=f'theorem split{a} : proofBytes = before{a} ++ {names[j]} ++ after{a} := by\n'
 s+=f'  have spine : proofSegments = ['+','.join(names[:j])+f'] ++ {names[j]} :: ['+','.join(names[j+1:])+'] := by rfl\n'
 s+=f'  exact (congrArg List.flatten spine).trans (by\n    rw [List.flatten_append, List.flatten_cons]\n    exact (List.append_assoc _ _ _).symm)\n'
 s+=f'theorem before{a}_length : before{a}.length = {a} := by\n  unfold before{a}\n  rw [List.length_flatten]\n  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, '+', '.join(n+'_length' for n in names[:j])+']\n  omega\n'
write('AspisPinnedProofData',s+end)
# reconstruct first four requests symbolically, using the public frame and preceding replies
special={0:'AspisR1.PublicInitFrame.frame publicBytes root',1:'bytes reply0000 ++ [0,160,0,0,0,0,0]',2:'bytes reply0001 ++ [1]',3:'bytes reply0001 ++ [2]'}
# a path parent's literal address is reconstructed from literal children (not SHA evaluated)
for p in path:
 i=p['pair'];a=p['sibling_offset'];j=next(j for j,(x,z) in enumerate(segs) if x==a and z==a+32)
 sibling=f'byteState {names[j]}';prev=f'reply{p["previous"]:04}'
 l,r=(prev,sibling) if p['slot']==0 else (sibling,prev)
 assert b''.join(rows[i][0]) == bytes([18]) + (rows[p['previous']][1]+b[a:a+32] if p['slot']==0 else b[a:a+32]+rows[p['previous']][1])
 special[i]=f'AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children ({l}) ({r}))'
# leaf 136 request is linked to exact proof segments
pay=names[next(j for j,(a,z) in enumerate(segs) if a==18375 and z==18855)];salt=names[next(j for j,(a,z) in enumerate(segs) if a==18983 and z==19015)]
special[136]=f'[16,113] ++ {pay} ++ {salt}'
# declare one pair per module? group32 with dependency imports for prior path refs; use sequential chain of all groups
for g in range(34):
 s='import '+(f'AspisPinnedPairs{g-1:02}' if g else 'AspisPinnedProofData')+'\nimport OracleDecisionMultiTree\n'+head
 for i in range(32*g,min(len(rows),32*(g+1))):
  ps,o=rows[i];s+=f'def reply{i:04} : State := byteState ({lit(o)})\n'
  s+=f'def request{i:04} : Bytes := {special.get(i,lit(b"".join(ps)))}\n'
  s+=f'def pair{i:04} : Bytes × State := (request{i:04},reply{i:04})\n'
 ns=[f'pair{i:04}' for i in range(32*g,min(len(rows),32*(g+1)))];s+=f'def pairs{g:02} : List (Bytes × State) := ['+','.join(ns)+']\n'
 for i,n in enumerate(ns):s+=f'theorem {n}_mem : {n} ∈ pairs{g:02} := by\n  unfold pairs{g:02}\n  exact '+('List.mem_cons.mpr (Or.inr ('*i)+'List.mem_cons.mpr (Or.inl rfl)'+('))'*i)+'\n'
 write(f'AspisPinnedPairs{g:02}',s+end)
s='import AspisPinnedPairs33\nimport AspisPinnedProgramAgreement\n'+head
s+='def recordedPairs : List (Bytes × State) := '+cat([f'pairs{g:02}' for g in range(34)])+'\ndef RecordedAgreement (H : Bytes → State) : Prop := PinnedProgramAgreement.Agrees recordedPairs H\n'
for g in range(34):
 s+=f'theorem pairs{g:02}_subset {{p : Bytes × State}} (h : p ∈ pairs{g:02}) : p ∈ recordedPairs := by\n  simp only [recordedPairs, List.mem_append, List.not_mem_nil, or_false]\n  exact '+('Or.inl ('*(33-g))+('h' if g==0 else 'Or.inr h')+(')'*(33-g))+'\n'
for i in [0,1,2,3,136]+[p['pair'] for p in path]:s+=f'theorem answer{i:04} (H : Bytes → State) (h : RecordedAgreement H) : H request{i:04} = reply{i:04} := h _ (pairs{i//32:02}_subset pair{i:04}_mem)\n'
s+='theorem recordedPairs_length : recordedPairs.length = 1081 := by\n  simp only [recordedPairs, List.length_append, List.length_nil, List.length_cons, '+', '.join(f'pairs{g:02}' for g in range(34))+']\n'
s+='#print axioms recordedPairs_length\n#print axioms answer0000\n#print axioms answer0437\n';write('AspisPinnedManifest',s+end)
manifest={'proof_sha256':hashlib.sha256(b).hexdigest(),'statement_sha256':hashlib.sha256(pub).hexdigest(),'pair_count':len(rows),'distinct_addresses':len(set(b''.join(ps) for ps,o in rows)),'path':path,'segments':[{'name':n,'start':a,'end':z,'sha256':hashlib.sha256(b[a:z]).hexdigest()} for n,(a,z) in zip(names,segs)],'pairs':[{'index':i,'address_sha256':hashlib.sha256(b''.join(ps)).hexdigest(),'reply_hex':o.hex()} for i,(ps,o) in enumerate(rows)]}
manifest['proof_relative_offsets']={'nodes':28359,'certificate':55431,'uploaded_buffer_prefix':688,'buffer_nodes':29047,'buffer_certificate':56119}
manifest['source_records']=source_records
manifest['upload_writes']=[dict(offset=a,length=len(x),sha256=hashlib.sha256(x).hexdigest()) for a,x in writes]
emit(rec/'P3-JOIN-R34-DATA.json',json.dumps(manifest,indent=2)+'\n')
print('checked' if CHECK else 'emitted',len(segs),'segments and 34 pair modules')
