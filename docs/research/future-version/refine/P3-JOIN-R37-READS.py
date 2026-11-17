"""Attach final-certificate arithmetic operands to the stored proof supplier.
Each source read is at most 64 bytes and uses the accepted segment certificates.
--check validates all generated files exactly.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text();segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
exec(old[old.index('def read_parts('):old.index('# Leaves are linked')])
def lit(bs):return 'AspisRefine.Pinned.octets ['+','.join(map(str,bs))+']'
data=json.loads((rec/'P3-JOIN-R37-FINAL-DATA.json').read_text());mods=[]
for i,d in enumerate(data['rounds']):
 stem=d['name'];a=d['certificate_offset'];s=f'import AspisPinnedArithmetic{stem}\nimport AspisPinnedSegmentReads\nimport AspisHonestCertificate\n'+head
 s+='open AspisR1 OraclePortCompactDraft\nopen AspisRefine.Pinned AspisRefine.PinnedCertificates\n'
 s,parts=gen_read(s,stem+'Payload',a,64,lambda x,y:lit(b[x:y]))
 s+=f'theorem {stem}StoredPayload : slice proofBytes {a} 64 = AspisR33.claimsPayload {stem}Constant {stem}Quadratic := by\n'
 for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+64-y}]\n'
 s+='  rw ['+', '.join(stem+f'PayloadPart{k}' for k in range(len(parts)))+']\n  rfl\n'
 s+=f'''theorem {stem}Supplier : pinnedInput.proof {34+i} =
    AspisR33.claimsMessage {stem}Constant {stem}Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed {34+i} = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : ({34+i}:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ ({34+i}:Nat)<33),ite_eq_right (by omega : ({34+i}:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes {i})]
  change framed (slice proofBytes {a} 64) = _
  rw [{stem}StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem {stem}StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof {34+i}) =
    some ({stem}Constant,{stem}Quadratic) := by
  rw [{stem}Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms {stem}StoredPayload
#print axioms {stem}Supplier
#print axioms {stem}StoredDecode
'''
 m='AspisPinnedFinalRead'+f'{i:02}';emit(m,s+end);mods.append(m)
f=rec/'P3-JOIN-R37-READ-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'stored certificate reads')
