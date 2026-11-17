"""Bind explicit arithmetic coefficients to the unchanged stored semantic rows."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text();segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
exec(old[old.index('def read_parts('):old.index('# Leaves are linked')])
def lit(bs):return 'AspisRefine.Pinned.octets ['+','.join(map(str,bs))+']'
data=json.loads((rec/'P3-JOIN-R36-ARITHMETIC-DATA.json').read_text());mods=[]
for j,d in enumerate(data[:10]):
 stem=d['name'];row=15+j;a=d['offset'];name=f'{stem}Low'
 s=f'import AspisPinnedArithmetic{stem}\nimport AspisPinnedSemanticParse\nimport AspisPinnedLowCodecCertificates\n'+head
 s+='set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n'
 s+='open AspisR1 OraclePortCompactDraft\nopen AspisRefine.Pinned AspisRefine.PinnedCertificates\n'
 s+=f'def {name} : SemanticCoefficientCodec.Coefficients := fun i => ⟨{stem}Coefficients i,by fin_cases i <;> rfl⟩\n'
 for k in range(28):
  s+=f'theorem {stem}Coefficient{k:02} : {stem}Coefficients ⟨{k},by omega⟩ = {w(d["coefficients"][k])} := by rfl\n'
  s,parts=gen_read(s,f'{stem}Read{k:02}',a+16*k,16,lambda x,y:lit(b[x:y]))
  if len(parts)>1:
   s+=f'theorem {stem}Word{k:02} : slice proofBytes {a+16*k} 16 = {lit(b[a+16*k:a+16*(k+1)])} := by\n'
   for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+16*(k+1)-y}]\n'
   s+='  rw ['+', '.join(f'{stem}Read{k:02}Part{n}' for n in range(len(parts)))+']\n  rfl\n'
  else:s+=f'theorem {stem}Word{k:02} : slice proofBytes {a+16*k} 16 = {lit(b[a+16*k:a+16*(k+1)])} := {stem}Read{k:02}Part0\n'
 s+='attribute [local irreducible] proofBytes\n'
 s+=f'theorem {stem}CompactRead : slice proofBytes {a} 448 = HonestCompactValues.compactValues {name} := by\n'
 s+='  apply eq_from_slices 28 16\n'
 s+=f'  · rw [AspisOneTx.slice_length proofBytes {a} 448 (by rw [proofBytes_length]; omega)]\n'
 s+=f'  · rw [HonestCompactValues.compactValues_length]\n'
 s+='  · intro k hk\n    interval_cases k\n'
 for k in range(28):
  s+=f'    · rw [slice_slice proofBytes {a} 448 {16*k} 16 (by omega),HonestCompactValues.compactValues_slice {name} ⟨{k},by omega⟩,{stem}Word{k:02},compact_low_coordinates]\n'
  s+=f'      change {lit(b[a+16*k:a+16*(k+1)])} = ExactLeafFieldCodec.encodeQM31 ({stem}Coefficients ⟨{k},by omega⟩).re\n'
  s+=f'      rw [{stem}Coefficient{k:02},word,encode_qm31_coordinates]\n      rfl\n'
 s+=f'theorem {stem}Physical : sem{row:02}Physical = HonestCompactValues.compactValues {name} :=\n  sem{row:02}Physical_read.symm.trans {stem}CompactRead\n'
 s+=f'''def {stem}Payload : SemanticRecordCodec.RowPayload ⟨{row},by omega⟩ :=
  ⟨.polynomial {name},by change 15 ≤ {row}; omega⟩

theorem {stem}Logical : sem{row:02}Logical = SemanticRecordCodec.encode {stem}Payload := by
  rw [sem{row:02}Logical,{stem}Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header {row} ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow {name} =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients {name})
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem {stem}PolynomialModel : SemanticCoefficientCodec.polynomial {name} =
    OpeningPolynomialView.polynomial {stem}Coefficients := by rfl

theorem {stem}Decode : SemanticRecordCodec.decode ⟨{row},by omega⟩ (rowBytes pinnedParsed {row}) =
    some {stem}Payload := by
  rw [rowBytes,ite_eq_left (by omega : ({row}:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨{row},by omega⟩ sem{row:02}Logical = _
  rw [{stem}Logical]
  exact SemanticRecordCodec.decode_encode {stem}Payload
#print axioms {stem}CompactRead
#print axioms {stem}Logical
#print axioms {stem}Decode
'''
 m=f'AspisPinnedCoefficientRead{j:02}';mods.append(m);emit(m,s+end)
f=rec/'P3-JOIN-R36-COEFFICIENT-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'coefficient read modules')
