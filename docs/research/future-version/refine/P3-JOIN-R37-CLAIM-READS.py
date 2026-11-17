"""Bind six gamma-sum operand vectors to stored 16-byte compact reads.
Individual reads remain bounded even for the 116-element circle record.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text();segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
exec(old[old.index('def read_parts('):old.index('# Leaves are linked')])
def lit(bs):return 'AspisRefine.Pinned.octets ['+','.join(map(str,bs))+']'
mods=[]
for i,a in enumerate([4706,5170,5634,6098,6567,7031]):
 stem=f'GammaSum{i}';s=f'import AspisPinnedArithmetic{stem}\nimport AspisPinnedSegmentReads\nimport AspisPinnedLowCodecCertificates\n'+head
 s+='set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n'
 s+='open AspisR1 OraclePortCompactDraft\nopen AspisRefine.Pinned AspisRefine.PinnedCertificates\n'
 s+=f'def {stem}Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨{stem}Coefficients i,by fin_cases i <;> rfl⟩\n'
 for k in range(29):
  s+=f'theorem {stem}Coefficient{k:02} : {stem}Coefficients ⟨{k},by omega⟩ = {w(low(a+16*k))} := by rfl\n'
  s,parts=gen_read(s,stem+f'Read{k:02}',a+16*k,16,lambda x,y:lit(b[x:y]))
  s+=f'theorem {stem}Word{k:02} : slice proofBytes {a+16*k} 16 = {lit(b[a+16*k:a+16*(k+1)])} := by\n'
  for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+16*(k+1)-y}]\n'
  s+='  rw ['+', '.join(stem+f'Read{k:02}Part{n}' for n in range(len(parts)))+']\n  all_goals rfl\n'
 s+='attribute [local irreducible] proofBytes\n'
 s+=f'theorem {stem}CompactRead : slice proofBytes {a} 464 = HonestCompactValues.compactValues {stem}Low := by\n'
 s+='  apply eq_from_slices 29 16\n'
 s+=f'  · rw [AspisOneTx.slice_length proofBytes {a} 464 (by rw [proofBytes_length]; omega)]\n'
 s+='  · rw [HonestCompactValues.compactValues_length]\n  · intro k hk\n    interval_cases k\n'
 for k in range(29):
  s+=f'    · rw [slice_slice proofBytes {a} 464 {16*k} 16 (by omega),HonestCompactValues.compactValues_slice {stem}Low ⟨{k},by omega⟩,{stem}Word{k:02},compact_low_coordinates]\n'
  s+=f'      change {lit(b[a+16*k:a+16*(k+1)])} = ExactLeafFieldCodec.encodeQM31 ({stem}Coefficients ⟨{k},by omega⟩).re\n'
  s+=f'      rw [{stem}Coefficient{k:02},word,encode_qm31_coordinates]\n      rfl\n'
 s+=f'#print axioms {stem}CompactRead\n';m=f'AspisPinnedClaimRead{i:02}';emit(m,s+end);mods.append(m)
f=rec/'P3-JOIN-R37-CLAIM-READ-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'compact claim-vector reads')
