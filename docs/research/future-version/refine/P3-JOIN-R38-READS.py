"""Bounded 32-byte matching payload reads. --check regenerates exact sources.
No polynomial, recurrence or residual is reduced by the concrete cell proofs.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text();segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
exec(old[old.index('def read_parts('):old.index('# Leaves are linked')])
def lit(bs):return 'AspisRefine.Pinned.octets ['+','.join(map(str,bs))+']'
mods=[]
for stem,cs,a,imp in [('Opening0', [wide(7527+32*k) for k in range(7)],7527,'AspisPinnedArithmeticOpening0'),('Opening1',[wide(7783+32*k) for k in range(7)],7783,'AspisPinnedArithmeticOpening1'),('FinalMessage',[wide(8007+32*k) for k in range(64)],8007,'AspisPinnedFinalMessageValues')]:
 n=len(cs); xs=stem+('Values' if stem=='FinalMessage' else 'Coefficients')
 s=f'import {imp}\nimport AspisPinnedSegmentReads\nimport AspisPinnedWideReadCertificates\n'+head
 s+='open AspisR1 OraclePortCompactDraft\nopen AspisRefine.Pinned AspisRefine.PinnedCertificates\n'
 s+='set_option linter.unusedSimpArgs false\nset_option linter.unusedTactic false\nset_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n'
 for k in range(n):
  s+=f'theorem {stem}WideCoefficient{k:02} : {xs} ⟨{k},by omega⟩ = {w(cs[k])} := by rfl\n'
  s,parts=gen_read(s,stem+f'WideBytes{k:02}',a+32*k,32,lambda x,y:lit(b[x:y]))
  s+=f'theorem {stem}WideRead{k:02} : FoldedLeafCodec.decodeWide (slice proofBytes {a+32*k} 32) = some ({xs} ⟨{k},by omega⟩) := by\n'
  for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+32*(k+1)-y}]\n'
  s+='  rw ['+', '.join(stem+f'WideBytes{k:02}Part{l}' for l in range(len(parts)))+']\n'
  s+=f'  rw [FoldedLeafCodec.decodeWide_eq_some_iff,{stem}WideCoefficient{k:02}]\n  rfl\n'
 s+='attribute [local irreducible] proofBytes\n'
 s+=f'theorem {stem}WideSequenceRead : SelectedFieldSequenceCodec.decodeWide {n} (slice proofBytes {a} {32*n}) = some {xs} := by\n'
 s+=f'  apply wide_sequence_read proofBytes {a} {xs} (by rw [proofBytes_length]; omega)\n'
 s+='  intro j\n  fin_cases j\n'
 for k in range(n):s+=f'  · exact {stem}WideRead{k:02}\n'
 s+=f'theorem {stem}WideSequenceEncode : slice proofBytes {a} {32*n} = SelectedFieldSequenceCodec.encodeWide {xs} :=\n  (SelectedFieldSequenceCodec.encodeWide_of_decode _ _ {stem}WideSequenceRead).symm\n'
 s+=f'#print axioms {stem}WideSequenceRead\n#print axioms {stem}WideSequenceEncode\n'
 m='AspisPinned'+stem+'WideRead';mods.append(m);emit(m,s+end)
f=rec/'P3-JOIN-R38-READ-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'wide sequence reads')
