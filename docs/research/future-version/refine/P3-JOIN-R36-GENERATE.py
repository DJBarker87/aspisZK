"""Bounded canonical certificates for the unchanged pinned stored parser.
Every concrete read is at most 128 bytes; canonicality is symbolic encodeM31.
No SHA request evaluation. --check validates all generated sources.
"""
import json,hashlib,subprocess,base64,sys
from pathlib import Path
out=Path('docs/research/future-version/lean/refine'); rec=Path('docs/research/future-version/refine'); check='--check' in sys.argv
record=json.loads(subprocess.check_output(['git','show','ea976ef67b607cd4895de3663cc24d4e05965f87:evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/transfer-settle-recording.json']))
b=base64.b64decode(next(a for a in record['pre']['accounts'] if a['key']=='BXPm4FMDzSz9iyRui6DsMANWeSWhiQnSkRqwYCNgkVYf')['data_base64'])[688:]
assert hashlib.sha256(b).hexdigest()==json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['proof_sha256']
segments=json.loads((rec/'P3-JOIN-R34-DATA.json').read_text())['segments']
head='''set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
'''
end='end AspisRefine.Pinned\n'
def emit(n,s):
 p=out/(n+'.lean')
 if check:assert p.read_text()==s,str(p)
 else:p.write_text(s)
def lit(bs):return 'octets ['+','.join(map(str,bs))+']'
# Reuse the accepted bounded byte-read algorithm, not its generated outputs.
old=(rec/'P3-JOIN-R35-GENERATE.py').read_text()
exec(old[old.index('def read_parts('):old.index('# Leaves are linked')])
modules=[]
regions=[('Y1',7031,464),('Inactive',7495,256),('Polys',7783,2272)]
for j in range(22):regions += [(f'Open{j:02}Base',10055+j*832,608),(f'Open{j:02}Fold',10055+j*832+672,128)]
for stem,a,n in regions:
 s='import AspisPinnedSegmentReads\nimport AspisHonestEncodingCanonical\n'+head
 names=[]
 for idx,lo in enumerate(range(0,n,128)):
  hi=min(lo+128,n);nm='scan'+stem+f'Part{idx:02}';names.append(nm)
  ns=[int.from_bytes(b[z:z+4],'little') for z in range(a+lo,a+hi,4)]
  assert all(x<2147483647 for x in ns)
  s+=f'def {nm} : Bytes := (['+','.join(map(str,ns))+'] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))\n'
  s+=f'theorem {nm}_canonical : canonical {nm} := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _\n'
  s,parts=gen_read(s,nm,a+lo,hi-lo,lambda x,y:lit(b[x:y]))
  s+=f'theorem {nm}_read : slice proofBytes {a+lo} {hi-lo} = {nm} := by\n'
  for _,x,y in parts[:-1]:s+=f'  rw [slice_join proofBytes {x} {y-x} {a+hi-y}]\n'
  s+='  rw ['+', '.join(nm+f'Part{p}' for p in range(len(parts)))+']\n  all_goals rfl\n'
 s+='attribute [local irreducible] '+' '.join(names)+'\n'
 s+=f'theorem scan{stem}_canonical : canonical (slice proofBytes {a} {n}) := by\n'
 for idx,lo in enumerate(range(0,n-128,128)):s+=f'  rw [slice_join proofBytes {a+lo} 128 {n-lo-128}]\n'
 s+='  rw ['+', '.join(nm+'_read' for nm in names)+']\n'
 for nm in names[:-1]:s+=f'  apply HonestEncodingCanonical.append _ _ {nm}_canonical\n'
 s+=f'  exact {names[-1]}_canonical\n#print axioms scan{stem}_canonical\n'
 module='AspisPinnedScan'+stem;emit(module,s+end);modules.append(module)
s=''.join('import '+m+'\n' for m in modules)+head
s+='attribute [local irreducible] proofBytes\ntheorem pinned_canonical_scan : scan proofBytes := by\n  refine ⟨scanY1_canonical,scanInactive_canonical,scanPolys_canonical,?_⟩\n  intro j hj\n  have h : j < 22 := List.mem_range.mp hj\n  interval_cases j\n'
for j in range(22):
 a=10055+j*832
 s+='  · unfold openingCanonical\n'
 s+=f'    rw [show (slice proofBytes {a} 832).take 608 = slice proofBytes {a} 608 by simp only [slice,List.take_take]; rfl, slice_slice proofBytes {a} 832 672 128 (by omega)]\n'
 s+=f'    exact ⟨scanOpen{j:02}Base_canonical,scanOpen{j:02}Fold_canonical⟩\n'
s+='#print axioms pinned_canonical_scan\n';emit('AspisPinnedCanonicalScan',s+end);modules.append('AspisPinnedCanonicalScan')
s='import AspisPinnedCanonicalScan\nimport AspisPinnedSemanticParse\n'+head
s+='''attribute [local irreducible] proofBytes semanticRows
theorem pinned_summed_header : AspisOneTx.acceptsSummed proofBytes = true := by
  apply (AspisOneTx.acceptsSummed_iff proofBytes).mpr
  refine ⟨proofBytes_length,?_,?_,?_⟩
  · change slice proofBytes 0 8 = AspisOneTx.summedMagic
    rw [← slice_slice proofBytes 0 16 0 8 (by omega),segmentRead000]
    rfl
  · have h : proofBytes.take 16 = segment000 := by
      change slice proofBytes 0 16 = segment000
      exact segmentRead000
    have he := congrArg (fun bs : Bytes => bs[8]?) h
    have hc : segment000[8]? = some 2 := by rfl
    rw [hc] at he
    simpa only [List.getElem?_take,show (8:Nat) < 16 by omega,ite_true] using he
  · change slice proofBytes 9 7 = List.replicate 7 0
    rw [← slice_slice proofBytes 0 16 9 7 (by omega),segmentRead000]
    rfl
/-- Success of the unchanged stored parser, including every canonical limb. -/
theorem pinned_parse_summed : AspisOneTx.parseSummed proofBytes = some pinnedParsed := by
  rw [AspisOneTx.parseSummed,pinned_summed_header]
  simp only [Bool.true_eq_false,ite_false]
  rw [ite_eq_right (not_not_intro pinned_canonical_scan),semanticParse00]
  congr 1
  unfold pinnedParsed
  rw [semanticParse00]
  rfl
#print axioms pinned_summed_header
#print axioms pinned_parse_summed
'''
emit('AspisPinnedCanonicalParse',s+end);modules.append('AspisPinnedCanonicalParse')
p=rec/'P3-JOIN-R36-MODULES.json';data=json.dumps(modules,indent=2)+'\n'
if check:assert p.read_text()==data
else:p.write_text(data)
print('Validated' if check else 'Generated',len(modules),'bounded canonical-parser modules')
