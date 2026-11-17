import json,sys
from pathlib import Path
m=json.load(open('docs/research/future-version/refine/P3-JOIN-R34-DATA.json'));path=m['path'];segs=m['segments']
def seg(a):return next(s['name'] for s in segs if s['start']==a)
s='''import AspisPinnedInput

/-! One actual C1 merged-tree slice: source opening 10 and its first fourteen
parents, stopping at level 14 before another selected branch is merged.
This is authentication to a recorded intermediate digest, not to the tree
root and not a proof of the complete merged slot. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft
open PinnedCertificates

theorem leaf10_address : OraclePortSelectedDraft.leaf pinnedParsed 0 10 = request0136 := by
  have payload : slice proofBytes 18375 480 = segment020 :=
    slice_of_split _ _ _ _ _ _ split18375 before18375_length segment020_length
  have salt : slice proofBytes 18983 32 = segment022 :=
    slice_of_split _ _ _ _ _ _ split18983 before18983_length segment022_length
  change BinMerkle32Leaf.leafInput 0x71
    ((slice proofBytes 18375 832).take 480)
    (slice (slice proofBytes 18375 832) 608 32) = _
  have packed : (slice proofBytes 18375 832).take 480 = slice proofBytes 18375 480 := by
    simp only [slice, List.take_take]; rfl
  rw [packed, slice_slice proofBytes 18375 832 608 32 (by omega), payload, salt]
  rfl
'''
for p in path:
 a=p['sibling_offset'];n=seg(a)
 s+=f'theorem sibling{a}_read : slice pinnedInput.stored {a} 32 = {n} :=\n  slice_of_split _ _ _ _ _ _ split{a} before{a}_length {n}_length\n'
vals=[f'({str(bool(p["slot"])).lower()},byteState {seg(p["sibling_offset"])})' for p in path]
source=[f'({str(bool(p["slot"])).lower()},byteState (slice pinnedInput.stored {p["sibling_offset"]} 32))' for p in path]
s+='def branch14 : List (Bool × State) := ['+','.join(vals)+']\n'
s+='def storedBranch14 : List (Bool × State) := ['+','.join(source)+']\n'
s+='theorem branch14_source : storedBranch14 = branch14 := by\n  simp only [storedBranch14, branch14, '+', '.join('sibling'+str(p['sibling_offset'])+'_read' for p in path)+']\n'
s+='''theorem branch14_eval_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (ascend branch14 reply0136)).2 = reply0437 := by
  unfold branch14
'''
for p in path:
 i=p['pair'];prev=p['previous'];right=str(bool(p['slot'])).lower();sib='byteState '+seg(p['sibling_offset'])
 s+=f'  rw [ascend_step H {right} ({sib}) reply{prev:04} reply{i:04} _ (answer{i:04} H h)]\n'
s+='  rfl\n'
s+='''/-- Executes the exact model leaf and parent hash operations on the retained
proof slice. Finite recorded agreement is the only hypothesis. -/
def mergedTreeSlice : Program Bytes State State :=
  .ask (OraclePortSelectedDraft.leaf pinnedParsed 0 10) (ascend storedBranch14)

theorem merged_tree_slice_authenticated_of_recorded (H : Bytes → State)
    (h : RecordedAgreement H) : (eval H mergedTreeSlice).2 = reply0437 := by
  rw [mergedTreeSlice, ask_result, leaf10_address, answer0136 H h, branch14_source]
  exact branch14_eval_of_recorded H h

#print axioms leaf10_address
#print axioms branch14_source
#print axioms branch14_eval_of_recorded
#print axioms merged_tree_slice_authenticated_of_recorded
end AspisRefine.Pinned
'''
p=Path('docs/research/future-version/lean/refine/AspisPinnedMergedTreeSlice.lean')
if '--check' in sys.argv: assert p.read_text()==s
else: p.write_text(s)
print('tree slice generator check passed' if '--check' in sys.argv else 'tree slice emitted')
