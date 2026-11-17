import AspisPinnedInput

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
theorem sibling28359_read : slice pinnedInput.stored 28359 32 = segment033 :=
  slice_of_split _ _ _ _ _ _ split28359 before28359_length segment033_length
theorem sibling29063_read : slice pinnedInput.stored 29063 32 = segment035 :=
  slice_of_split _ _ _ _ _ _ split29063 before29063_length segment035_length
theorem sibling29767_read : slice pinnedInput.stored 29767 32 = segment037 :=
  slice_of_split _ _ _ _ _ _ split29767 before29767_length segment037_length
theorem sibling30471_read : slice pinnedInput.stored 30471 32 = segment039 :=
  slice_of_split _ _ _ _ _ _ split30471 before30471_length segment039_length
theorem sibling31175_read : slice pinnedInput.stored 31175 32 = segment041 :=
  slice_of_split _ _ _ _ _ _ split31175 before31175_length segment041_length
theorem sibling31879_read : slice pinnedInput.stored 31879 32 = segment043 :=
  slice_of_split _ _ _ _ _ _ split31879 before31879_length segment043_length
theorem sibling32583_read : slice pinnedInput.stored 32583 32 = segment045 :=
  slice_of_split _ _ _ _ _ _ split32583 before32583_length segment045_length
theorem sibling33287_read : slice pinnedInput.stored 33287 32 = segment047 :=
  slice_of_split _ _ _ _ _ _ split33287 before33287_length segment047_length
theorem sibling33991_read : slice pinnedInput.stored 33991 32 = segment049 :=
  slice_of_split _ _ _ _ _ _ split33991 before33991_length segment049_length
theorem sibling34695_read : slice pinnedInput.stored 34695 32 = segment051 :=
  slice_of_split _ _ _ _ _ _ split34695 before34695_length segment051_length
theorem sibling35335_read : slice pinnedInput.stored 35335 32 = segment053 :=
  slice_of_split _ _ _ _ _ _ split35335 before35335_length segment053_length
theorem sibling36007_read : slice pinnedInput.stored 36007 32 = segment055 :=
  slice_of_split _ _ _ _ _ _ split36007 before36007_length segment055_length
theorem sibling36615_read : slice pinnedInput.stored 36615 32 = segment057 :=
  slice_of_split _ _ _ _ _ _ split36615 before36615_length segment057_length
theorem sibling37191_read : slice pinnedInput.stored 37191 32 = segment059 :=
  slice_of_split _ _ _ _ _ _ split37191 before37191_length segment059_length
def branch14 : List (Bool × State) := [(true,byteState segment033),(false,byteState segment035),(false,byteState segment037),(false,byteState segment039),(false,byteState segment041),(false,byteState segment043),(true,byteState segment045),(false,byteState segment047),(false,byteState segment049),(true,byteState segment051),(true,byteState segment053),(true,byteState segment055),(false,byteState segment057),(false,byteState segment059)]
def storedBranch14 : List (Bool × State) := [(true,byteState (slice pinnedInput.stored 28359 32)),(false,byteState (slice pinnedInput.stored 29063 32)),(false,byteState (slice pinnedInput.stored 29767 32)),(false,byteState (slice pinnedInput.stored 30471 32)),(false,byteState (slice pinnedInput.stored 31175 32)),(false,byteState (slice pinnedInput.stored 31879 32)),(true,byteState (slice pinnedInput.stored 32583 32)),(false,byteState (slice pinnedInput.stored 33287 32)),(false,byteState (slice pinnedInput.stored 33991 32)),(true,byteState (slice pinnedInput.stored 34695 32)),(true,byteState (slice pinnedInput.stored 35335 32)),(true,byteState (slice pinnedInput.stored 36007 32)),(false,byteState (slice pinnedInput.stored 36615 32)),(false,byteState (slice pinnedInput.stored 37191 32))]
theorem branch14_source : storedBranch14 = branch14 := by
  simp only [storedBranch14, branch14, sibling28359_read, sibling29063_read, sibling29767_read, sibling30471_read, sibling31175_read, sibling31879_read, sibling32583_read, sibling33287_read, sibling33991_read, sibling34695_read, sibling35335_read, sibling36007_read, sibling36615_read, sibling37191_read]
theorem branch14_eval_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (ascend branch14 reply0136)).2 = reply0437 := by
  unfold branch14
  rw [ascend_step H true (byteState segment033) reply0136 reply0158 _ (answer0158 H h)]
  rw [ascend_step H false (byteState segment035) reply0158 reply0180 _ (answer0180 H h)]
  rw [ascend_step H false (byteState segment037) reply0180 reply0202 _ (answer0202 H h)]
  rw [ascend_step H false (byteState segment039) reply0202 reply0224 _ (answer0224 H h)]
  rw [ascend_step H false (byteState segment041) reply0224 reply0246 _ (answer0246 H h)]
  rw [ascend_step H false (byteState segment043) reply0246 reply0268 _ (answer0268 H h)]
  rw [ascend_step H true (byteState segment045) reply0268 reply0290 _ (answer0290 H h)]
  rw [ascend_step H false (byteState segment047) reply0290 reply0312 _ (answer0312 H h)]
  rw [ascend_step H false (byteState segment049) reply0312 reply0334 _ (answer0334 H h)]
  rw [ascend_step H true (byteState segment051) reply0334 reply0356 _ (answer0356 H h)]
  rw [ascend_step H true (byteState segment053) reply0356 reply0377 _ (answer0377 H h)]
  rw [ascend_step H true (byteState segment055) reply0377 reply0398 _ (answer0398 H h)]
  rw [ascend_step H false (byteState segment057) reply0398 reply0418 _ (answer0418 H h)]
  rw [ascend_step H false (byteState segment059) reply0418 reply0437 _ (answer0437 H h)]
  rfl
/-- Executes the exact model leaf and parent hash operations on the retained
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
