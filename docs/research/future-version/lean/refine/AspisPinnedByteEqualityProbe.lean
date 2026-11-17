import AspisPinnedSegmentReads
import AspisPinnedTree0Data
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedProbe
open AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem leaf0_10PayloadPart0 : slice proofBytes 18375 128 = octets [17,79,38,109,33,103,83,116,254,21,63,3,94,188,158,112,195,221,73,9,239,228,35,108,22,124,217,3,123,234,120,49,138,36,125,117,39,24,10,67,36,41,201,25,52,50,35,54,209,211,219,80,152,19,164,90,66,25,153,118,35,195,8,23,236,92,78,2,41,175,90,115,31,148,62,0,7,249,23,115,56,18,49,39,3,85,39,90,219,156,108,70,205,47,22,92,49,195,139,111,40,183,246,81,108,48,177,109,168,170,94,51,107,65,214,97,149,245,105,102,156,53,245,36,43,218,210,113] := by
  rw [← slice_slice proofBytes 18375 480 0 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_10PayloadPart1 : slice proofBytes 18503 128 = octets [245,15,195,23,205,11,223,48,60,208,26,42,23,131,63,126,119,55,150,88,214,173,78,70,63,214,189,17,169,255,5,24,8,223,6,7,77,13,147,0,36,254,39,31,217,242,233,77,167,24,119,1,143,107,27,99,19,26,39,98,17,1,39,61,179,243,151,80,127,53,118,62,8,140,175,32,171,243,121,99,89,191,69,11,196,9,80,107,161,86,35,95,151,73,118,53,198,167,115,16,35,212,189,85,87,112,80,11,139,111,172,29,147,179,75,78,98,127,55,81,76,199,152,96,86,156,216,118] := by
  rw [← slice_slice proofBytes 18375 480 128 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_10PayloadPart2 : slice proofBytes 18631 128 = octets [113,117,218,95,237,33,134,42,119,66,178,92,237,183,15,0,50,62,29,88,119,225,21,70,168,5,68,58,231,164,178,124,169,196,12,42,115,46,210,104,250,94,218,107,194,46,161,84,101,52,179,124,57,105,19,108,178,58,127,11,227,115,221,71,254,198,110,73,92,254,179,72,75,151,183,28,75,246,239,112,219,199,166,23,207,110,178,103,49,103,32,93,118,26,117,6,67,122,7,18,55,127,85,39,165,75,146,6,13,53,9,86,117,181,232,86,62,43,161,104,194,20,33,111,214,217,76,76] := by
  rw [← slice_slice proofBytes 18375 480 256 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_10PayloadPart3 : slice proofBytes 18759 96 = octets [130,5,175,57,47,218,206,65,51,253,228,22,23,196,16,9,96,31,155,30,110,188,236,93,82,138,22,127,125,88,70,86,69,239,237,28,107,3,66,67,173,129,250,18,34,149,131,6,160,216,5,3,9,100,208,75,147,175,2,16,183,129,134,44,127,173,184,40,206,52,228,124,4,205,142,80,159,33,26,114,25,192,255,16,207,24,190,27,190,122,49,3,173,129,53,68] := by
  rw [← slice_slice proofBytes 18375 480 384 96 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_10Payload : slice proofBytes 18375 480 = (octets [17,79,38,109,33,103,83,116,254,21,63,3,94,188,158,112,195,221,73,9,239,228,35,108,22,124,217,3,123,234,120,49,138,36,125,117,39,24,10,67,36,41,201,25,52,50,35,54,209,211,219,80,152,19,164,90,66,25,153,118,35,195,8,23,236,92,78,2,41,175,90,115,31,148,62,0,7,249,23,115,56,18,49,39,3,85,39,90,219,156,108,70,205,47,22,92,49,195,139,111,40,183,246,81,108,48,177,109,168,170,94,51,107,65,214,97,149,245,105,102,156,53,245,36,43,218,210,113] ++ octets [245,15,195,23,205,11,223,48,60,208,26,42,23,131,63,126,119,55,150,88,214,173,78,70,63,214,189,17,169,255,5,24,8,223,6,7,77,13,147,0,36,254,39,31,217,242,233,77,167,24,119,1,143,107,27,99,19,26,39,98,17,1,39,61,179,243,151,80,127,53,118,62,8,140,175,32,171,243,121,99,89,191,69,11,196,9,80,107,161,86,35,95,151,73,118,53,198,167,115,16,35,212,189,85,87,112,80,11,139,111,172,29,147,179,75,78,98,127,55,81,76,199,152,96,86,156,216,118] ++ octets [113,117,218,95,237,33,134,42,119,66,178,92,237,183,15,0,50,62,29,88,119,225,21,70,168,5,68,58,231,164,178,124,169,196,12,42,115,46,210,104,250,94,218,107,194,46,161,84,101,52,179,124,57,105,19,108,178,58,127,11,227,115,221,71,254,198,110,73,92,254,179,72,75,151,183,28,75,246,239,112,219,199,166,23,207,110,178,103,49,103,32,93,118,26,117,6,67,122,7,18,55,127,85,39,165,75,146,6,13,53,9,86,117,181,232,86,62,43,161,104,194,20,33,111,214,217,76,76] ++ octets [130,5,175,57,47,218,206,65,51,253,228,22,23,196,16,9,96,31,155,30,110,188,236,93,82,138,22,127,125,88,70,86,69,239,237,28,107,3,66,67,173,129,250,18,34,149,131,6,160,216,5,3,9,100,208,75,147,175,2,16,183,129,134,44,127,173,184,40,206,52,228,124,4,205,142,80,159,33,26,114,25,192,255,16,207,24,190,27,190,122,49,3,173,129,53,68]) := by
  rw [slice_join proofBytes 18375 128 352]
  rw [slice_join proofBytes 18503 128 224]
  rw [slice_join proofBytes 18631 128 96]
  rw [leaf0_10PayloadPart0, leaf0_10PayloadPart1, leaf0_10PayloadPart2, leaf0_10PayloadPart3]
  all_goals apply eq_from_slices 8 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms leaf0_10Payload
end AspisRefine.PinnedProbe
