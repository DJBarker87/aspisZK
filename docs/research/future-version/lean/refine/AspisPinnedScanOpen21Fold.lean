import AspisPinnedSegmentReads
import AspisHonestEncodingCanonical
set_option linter.unusedSimpArgs false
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
def scanOpen21FoldPart00 : Bytes := ([1693625897,1347097267,1888800107,1349801670,1393932382,1302115272,587099120,76301875,515456726,2098721592,2050987071,1518773783,99071110,608978271,1650891294,275685014,385959145,1789395018,356265012,1776913040,1202938908,535895787,330886326,1845110923,52412469,270938729,25966741,554955309,1069254273,1436649735,1077473187,1476203056] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21FoldPart00_canonical : canonical scanOpen21FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21FoldPart00Part0 : slice proofBytes 28199 32 = octets [41,174,242,100,179,18,75,80,107,205,148,112,198,86,116,80,94,184,21,83,200,179,156,77,240,107,254,34,51,70,140,4] := by
  rw [← slice_slice proofBytes 27207 1024 992 32 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21FoldPart00Part1 : slice proofBytes 28231 96 = octets [214,62,185,30,56,243,23,125,63,148,63,122,23,166,134,90,134,180,231,5,95,69,76,36,30,154,102,98,150,158,110,16,233,68,1,23,74,0,168,106,52,44,60,21,144,138,233,105,28,100,179,71,235,30,241,31,182,236,184,19,139,40,250,109,53,192,31,3,105,50,38,16,149,56,140,1,45,242,19,33,129,134,187,63,7,137,161,85,163,239,56,64,48,18,253,87] := by
  rw [← slice_slice proofBytes 28231 128 0 96 (by omega), segmentRead032]
  simp only [slice, segment032, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21FoldPart00_read : slice proofBytes 28199 128 = scanOpen21FoldPart00 := by
  rw [slice_join proofBytes 28199 32 96]
  rw [scanOpen21FoldPart00Part0, scanOpen21FoldPart00Part1]
  all_goals rfl
attribute [local irreducible] scanOpen21FoldPart00
theorem scanOpen21Fold_canonical : canonical (slice proofBytes 28199 128) := by
  rw [scanOpen21FoldPart00_read]
  exact scanOpen21FoldPart00_canonical
#print axioms scanOpen21Fold_canonical
end AspisRefine.Pinned
