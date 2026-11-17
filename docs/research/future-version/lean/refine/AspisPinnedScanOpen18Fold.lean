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
def scanOpen18FoldPart00 : Bytes := ([1529019271,273916739,173416753,1656786136,909583329,2020431414,1497488379,71432566,647624479,224411992,1739444891,364206874,1112973399,1534095287,1878737163,1785926302,935174641,636225781,2083493281,1903539357,494864509,1104703587,517607753,2047968394,1827403134,508410494,467354694,769405980,1261047886,979685687,1850032943,840140247] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18FoldPart00_canonical : canonical scanOpen18FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18FoldPart00Part0 : slice proofBytes 25703 128 = octets [135,251,34,91,67,163,83,16,49,33,86,10,216,140,192,98,225,35,55,54,54,86,109,120,251,219,65,89,118,249,65,4,31,247,153,38,88,65,96,13,155,210,173,103,26,91,181,21,87,160,86,66,183,111,112,91,11,65,251,111,158,18,115,106,241,161,189,55,245,8,236,37,161,149,47,124,157,180,117,113,125,8,127,29,99,112,216,65,73,17,218,30,138,132,17,122,126,245,235,108,126,186,77,30,70,68,219,27,28,52,220,45,78,16,42,75,55,209,100,58,47,67,69,110,215,133,19,50] := by
  rw [← slice_slice proofBytes 25159 1024 544 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18FoldPart00_read : slice proofBytes 25703 128 = scanOpen18FoldPart00 := by
  rw [scanOpen18FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen18FoldPart00
theorem scanOpen18Fold_canonical : canonical (slice proofBytes 25703 128) := by
  rw [scanOpen18FoldPart00_read]
  exact scanOpen18FoldPart00_canonical
#print axioms scanOpen18Fold_canonical
end AspisRefine.Pinned
