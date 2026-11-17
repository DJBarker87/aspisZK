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
def scanOpen02FoldPart00 : Bytes := ([1786440179,111295007,427615926,1633246646,1934324155,316977863,458491637,203738203,822494792,982000937,1834553996,776282123,1668400313,626251044,813316328,1434431606,2050947684,1562264675,1630649838,934168570,1991903931,1795193326,594962957,1137396929,2035178034,5482909,563037703,772655330,1227744718,1413208145,1556228171,2029518983] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02FoldPart00_canonical : canonical scanOpen02FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02FoldPart00Part0 : slice proofBytes 12391 128 = octets [243,233,122,106,31,58,162,6,182,230,124,25,182,93,89,97,187,113,75,115,199,178,228,18,245,6,84,27,91,204,36,12,72,70,6,49,41,37,136,58,140,18,89,109,11,32,69,46,185,196,113,99,36,213,83,37,232,56,122,48,118,176,127,85,100,250,62,122,99,68,30,93,238,189,49,97,250,71,174,55,187,10,186,118,238,121,0,107,13,106,118,35,193,76,203,67,50,90,78,121,157,169,83,0,7,70,143,33,226,200,13,46,206,229,45,73,81,216,59,84,75,40,194,92,135,0,248,120] := by
  rw [← slice_slice proofBytes 12336 1024 55 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02FoldPart00_read : slice proofBytes 12391 128 = scanOpen02FoldPart00 := by
  rw [scanOpen02FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen02FoldPart00
theorem scanOpen02Fold_canonical : canonical (slice proofBytes 12391 128) := by
  rw [scanOpen02FoldPart00_read]
  exact scanOpen02FoldPart00_canonical
#print axioms scanOpen02Fold_canonical
end AspisRefine.Pinned
