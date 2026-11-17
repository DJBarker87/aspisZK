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
def scanOpen01FoldPart00 : Bytes := ([2036278077,345367591,1450071175,1426131683,321857501,1080401078,186977809,33963377,819955697,1855934803,142501029,1891656811,211390119,875971485,1798343377,733132851,1143895874,577026098,1217526964,1604650582,1412541656,2058613063,84997498,2039819723,1795233984,1816161554,1466819175,1573961145,1549795735,1783661705,2046048759,1208301941] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01FoldPart00_canonical : canonical scanOpen01FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01FoldPart00Part0 : slice proofBytes 11559 128 = octets [61,35,95,121,39,228,149,20,135,84,110,86,227,10,1,85,221,39,47,19,182,156,101,64,17,14,37,11,113,61,6,2,241,135,223,48,83,81,159,110,165,100,126,8,107,100,192,112,167,142,153,12,157,67,54,52,209,138,48,107,51,184,178,43,66,119,46,68,50,184,100,34,180,252,145,72,86,6,165,95,216,172,49,84,71,241,179,122,122,245,16,5,203,45,149,121,192,24,1,107,18,109,64,108,103,226,109,87,185,189,208,93,151,1,96,92,137,132,80,106,247,57,244,121,117,57,5,72] := by
  rw [← slice_slice proofBytes 11312 1024 247 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01FoldPart00_read : slice proofBytes 11559 128 = scanOpen01FoldPart00 := by
  rw [scanOpen01FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen01FoldPart00
theorem scanOpen01Fold_canonical : canonical (slice proofBytes 11559 128) := by
  rw [scanOpen01FoldPart00_read]
  exact scanOpen01FoldPart00_canonical
#print axioms scanOpen01Fold_canonical
end AspisRefine.Pinned
