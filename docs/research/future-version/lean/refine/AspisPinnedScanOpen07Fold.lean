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
def scanOpen07FoldPart00 : Bytes := ([58743188,141392117,1987841140,31674686,1346730946,63254628,2006972515,402612891,2059661246,112331554,61226723,1234070352,1811177304,1521466282,1348716955,1419959543,1509335734,1788906973,1106887093,652845884,433636090,1424180793,1887392348,1745265648,231980179,1599618572,1710407967,958835855,1915410503,37352825,1433390616,1941141231] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07FoldPart00_canonical : canonical scanOpen07FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07FoldPart00Part0 : slice proofBytes 16551 128 = octets [148,89,128,3,245,120,109,8,116,12,124,118,62,81,227,1,194,123,69,80,100,48,197,3,99,248,159,119,155,98,255,23,190,239,195,122,34,11,178,6,227,62,166,3,80,107,142,73,88,95,244,107,170,187,175,90,155,201,99,80,247,220,162,84,182,162,246,89,221,141,160,106,181,193,249,65,60,163,233,38,250,194,216,25,57,70,227,84,92,82,127,112,240,163,6,104,147,188,211,13,12,62,88,95,31,193,242,101,143,172,38,57,71,216,42,114,121,245,57,2,24,206,111,85,239,118,179,115] := by
  rw [← slice_slice proofBytes 16432 1024 119 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07FoldPart00_read : slice proofBytes 16551 128 = scanOpen07FoldPart00 := by
  rw [scanOpen07FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen07FoldPart00
theorem scanOpen07Fold_canonical : canonical (slice proofBytes 16551 128) := by
  rw [scanOpen07FoldPart00_read]
  exact scanOpen07FoldPart00_canonical
#print axioms scanOpen07Fold_canonical
end AspisRefine.Pinned
