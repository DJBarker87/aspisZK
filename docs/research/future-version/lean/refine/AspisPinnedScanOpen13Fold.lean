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
def scanOpen13FoldPart00 : Bytes := ([1369497175,1387041262,9614621,651935617,345959361,1659746013,1953289888,431560052,428140654,1736749721,474951345,1395282482,1969134105,1718547023,475131266,436310655,154256655,1909662140,2105074355,874911123,1999883821,728504113,110237127,1410464981,323372245,1571937494,1318937971,1352961402,1315708543,1777606212,454572296,474250966] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13FoldPart00_canonical : canonical scanOpen13FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13FoldPart00Part0 : slice proofBytes 21543 128 = octets [87,222,160,81,238,145,172,82,29,181,146,0,129,191,219,38,193,235,158,20,221,182,237,98,160,214,108,116,116,21,185,25,110,232,132,25,153,178,132,103,177,46,79,28,50,82,42,83,25,154,94,117,79,242,110,102,130,237,81,28,127,146,1,26,15,197,49,9,188,33,211,113,179,226,120,125,147,21,38,52,45,206,51,119,49,23,108,43,199,21,146,6,213,252,17,84,213,68,70,19,214,220,177,93,115,101,157,78,122,141,164,80,127,30,108,78,68,30,244,105,8,57,24,27,214,126,68,28] := by
  rw [← slice_slice proofBytes 21063 1024 480 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13FoldPart00_read : slice proofBytes 21543 128 = scanOpen13FoldPart00 := by
  rw [scanOpen13FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen13FoldPart00
theorem scanOpen13Fold_canonical : canonical (slice proofBytes 21543 128) := by
  rw [scanOpen13FoldPart00_read]
  exact scanOpen13FoldPart00_canonical
#print axioms scanOpen13Fold_canonical
end AspisRefine.Pinned
