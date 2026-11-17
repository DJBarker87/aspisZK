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
def scanOpen15FoldPart00 : Bytes := ([1444463639,1530092030,930627091,1912591325,1014281351,567810252,1302438935,167741556,367855009,1585833760,2073745840,1505596369,139493545,98770987,844313578,1955308114,792156154,485475952,636355714,815439918,1389436732,1405804540,939851934,1760429607,1821981292,246446277,1852419119,1623603137,2103325151,298875537,394094046,432615647] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15FoldPart00_canonical : canonical scanOpen15FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15FoldPart00Part0 : slice proofBytes 23207 128 = octets [23,196,24,86,254,89,51,91,19,62,120,55,221,211,255,113,135,180,116,60,204,24,216,33,23,164,161,77,116,136,255,9,161,5,237,21,32,231,133,94,176,217,154,123,209,147,189,89,169,128,80,8,43,32,227,5,234,51,83,50,82,162,139,116,250,87,55,47,112,198,239,28,130,4,238,37,46,160,154,48,60,31,209,82,252,223,202,83,158,0,5,56,39,6,238,104,108,58,153,108,197,120,176,14,47,172,105,110,193,55,198,96,223,49,94,125,145,122,208,17,222,101,125,23,223,48,201,25] := by
  rw [← slice_slice proofBytes 23111 1024 96 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15FoldPart00_read : slice proofBytes 23207 128 = scanOpen15FoldPart00 := by
  rw [scanOpen15FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen15FoldPart00
theorem scanOpen15Fold_canonical : canonical (slice proofBytes 23207 128) := by
  rw [scanOpen15FoldPart00_read]
  exact scanOpen15FoldPart00_canonical
#print axioms scanOpen15Fold_canonical
end AspisRefine.Pinned
