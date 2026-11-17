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
def scanOpen10FoldPart00 : Bytes := ([119533149,328329760,889097680,1146475718,1684752490,798843395,961474460,1324105671,140492709,1935181430,645833734,2086312483,776270804,797230599,815520856,1339443576,1258429227,1022690211,928756068,231415241,1671927401,1078137489,927233257,1248690125,1214770068,1056718785,1309626497,991951729,775378112,817254774,544558879,20475910] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10FoldPart00_canonical : canonical scanOpen10FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10FoldPart00Part0 : slice proofBytes 19047 128 = octets [93,238,31,7,32,234,145,19,208,141,254,52,198,212,85,68,106,72,107,100,3,98,157,47,156,239,78,57,199,63,236,78,165,191,95,8,118,134,88,115,6,164,126,38,35,154,90,124,212,243,68,46,7,198,132,47,88,220,155,48,120,73,214,79,43,27,2,75,163,3,245,60,100,177,91,55,201,29,203,13,105,150,167,99,145,18,67,64,233,116,68,55,205,127,109,74,148,235,103,72,193,63,252,62,129,80,15,78,113,251,31,59,192,84,55,46,118,81,182,48,31,79,117,32,6,112,56,1] := by
  rw [← slice_slice proofBytes 19015 1024 32 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10FoldPart00_read : slice proofBytes 19047 128 = scanOpen10FoldPart00 := by
  rw [scanOpen10FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen10FoldPart00
theorem scanOpen10Fold_canonical : canonical (slice proofBytes 19047 128) := by
  rw [scanOpen10FoldPart00_read]
  exact scanOpen10FoldPart00_canonical
#print axioms scanOpen10Fold_canonical
end AspisRefine.Pinned
