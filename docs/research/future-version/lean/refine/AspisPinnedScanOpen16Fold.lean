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
def scanOpen16FoldPart00 : Bytes := ([1700509830,1353554502,866253833,739265384,1450590760,900025220,1777289836,222253326,270497061,1129200727,1813644237,25160,1652616156,262952479,258549490,301629156,1128974291,38680470,635526646,1348746577,43716120,1271130426,1375108521,552529147,506433252,2065346789,748094019,167038316,1342910799,927755682,1552918241,2035407598] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16FoldPart00_canonical : canonical scanOpen16FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16FoldPart00Part0 : slice proofBytes 24039 96 = octets [134,184,91,101,70,154,173,80,9,252,161,51,104,75,16,44,40,66,118,86,132,75,165,53,108,74,239,105,14,81,63,13,37,117,31,16,87,60,78,67,205,3,26,108,72,98,0,0,220,235,128,98,31,86,172,15,242,38,105,15,228,126,250,17,211,199,74,67,150,55,78,2,246,93,225,37,81,61,100,80,24,14,155,2,58,233,195,75,169,125,246,81,251,236,238,32] := by
  rw [← slice_slice proofBytes 23111 1024 928 96 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16FoldPart00Part1 : slice proofBytes 24135 32 = octets [228,142,47,30,229,176,26,123,67,2,151,44,108,205,244,9,79,49,11,80,162,109,76,55,225,166,143,92,238,218,81,121] := by
  rw [← slice_slice proofBytes 24135 1024 0 32 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16FoldPart00_read : slice proofBytes 24039 128 = scanOpen16FoldPart00 := by
  rw [slice_join proofBytes 24039 96 32]
  rw [scanOpen16FoldPart00Part0, scanOpen16FoldPart00Part1]
  all_goals rfl
attribute [local irreducible] scanOpen16FoldPart00
theorem scanOpen16Fold_canonical : canonical (slice proofBytes 24039 128) := by
  rw [scanOpen16FoldPart00_read]
  exact scanOpen16FoldPart00_canonical
#print axioms scanOpen16Fold_canonical
end AspisRefine.Pinned
