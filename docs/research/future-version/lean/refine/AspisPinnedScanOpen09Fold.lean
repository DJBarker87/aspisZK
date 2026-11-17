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
def scanOpen09FoldPart00 : Bytes := ([55431649,1642712916,872499695,1826277717,1449925513,988206744,1889609045,1272078374,1593505016,574086420,1899525855,1658306117,1263495728,1010160010,1778233382,557762285,1304561449,1035181428,1179073710,1859813915,34495884,648025009,208565954,1687190930,568000494,535208289,1415406463,58628665,2144036003,7397417,413846292,1102567936] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09FoldPart00_canonical : canonical scanOpen09FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09FoldPart00Part0 : slice proofBytes 18215 128 = octets [225,209,77,3,84,207,233,97,239,73,1,52,85,201,218,108,137,27,108,86,152,214,230,58,85,37,161,112,38,96,210,75,248,244,250,94,20,221,55,34,223,118,56,113,69,190,215,98,48,106,79,75,138,209,53,60,38,176,253,105,237,198,62,33,41,7,194,77,116,157,179,61,174,60,71,70,27,130,218,110,140,93,14,2,177,19,160,38,194,118,110,12,146,125,144,100,238,255,218,33,97,161,230,31,127,99,93,84,57,154,126,3,163,100,203,127,41,224,112,0,20,203,170,24,0,218,183,65] := by
  rw [← slice_slice proofBytes 17456 919 759 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09FoldPart00_read : slice proofBytes 18215 128 = scanOpen09FoldPart00 := by
  rw [scanOpen09FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen09FoldPart00
theorem scanOpen09Fold_canonical : canonical (slice proofBytes 18215 128) := by
  rw [scanOpen09FoldPart00_read]
  exact scanOpen09FoldPart00_canonical
#print axioms scanOpen09Fold_canonical
end AspisRefine.Pinned
