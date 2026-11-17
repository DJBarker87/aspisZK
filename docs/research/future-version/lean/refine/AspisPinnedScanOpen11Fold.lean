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
def scanOpen11FoldPart00 : Bytes := ([1903128792,1987224771,831631491,1211252327,203653453,684277135,1527734528,706496000,1426589173,1452854996,1466459279,1328618026,617451604,1457355003,132490676,1381565056,1241835075,2017812761,913090946,630778328,973041853,641672511,931416238,364786098,458988275,1970103440,338411925,222566714,1104524030,118652654,166016630,1369642306] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11FoldPart00_canonical : canonical scanOpen11FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11FoldPart00Part0 : slice proofBytes 19879 128 = octets [216,112,111,113,195,164,114,118,131,176,145,49,103,62,50,72,77,129,35,12,143,61,201,40,0,97,15,91,0,70,28,42,245,5,8,85,212,206,152,86,143,100,104,87,42,26,49,79,84,144,205,36,251,120,221,86,180,165,229,7,128,2,89,82,67,230,4,74,25,97,69,120,130,169,108,54,216,233,152,37,189,112,255,57,63,37,63,38,174,72,132,55,178,49,190,21,243,154,91,27,144,100,109,117,149,193,43,20,58,25,68,13,254,178,213,65,238,126,18,7,118,54,229,9,66,21,163,81] := by
  rw [← slice_slice proofBytes 19015 1024 864 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11FoldPart00_read : slice proofBytes 19879 128 = scanOpen11FoldPart00 := by
  rw [scanOpen11FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen11FoldPart00
theorem scanOpen11Fold_canonical : canonical (slice proofBytes 19879 128) := by
  rw [scanOpen11FoldPart00_read]
  exact scanOpen11FoldPart00_canonical
#print axioms scanOpen11Fold_canonical
end AspisRefine.Pinned
