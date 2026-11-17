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
def scanOpen00FoldPart00 : Bytes := ([1635975811,751454920,129082825,713731185,1822519058,1467336998,1477542156,849467561,820959204,1044467558,139057715,625589212,609591488,1795644663,671748890,836305572,1850201118,1906479637,1915773086,206357297,1525475468,1128659723,2128961023,588264026,2074154308,2103561805,1714891708,659077954,972175930,895366718,1013038974,1933119384] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00FoldPart00_canonical : canonical scanOpen00FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00FoldPart00Part0 : slice proofBytes 10727 128 = octets [131,2,131,97,200,74,202,44,201,165,177,7,113,172,138,42,18,111,161,108,38,201,117,87,12,129,17,88,169,216,161,50,228,215,238,48,102,79,65,62,51,218,73,8,220,187,73,37,192,160,85,36,247,92,7,107,26,19,10,40,164,2,217,49,30,212,71,110,21,146,162,113,158,96,48,114,49,195,76,12,140,232,236,90,11,251,69,67,255,93,229,126,90,50,16,35,68,21,161,123,77,206,97,125,188,43,55,102,66,187,72,39,58,58,242,57,62,54,94,53,126,191,97,60,152,15,57,115] := by
  rw [← slice_slice proofBytes 10288 1024 439 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00FoldPart00_read : slice proofBytes 10727 128 = scanOpen00FoldPart00 := by
  rw [scanOpen00FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen00FoldPart00
theorem scanOpen00Fold_canonical : canonical (slice proofBytes 10727 128) := by
  rw [scanOpen00FoldPart00_read]
  exact scanOpen00FoldPart00_canonical
#print axioms scanOpen00Fold_canonical
end AspisRefine.Pinned
