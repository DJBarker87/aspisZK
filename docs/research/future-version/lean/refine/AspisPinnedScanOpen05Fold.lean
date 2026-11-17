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
def scanOpen05FoldPart00 : Bytes := ([1688224733,545283144,1169499431,2023233691,717031942,1755927179,1053556043,59303756,1112829790,1987567480,1076176372,450386418,1067266447,1873983477,1198477027,700410194,511170496,1111040001,1991093558,888567721,256786403,206253315,1913655258,391124033,1662738377,2061137506,777830619,730979465,955951931,1940130261,1371572248,772548993] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05FoldPart00_canonical : canonical scanOpen05FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05FoldPart00Part0 : slice proofBytes 14887 128 = octets [221,67,160,100,72,92,128,32,39,37,181,69,155,24,152,120,6,10,189,42,139,82,169,104,75,253,203,62,76,231,136,3,94,111,84,66,120,223,119,118,244,37,37,64,242,89,216,26,143,49,157,63,245,183,178,111,227,78,111,71,82,105,191,41,192,215,119,30,1,32,57,66,54,173,173,118,169,119,246,52,227,63,78,15,3,45,75,12,218,15,16,114,65,20,80,23,201,95,27,99,98,118,218,122,219,192,92,46,137,220,145,43,59,171,250,56,213,9,164,115,24,136,192,81,129,41,12,46] := by
  rw [← slice_slice proofBytes 14384 1024 503 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05FoldPart00_read : slice proofBytes 14887 128 = scanOpen05FoldPart00 := by
  rw [scanOpen05FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen05FoldPart00
theorem scanOpen05Fold_canonical : canonical (slice proofBytes 14887 128) := by
  rw [scanOpen05FoldPart00_read]
  exact scanOpen05FoldPart00_canonical
#print axioms scanOpen05Fold_canonical
end AspisRefine.Pinned
