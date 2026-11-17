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
def scanOpen12FoldPart00 : Bytes := ([632966376,1954980360,423743589,1293050522,143539524,1518802563,875377366,1149202397,248278474,1198682795,1159743965,1694017277,1224426615,2034463617,1119723792,680818987,300302397,181009672,102387746,460497156,836071586,1715970843,152196141,795749577,1509009753,1019170072,265129103,1836435529,421686664,917762589,810258029,228984624] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12FoldPart00_canonical : canonical scanOpen12FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12FoldPart00Part0 : slice proofBytes 20711 128 = octets [232,76,186,37,8,162,134,116,101,208,65,25,154,98,18,77,68,61,142,8,131,22,135,90,214,50,45,52,221,111,127,68,202,109,204,14,171,114,114,71,221,73,32,69,253,166,248,100,119,68,251,72,129,115,67,121,16,161,189,66,43,121,148,40,61,64,230,17,8,253,201,10,34,80,26,6,4,161,114,27,162,112,213,49,27,163,71,102,45,84,18,9,201,44,110,47,89,169,241,89,24,77,191,60,143,140,205,15,73,200,117,109,136,109,34,25,29,242,179,54,109,142,75,48,48,7,166,13] := by
  rw [← slice_slice proofBytes 20039 1024 672 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12FoldPart00_read : slice proofBytes 20711 128 = scanOpen12FoldPart00 := by
  rw [scanOpen12FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen12FoldPart00
theorem scanOpen12Fold_canonical : canonical (slice proofBytes 20711 128) := by
  rw [scanOpen12FoldPart00_read]
  exact scanOpen12FoldPart00_canonical
#print axioms scanOpen12Fold_canonical
end AspisRefine.Pinned
