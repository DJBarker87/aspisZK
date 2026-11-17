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
def scanOpen04FoldPart00 : Bytes := ([2110853160,2136747683,1296254084,1618570350,1034216314,620989063,1140194373,572611144,1216826012,1596922989,1761575165,2053170166,2043071514,2071250313,1678206748,1090908828,1506057721,1646339187,1117887330,182795958,1661369238,1891049458,240452117,363337669,799453305,1400099189,1154769049,612985512,109127715,1134957433,667590330,1298412970] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04FoldPart00_canonical : canonical scanOpen04FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04FoldPart00Part0 : slice proofBytes 14055 128 = octets [40,16,209,125,163,46,92,127,132,68,67,77,110,108,121,96,122,227,164,61,135,138,3,37,69,252,245,67,72,90,33,34,156,74,135,72,109,28,47,95,253,128,255,104,246,227,96,122,26,204,198,121,137,197,116,123,28,103,7,100,156,242,5,65,249,157,196,89,115,36,33,98,98,155,161,66,182,62,229,10,150,123,6,99,242,31,183,112,21,2,85,14,197,23,168,21,121,176,166,47,117,209,115,83,153,96,212,68,168,106,137,36,35,40,129,6,121,19,166,67,186,158,202,39,170,53,100,77] := by
  rw [← slice_slice proofBytes 13360 1024 695 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04FoldPart00_read : slice proofBytes 14055 128 = scanOpen04FoldPart00 := by
  rw [scanOpen04FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen04FoldPart00
theorem scanOpen04Fold_canonical : canonical (slice proofBytes 14055 128) := by
  rw [scanOpen04FoldPart00_read]
  exact scanOpen04FoldPart00_canonical
#print axioms scanOpen04Fold_canonical
end AspisRefine.Pinned
