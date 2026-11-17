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
def scanOpen19FoldPart00 : Bytes := ([2075635701,1155622339,1078675943,1399162034,28912812,282514934,946660674,681382173,1776291055,1299847961,727474034,534044055,829070322,1977684506,808153353,782904315,1333171164,1472598624,360467867,1881660968,2133935856,1315308042,8351328,589835009,2014714229,705862685,600730211,2100648002,552462143,287190262,660088894,414644311] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19FoldPart00_canonical : canonical scanOpen19FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19FoldPart00Part0 : slice proofBytes 26535 128 = octets [245,175,183,123,195,101,225,68,231,73,75,64,178,132,101,83,172,44,185,1,246,213,214,16,66,229,108,56,29,17,157,40,239,12,224,105,25,27,122,77,114,95,92,43,151,221,212,31,242,155,106,49,26,18,225,117,9,113,43,48,251,43,170,46,220,147,118,79,96,18,198,87,155,77,124,21,40,222,39,112,240,70,49,127,10,2,102,78,96,110,127,0,1,43,40,35,117,25,22,120,29,156,18,42,99,106,206,35,66,88,53,125,63,231,237,32,246,44,30,17,62,40,88,39,87,248,182,24] := by
  rw [← slice_slice proofBytes 26183 1024 352 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19FoldPart00_read : slice proofBytes 26535 128 = scanOpen19FoldPart00 := by
  rw [scanOpen19FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen19FoldPart00
theorem scanOpen19Fold_canonical : canonical (slice proofBytes 26535 128) := by
  rw [scanOpen19FoldPart00_read]
  exact scanOpen19FoldPart00_canonical
#print axioms scanOpen19Fold_canonical
end AspisRefine.Pinned
