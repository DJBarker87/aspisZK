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
def scanOpen14FoldPart00 : Bytes := ([849564279,461335405,1693757287,1871756562,1293440652,279747282,272580620,1075997271,551791379,302325588,260926797,935086569,144283278,362994600,1644812250,2114065889,499196213,1564382105,134122,1420910026,841594226,1219452256,358532461,924746006,1500034734,1568112534,844121774,1502790556,1311613258,1229967278,1805055571,975914911] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14FoldPart00_canonical : canonical scanOpen14FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14FoldPart00Part0 : slice proofBytes 22375 128 = octets [119,82,163,50,109,107,127,27,103,175,244,100,18,189,144,111,140,86,24,77,210,154,172,16,12,64,63,16,87,106,34,64,19,171,227,32,84,31,5,18,77,109,141,15,233,73,188,55,142,150,153,8,168,219,162,21,218,215,9,98,225,21,2,126,53,33,193,29,153,147,62,93,234,11,2,0,202,93,177,84,114,181,41,50,96,93,175,72,109,197,94,21,22,129,30,55,174,182,104,89,150,127,119,93,174,70,80,50,156,195,146,89,74,161,45,78,174,207,79,73,83,246,150,107,159,71,43,58] := by
  rw [← slice_slice proofBytes 22087 1024 288 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14FoldPart00_read : slice proofBytes 22375 128 = scanOpen14FoldPart00 := by
  rw [scanOpen14FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen14FoldPart00
theorem scanOpen14Fold_canonical : canonical (slice proofBytes 22375 128) := by
  rw [scanOpen14FoldPart00_read]
  exact scanOpen14FoldPart00_canonical
#print axioms scanOpen14Fold_canonical
end AspisRefine.Pinned
