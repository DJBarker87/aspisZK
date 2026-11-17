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
def scanOpen03FoldPart00 : Bytes := ([521611371,1917182718,1101102079,1410273161,556473653,1566076000,2007026357,515759139,1229035899,1446263545,840781188,2056146891,286185204,128145788,107441349,121600591,1257314670,664375803,2048986201,98174361,860718314,802807845,330079260,1472621434,822075722,1298176127,965964650,981422407,1569440503,2032845351,590236152,694411524] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03FoldPart00_canonical : canonical scanOpen03FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03FoldPart00Part0 : slice proofBytes 13223 128 = octets [107,40,23,31,254,226,69,114,255,123,161,65,137,15,15,84,53,29,43,33,96,108,88,93,181,202,160,119,35,220,189,30,123,153,65,73,249,58,52,86,132,77,29,50,203,79,142,122,244,214,14,17,124,89,163,7,197,108,103,6,79,122,63,7,110,25,241,74,251,145,153,39,89,12,33,122,153,5,218,5,234,132,77,51,37,224,217,47,28,156,172,19,122,107,198,87,74,225,255,48,127,152,96,77,106,115,147,57,71,81,127,58,247,194,139,93,39,194,42,121,248,73,46,35,4,225,99,41] := by
  rw [← slice_slice proofBytes 12336 1024 887 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03FoldPart00_read : slice proofBytes 13223 128 = scanOpen03FoldPart00 := by
  rw [scanOpen03FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen03FoldPart00
theorem scanOpen03Fold_canonical : canonical (slice proofBytes 13223 128) := by
  rw [scanOpen03FoldPart00_read]
  exact scanOpen03FoldPart00_canonical
#print axioms scanOpen03Fold_canonical
end AspisRefine.Pinned
