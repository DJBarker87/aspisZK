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
def scanOpen20FoldPart00 : Bytes := ([1881013871,1035744860,61994810,516246280,1034365289,2104827552,180378599,205634030,1298452439,1385624847,792921737,403206733,930822985,1931064183,1155485318,1850110454,806800040,771650944,1653048457,661738300,1848833310,1166442929,1024369118,896436944,2061788922,38071859,656236101,1287196094,887181103,1432278893,1244384249,410263093] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20FoldPart00_canonical : canonical scanOpen20FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20FoldPart00Part0 : slice proofBytes 27367 128 = octets [111,254,29,112,92,54,188,61,58,247,177,3,8,75,197,30,105,41,167,61,160,30,117,125,231,91,192,10,238,185,65,12,215,207,100,77,15,245,150,82,137,6,67,47,77,114,8,24,73,59,123,55,119,179,25,115,134,78,223,68,246,113,70,110,168,202,22,48,128,117,254,45,137,132,135,98,60,83,113,39,30,245,50,110,177,129,134,69,222,161,14,61,208,138,110,53,250,102,228,122,51,238,68,2,69,94,29,39,190,13,185,76,47,79,225,52,109,215,94,85,249,203,43,74,53,30,116,24] := by
  rw [← slice_slice proofBytes 27207 1024 160 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20FoldPart00_read : slice proofBytes 27367 128 = scanOpen20FoldPart00 := by
  rw [scanOpen20FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen20FoldPart00
theorem scanOpen20Fold_canonical : canonical (slice proofBytes 27367 128) := by
  rw [scanOpen20FoldPart00_read]
  exact scanOpen20FoldPart00_canonical
#print axioms scanOpen20Fold_canonical
end AspisRefine.Pinned
