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
def scanOpen17FoldPart00 : Bytes := ([614866616,272028030,2020040194,1489629467,1961906925,236330372,602084860,1529934064,2082912948,853445818,715090065,820961875,66435979,249670604,144318326,292557306,1201297403,1229265722,240019941,1872122372,1595144337,426455124,1088462061,1993089280,1814049183,1788289697,1512601199,1772455516,1141161567,1857052918,827602415,1132004696] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17FoldPart00_canonical : canonical scanOpen17FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17FoldPart00Part0 : slice proofBytes 24871 128 = octets [184,30,166,36,126,209,54,16,2,94,103,120,27,241,201,88,237,82,240,116,132,29,22,14,252,21,227,35,240,240,48,91,180,186,38,124,186,140,222,50,145,104,159,42,83,226,238,48,139,187,245,3,204,171,225,14,118,31,154,8,250,17,112,17,251,87,154,71,58,27,69,73,229,105,78,14,4,82,150,111,145,248,19,95,84,48,107,25,237,156,224,64,0,33,204,118,159,49,32,108,161,34,151,106,111,118,40,90,92,134,165,105,95,190,4,68,246,96,176,110,239,53,84,49,88,5,121,67] := by
  rw [← slice_slice proofBytes 24135 1024 736 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17FoldPart00_read : slice proofBytes 24871 128 = scanOpen17FoldPart00 := by
  rw [scanOpen17FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen17FoldPart00
theorem scanOpen17Fold_canonical : canonical (slice proofBytes 24871 128) := by
  rw [scanOpen17FoldPart00_read]
  exact scanOpen17FoldPart00_canonical
#print axioms scanOpen17Fold_canonical
end AspisRefine.Pinned
