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
def scanOpen06FoldPart00 : Bytes := ([1171302650,963217445,940681125,67124936,2079262504,1808316030,1640258479,1386900644,1742193641,1715264163,1050258775,269108466,136251465,929393120,1575655727,1641436267,1761388297,769045011,2000090456,1234619950,1708416170,175612760,470282160,1688936083,2062991372,731873582,1873124577,489682820,1843765066,1711455047,1571057946,2008689772] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06FoldPart00_canonical : canonical scanOpen06FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06FoldPart00Part0 : slice proofBytes 15719 128 = octets [250,168,208,69,37,136,105,57,165,167,17,56,200,62,0,4,40,7,239,123,126,182,200,107,175,91,196,97,164,108,170,82,233,195,215,103,163,218,60,102,87,173,153,62,242,68,10,16,73,8,31,8,224,105,101,55,47,153,234,93,107,84,214,97,9,167,252,104,19,178,214,45,88,245,54,119,46,206,150,73,170,92,212,101,88,163,119,10,176,239,7,28,147,30,171,100,12,192,246,122,46,129,159,43,225,156,165,111,132,247,47,29,74,159,229,109,71,187,2,102,26,113,164,93,108,44,186,119] := by
  rw [← slice_slice proofBytes 15408 1024 311 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06FoldPart00_read : slice proofBytes 15719 128 = scanOpen06FoldPart00 := by
  rw [scanOpen06FoldPart00Part0]
  all_goals rfl
attribute [local irreducible] scanOpen06FoldPart00
theorem scanOpen06Fold_canonical : canonical (slice proofBytes 15719 128) := by
  rw [scanOpen06FoldPart00_read]
  exact scanOpen06FoldPart00_canonical
#print axioms scanOpen06Fold_canonical
end AspisRefine.Pinned
