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
def scanOpen08FoldPart00 : Bytes := ([497070964,1270909130,1493918469,2065091083,1932606819,2062670631,352493878,1025026967,450624363,2092851469,1673492727,935767729,2093607829,2050523019,1538290219,1038500666,513620237,368303539,957573256,667775616,1970551294,771204973,2018351489,562193214,763079716,1432934704,746181863,21129808,818031142,1541782676,1736906508,1821809185] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08FoldPart00_canonical : canonical scanOpen08FoldPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08FoldPart00Part0 : slice proofBytes 17383 73 = octets [116,179,160,29,202,136,192,75,5,99,11,89,11,202,22,123,99,61,49,115,39,219,241,122,54,161,2,21,151,171,24,61,107,251,219,26,13,97,190,124,247,120,191,99,177,174,198,55,149,235,201,124,139,127,56,122,43,114,176,91,58,67,230,61,13,57,157,30,179,221,243,21,136] := by
  rw [← slice_slice proofBytes 16432 1024 951 73 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08FoldPart00Part1 : slice proofBytes 17456 55 = octets [104,19,57,128,114,205,39,254,57,116,117,109,167,247,45,129,153,77,120,62,99,130,33,36,172,123,45,48,217,104,85,231,212,121,44,80,106,66,1,38,42,194,48,148,188,229,91,12,23,135,103,33,154,150,108] := by
  rw [← slice_slice proofBytes 17456 919 0 55 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08FoldPart00_read : slice proofBytes 17383 128 = scanOpen08FoldPart00 := by
  rw [slice_join proofBytes 17383 73 55]
  rw [scanOpen08FoldPart00Part0, scanOpen08FoldPart00Part1]
  all_goals rfl
attribute [local irreducible] scanOpen08FoldPart00
theorem scanOpen08Fold_canonical : canonical (slice proofBytes 17383 128) := by
  rw [scanOpen08FoldPart00_read]
  exact scanOpen08FoldPart00_canonical
#print axioms scanOpen08Fold_canonical
end AspisRefine.Pinned
