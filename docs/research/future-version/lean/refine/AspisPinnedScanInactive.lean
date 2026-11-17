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
def scanInactivePart00 : Bytes := ([0,0,0,0,0,0,0,0,863329223,1007486469,1721116756,997706120,1834414165,1832038896,992546709,13877736,1913782331,123962636,393037565,1278510550,1532567821,1311816763,1635356972,1657362867,1557055350,541197248,1683071326,296559514,579124774,1053880795,746478975,846479640] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanInactivePart00_canonical : canonical scanInactivePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanInactivePart00Part0 : slice proofBytes 7495 128 = octets [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50] := by
  rw [← slice_slice proofBytes 7216 1024 279 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanInactivePart00_read : slice proofBytes 7495 128 = scanInactivePart00 := by
  rw [scanInactivePart00Part0]
  all_goals rfl
def scanInactivePart01 : Bytes := ([1914215988,1047338386,564240331,406657366,1937769060,458723684,1648047494,951087951,1313158935,880638671,959519654,905521034,951148398,1437948869,1470030706,1333093950,1672760903,1453637501,797336624,228475280,319836039,1505806864,1084255547,378085413,984789774,311596910,655651083,1961483256,844261772,128083469,1601503095,780112270] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanInactivePart01_canonical : canonical scanInactivePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanInactivePart01Part0 : slice proofBytes 7623 128 = octets [52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56,23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46] := by
  rw [← slice_slice proofBytes 7216 1024 407 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanInactivePart01_read : slice proofBytes 7623 128 = scanInactivePart01 := by
  rw [scanInactivePart01Part0]
  all_goals rfl
attribute [local irreducible] scanInactivePart00 scanInactivePart01
theorem scanInactive_canonical : canonical (slice proofBytes 7495 256) := by
  rw [slice_join proofBytes 7495 128 128]
  rw [scanInactivePart00_read, scanInactivePart01_read]
  apply HonestEncodingCanonical.append _ _ scanInactivePart00_canonical
  exact scanInactivePart01_canonical
#print axioms scanInactive_canonical
end AspisRefine.Pinned
