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
def scanOpen20BasePart00 : Bytes := ([353841331,1137146335,77861233,1681068372,1488799957,1381464848,1229446076,1758075203,1983278018,714362001,1982423339,219663633,1531754930,1424559409,630926815,504872945,1600741425,833901077,441095542,1976125603,1148307567,1722059709,654350388,1540592033,1272702646,177295514,408709350,54478200,1799758917,1550251324,1228789446,534701151] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20BasePart00_canonical : canonical scanOpen20BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20BasePart00Part0 : slice proofBytes 26695 128 = octets [179,48,23,21,223,121,199,67,113,17,164,4,84,17,51,100,213,72,189,88,16,123,87,82,188,219,71,73,67,25,202,104,194,107,54,118,145,76,148,42,43,97,41,118,17,205,23,13,178,185,76,91,49,13,233,84,223,45,155,37,241,191,23,30,49,96,105,95,21,82,180,49,118,149,74,26,163,72,201,117,111,200,113,68,189,139,164,102,52,152,0,39,161,145,211,91,182,230,219,75,154,80,145,10,230,104,92,24,120,69,63,3,69,36,70,107,60,245,102,92,198,214,61,73,95,228,222,31] := by
  rw [← slice_slice proofBytes 26183 1024 512 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20BasePart00_read : slice proofBytes 26695 128 = scanOpen20BasePart00 := by
  rw [scanOpen20BasePart00Part0]
  all_goals rfl
def scanOpen20BasePart01 : Bytes := ([1035337475,1529798725,1355801220,41581486,97414014,580728068,1829249574,110750103,226082487,678172555,32300955,1701979119,1172422925,630312714,402179090,1850930168,422722241,584684470,439943088,120101042,2122788582,1554419663,1053014023,416221675,2122279915,2032211543,974554862,725133972,720475959,881623164,775471745,601322536] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20BasePart01_canonical : canonical scanOpen20BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20BasePart01Part0 : slice proofBytes 26823 128 = octets [3,255,181,61,69,224,46,91,132,226,207,80,174,123,122,2,126,107,206,5,4,53,157,34,38,34,8,109,151,233,153,6,183,190,121,13,139,23,108,40,155,223,236,1,239,35,114,101,13,193,225,69,10,207,145,37,18,196,248,23,248,243,82,110,193,58,50,25,182,147,217,34,176,255,56,26,178,152,40,7,230,46,135,126,207,143,166,92,7,184,195,62,235,9,207,24,235,107,127,126,87,22,33,121,238,134,22,58,148,170,56,43,55,151,241,42,124,128,140,52,129,194,56,46,40,116,215,35] := by
  rw [← slice_slice proofBytes 26183 1024 640 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20BasePart01_read : slice proofBytes 26823 128 = scanOpen20BasePart01 := by
  rw [scanOpen20BasePart01Part0]
  all_goals rfl
def scanOpen20BasePart02 : Bytes := ([177775942,1711665587,1375441282,188861962,823421956,1526084850,713726595,1016478435,846167599,24778841,1043094103,240923131,461914291,362290835,1895979030,1116815168,191395318,1084476848,1383096867,1396538791,860877907,984039413,4852534,1261885705,550436518,868325076,1587595741,526559762,1914556780,1344008108,1466342772,293671584] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20BasePart02_canonical : canonical scanOpen20BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20BasePart02Part0 : slice proofBytes 26951 128 = octets [70,165,152,10,179,241,5,102,130,145,251,81,10,206,65,11,4,108,20,49,242,52,246,90,131,154,138,42,227,58,150,60,47,126,111,50,89,24,122,1,87,90,44,62,251,49,92,14,179,64,136,27,147,30,152,21,22,88,2,113,64,63,145,66,246,117,104,11,176,205,163,64,35,98,112,82,167,125,61,83,83,244,79,51,245,63,167,58,54,11,74,0,9,217,54,75,166,254,206,32,212,150,193,51,221,201,160,94,18,170,98,31,108,209,29,114,172,239,27,80,116,157,102,87,160,18,129,17] := by
  rw [← slice_slice proofBytes 26183 1024 768 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20BasePart02_read : slice proofBytes 26951 128 = scanOpen20BasePart02 := by
  rw [scanOpen20BasePart02Part0]
  all_goals rfl
def scanOpen20BasePart03 : Bytes := ([2041137592,660363807,1998301092,1154762905,465278189,769611854,2009940262,1001993307,2130552549,1948703858,1252836956,1441874025,1318422628,241225508,51898351,443605945,1170522090,954847125,929065735,1469544933,1014757821,1610837739,650432974,1481165409,1031261780,1636338174,1708110411,372773884,1183994131,697666640,1016451066,770720931] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20BasePart03_canonical : canonical scanOpen20BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20BasePart03Part0 : slice proofBytes 27079 128 = octets [184,73,169,121,31,90,92,39,164,167,27,119,153,72,212,68,237,148,187,27,78,88,223,45,38,65,205,119,91,52,185,59,229,166,253,126,114,220,38,116,92,198,172,74,105,64,241,85,100,136,149,78,36,207,96,14,239,231,23,3,185,227,112,26,234,191,196,69,149,207,233,56,7,107,96,55,229,121,151,87,189,249,123,60,235,110,3,96,206,209,196,38,97,202,72,88,84,206,119,61,254,137,136,97,75,178,207,101,252,19,56,22,19,81,146,70,80,140,149,41,250,207,149,60,163,68,240,45] := by
  rw [← slice_slice proofBytes 26183 1024 896 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20BasePart03_read : slice proofBytes 27079 128 = scanOpen20BasePart03 := by
  rw [scanOpen20BasePart03Part0]
  all_goals rfl
def scanOpen20BasePart04 : Bytes := ([825955677,1065429324,1168630567,1380513662,1775758589,1532043197,417518524,1193973684,1604080280,614714763,1594068083,1400940443,444867110,2049251909,1877871082,898092741,1710894483,712763853,1782078699,2050565630,1812764691,126300710,1011991439,1581155754] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen20BasePart04_canonical : canonical scanOpen20BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen20BasePart04Part0 : slice proofBytes 27207 96 = octets [93,21,59,49,76,41,129,63,39,227,167,69,126,247,72,82,253,236,215,105,189,31,81,91,188,211,226,24,180,151,42,71,152,82,156,95,139,205,163,36,115,140,3,95,155,167,128,83,38,34,132,26,69,26,37,122,234,9,238,111,197,206,135,53,147,45,250,101,205,233,123,42,235,92,56,106,254,37,57,122,19,152,12,108,38,50,135,7,143,195,81,60,170,133,62,94] := by
  rw [← slice_slice proofBytes 27207 1024 0 96 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen20BasePart04_read : slice proofBytes 27207 96 = scanOpen20BasePart04 := by
  rw [scanOpen20BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen20BasePart00 scanOpen20BasePart01 scanOpen20BasePart02 scanOpen20BasePart03 scanOpen20BasePart04
theorem scanOpen20Base_canonical : canonical (slice proofBytes 26695 608) := by
  rw [slice_join proofBytes 26695 128 480]
  rw [slice_join proofBytes 26823 128 352]
  rw [slice_join proofBytes 26951 128 224]
  rw [slice_join proofBytes 27079 128 96]
  rw [scanOpen20BasePart00_read, scanOpen20BasePart01_read, scanOpen20BasePart02_read, scanOpen20BasePart03_read, scanOpen20BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen20BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen20BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen20BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen20BasePart03_canonical
  exact scanOpen20BasePart04_canonical
#print axioms scanOpen20Base_canonical
end AspisRefine.Pinned
