import AspisPinnedFirstRow
import AspisPinnedMergedTreeSlice

/-! Imported exact statement and axiom audit of all Round 34 declarations. -/
#print AspisRefine.PinnedProgramAgreement.Agrees
#print AspisRefine.Pinned.RecordedAgreement
#print AspisRefine.Pinned.pinnedInput
#print AspisRefine.Pinned.mergedTreeSlice
#print AspisRefine.PinnedCertificates.ascend
#check @AspisRefine.Pinned.octets_length
#print axioms AspisRefine.Pinned.octets_length
#check @AspisRefine.Pinned.byteState_bytes
#print axioms AspisRefine.Pinned.byteState_bytes
#check @AspisRefine.Pinned.first_row_trace_of_recorded
#print axioms AspisRefine.Pinned.first_row_trace_of_recorded
#check @AspisRefine.Pinned.first_row_addresses_of_recorded
#print axioms AspisRefine.Pinned.first_row_addresses_of_recorded
#check @AspisRefine.Pinned.pinned_public_abstraction
#print axioms AspisRefine.Pinned.pinned_public_abstraction
#check @AspisRefine.Pinned.pinned_root
#print axioms AspisRefine.Pinned.pinned_root
#check @AspisRefine.Pinned.pinned_message_zero
#print axioms AspisRefine.Pinned.pinned_message_zero
#check @AspisRefine.Pinned.pairs00_subset
#print axioms AspisRefine.Pinned.pairs00_subset
#check @AspisRefine.Pinned.pairs01_subset
#print axioms AspisRefine.Pinned.pairs01_subset
#check @AspisRefine.Pinned.pairs02_subset
#print axioms AspisRefine.Pinned.pairs02_subset
#check @AspisRefine.Pinned.pairs03_subset
#print axioms AspisRefine.Pinned.pairs03_subset
#check @AspisRefine.Pinned.pairs04_subset
#print axioms AspisRefine.Pinned.pairs04_subset
#check @AspisRefine.Pinned.pairs05_subset
#print axioms AspisRefine.Pinned.pairs05_subset
#check @AspisRefine.Pinned.pairs06_subset
#print axioms AspisRefine.Pinned.pairs06_subset
#check @AspisRefine.Pinned.pairs07_subset
#print axioms AspisRefine.Pinned.pairs07_subset
#check @AspisRefine.Pinned.pairs08_subset
#print axioms AspisRefine.Pinned.pairs08_subset
#check @AspisRefine.Pinned.pairs09_subset
#print axioms AspisRefine.Pinned.pairs09_subset
#check @AspisRefine.Pinned.pairs10_subset
#print axioms AspisRefine.Pinned.pairs10_subset
#check @AspisRefine.Pinned.pairs11_subset
#print axioms AspisRefine.Pinned.pairs11_subset
#check @AspisRefine.Pinned.pairs12_subset
#print axioms AspisRefine.Pinned.pairs12_subset
#check @AspisRefine.Pinned.pairs13_subset
#print axioms AspisRefine.Pinned.pairs13_subset
#check @AspisRefine.Pinned.pairs14_subset
#print axioms AspisRefine.Pinned.pairs14_subset
#check @AspisRefine.Pinned.pairs15_subset
#print axioms AspisRefine.Pinned.pairs15_subset
#check @AspisRefine.Pinned.pairs16_subset
#print axioms AspisRefine.Pinned.pairs16_subset
#check @AspisRefine.Pinned.pairs17_subset
#print axioms AspisRefine.Pinned.pairs17_subset
#check @AspisRefine.Pinned.pairs18_subset
#print axioms AspisRefine.Pinned.pairs18_subset
#check @AspisRefine.Pinned.pairs19_subset
#print axioms AspisRefine.Pinned.pairs19_subset
#check @AspisRefine.Pinned.pairs20_subset
#print axioms AspisRefine.Pinned.pairs20_subset
#check @AspisRefine.Pinned.pairs21_subset
#print axioms AspisRefine.Pinned.pairs21_subset
#check @AspisRefine.Pinned.pairs22_subset
#print axioms AspisRefine.Pinned.pairs22_subset
#check @AspisRefine.Pinned.pairs23_subset
#print axioms AspisRefine.Pinned.pairs23_subset
#check @AspisRefine.Pinned.pairs24_subset
#print axioms AspisRefine.Pinned.pairs24_subset
#check @AspisRefine.Pinned.pairs25_subset
#print axioms AspisRefine.Pinned.pairs25_subset
#check @AspisRefine.Pinned.pairs26_subset
#print axioms AspisRefine.Pinned.pairs26_subset
#check @AspisRefine.Pinned.pairs27_subset
#print axioms AspisRefine.Pinned.pairs27_subset
#check @AspisRefine.Pinned.pairs28_subset
#print axioms AspisRefine.Pinned.pairs28_subset
#check @AspisRefine.Pinned.pairs29_subset
#print axioms AspisRefine.Pinned.pairs29_subset
#check @AspisRefine.Pinned.pairs30_subset
#print axioms AspisRefine.Pinned.pairs30_subset
#check @AspisRefine.Pinned.pairs31_subset
#print axioms AspisRefine.Pinned.pairs31_subset
#check @AspisRefine.Pinned.pairs32_subset
#print axioms AspisRefine.Pinned.pairs32_subset
#check @AspisRefine.Pinned.pairs33_subset
#print axioms AspisRefine.Pinned.pairs33_subset
#check @AspisRefine.Pinned.answer0000
#print axioms AspisRefine.Pinned.answer0000
#check @AspisRefine.Pinned.answer0001
#print axioms AspisRefine.Pinned.answer0001
#check @AspisRefine.Pinned.answer0002
#print axioms AspisRefine.Pinned.answer0002
#check @AspisRefine.Pinned.answer0003
#print axioms AspisRefine.Pinned.answer0003
#check @AspisRefine.Pinned.answer0136
#print axioms AspisRefine.Pinned.answer0136
#check @AspisRefine.Pinned.answer0158
#print axioms AspisRefine.Pinned.answer0158
#check @AspisRefine.Pinned.answer0180
#print axioms AspisRefine.Pinned.answer0180
#check @AspisRefine.Pinned.answer0202
#print axioms AspisRefine.Pinned.answer0202
#check @AspisRefine.Pinned.answer0224
#print axioms AspisRefine.Pinned.answer0224
#check @AspisRefine.Pinned.answer0246
#print axioms AspisRefine.Pinned.answer0246
#check @AspisRefine.Pinned.answer0268
#print axioms AspisRefine.Pinned.answer0268
#check @AspisRefine.Pinned.answer0290
#print axioms AspisRefine.Pinned.answer0290
#check @AspisRefine.Pinned.answer0312
#print axioms AspisRefine.Pinned.answer0312
#check @AspisRefine.Pinned.answer0334
#print axioms AspisRefine.Pinned.answer0334
#check @AspisRefine.Pinned.answer0356
#print axioms AspisRefine.Pinned.answer0356
#check @AspisRefine.Pinned.answer0377
#print axioms AspisRefine.Pinned.answer0377
#check @AspisRefine.Pinned.answer0398
#print axioms AspisRefine.Pinned.answer0398
#check @AspisRefine.Pinned.answer0418
#print axioms AspisRefine.Pinned.answer0418
#check @AspisRefine.Pinned.answer0437
#print axioms AspisRefine.Pinned.answer0437
#check @AspisRefine.Pinned.recordedPairs_length
#print axioms AspisRefine.Pinned.recordedPairs_length
#check @AspisRefine.Pinned.leaf10_address
#print axioms AspisRefine.Pinned.leaf10_address
#check @AspisRefine.Pinned.sibling28359_read
#print axioms AspisRefine.Pinned.sibling28359_read
#check @AspisRefine.Pinned.sibling29063_read
#print axioms AspisRefine.Pinned.sibling29063_read
#check @AspisRefine.Pinned.sibling29767_read
#print axioms AspisRefine.Pinned.sibling29767_read
#check @AspisRefine.Pinned.sibling30471_read
#print axioms AspisRefine.Pinned.sibling30471_read
#check @AspisRefine.Pinned.sibling31175_read
#print axioms AspisRefine.Pinned.sibling31175_read
#check @AspisRefine.Pinned.sibling31879_read
#print axioms AspisRefine.Pinned.sibling31879_read
#check @AspisRefine.Pinned.sibling32583_read
#print axioms AspisRefine.Pinned.sibling32583_read
#check @AspisRefine.Pinned.sibling33287_read
#print axioms AspisRefine.Pinned.sibling33287_read
#check @AspisRefine.Pinned.sibling33991_read
#print axioms AspisRefine.Pinned.sibling33991_read
#check @AspisRefine.Pinned.sibling34695_read
#print axioms AspisRefine.Pinned.sibling34695_read
#check @AspisRefine.Pinned.sibling35335_read
#print axioms AspisRefine.Pinned.sibling35335_read
#check @AspisRefine.Pinned.sibling36007_read
#print axioms AspisRefine.Pinned.sibling36007_read
#check @AspisRefine.Pinned.sibling36615_read
#print axioms AspisRefine.Pinned.sibling36615_read
#check @AspisRefine.Pinned.sibling37191_read
#print axioms AspisRefine.Pinned.sibling37191_read
#check @AspisRefine.Pinned.branch14_source
#print axioms AspisRefine.Pinned.branch14_source
#check @AspisRefine.Pinned.branch14_eval_of_recorded
#print axioms AspisRefine.Pinned.branch14_eval_of_recorded
#check @AspisRefine.Pinned.merged_tree_slice_authenticated_of_recorded
#print axioms AspisRefine.Pinned.merged_tree_slice_authenticated_of_recorded
#check @AspisRefine.Pinned.pair0000_mem
#print axioms AspisRefine.Pinned.pair0000_mem
#check @AspisRefine.Pinned.pair0001_mem
#print axioms AspisRefine.Pinned.pair0001_mem
#check @AspisRefine.Pinned.pair0002_mem
#print axioms AspisRefine.Pinned.pair0002_mem
#check @AspisRefine.Pinned.pair0003_mem
#print axioms AspisRefine.Pinned.pair0003_mem
#check @AspisRefine.Pinned.pair0004_mem
#print axioms AspisRefine.Pinned.pair0004_mem
#check @AspisRefine.Pinned.pair0005_mem
#print axioms AspisRefine.Pinned.pair0005_mem
#check @AspisRefine.Pinned.pair0006_mem
#print axioms AspisRefine.Pinned.pair0006_mem
#check @AspisRefine.Pinned.pair0007_mem
#print axioms AspisRefine.Pinned.pair0007_mem
#check @AspisRefine.Pinned.pair0008_mem
#print axioms AspisRefine.Pinned.pair0008_mem
#check @AspisRefine.Pinned.pair0009_mem
#print axioms AspisRefine.Pinned.pair0009_mem
#check @AspisRefine.Pinned.pair0010_mem
#print axioms AspisRefine.Pinned.pair0010_mem
#check @AspisRefine.Pinned.pair0011_mem
#print axioms AspisRefine.Pinned.pair0011_mem
#check @AspisRefine.Pinned.pair0012_mem
#print axioms AspisRefine.Pinned.pair0012_mem
#check @AspisRefine.Pinned.pair0013_mem
#print axioms AspisRefine.Pinned.pair0013_mem
#check @AspisRefine.Pinned.pair0014_mem
#print axioms AspisRefine.Pinned.pair0014_mem
#check @AspisRefine.Pinned.pair0015_mem
#print axioms AspisRefine.Pinned.pair0015_mem
#check @AspisRefine.Pinned.pair0016_mem
#print axioms AspisRefine.Pinned.pair0016_mem
#check @AspisRefine.Pinned.pair0017_mem
#print axioms AspisRefine.Pinned.pair0017_mem
#check @AspisRefine.Pinned.pair0018_mem
#print axioms AspisRefine.Pinned.pair0018_mem
#check @AspisRefine.Pinned.pair0019_mem
#print axioms AspisRefine.Pinned.pair0019_mem
#check @AspisRefine.Pinned.pair0020_mem
#print axioms AspisRefine.Pinned.pair0020_mem
#check @AspisRefine.Pinned.pair0021_mem
#print axioms AspisRefine.Pinned.pair0021_mem
#check @AspisRefine.Pinned.pair0022_mem
#print axioms AspisRefine.Pinned.pair0022_mem
#check @AspisRefine.Pinned.pair0023_mem
#print axioms AspisRefine.Pinned.pair0023_mem
#check @AspisRefine.Pinned.pair0024_mem
#print axioms AspisRefine.Pinned.pair0024_mem
#check @AspisRefine.Pinned.pair0025_mem
#print axioms AspisRefine.Pinned.pair0025_mem
#check @AspisRefine.Pinned.pair0026_mem
#print axioms AspisRefine.Pinned.pair0026_mem
#check @AspisRefine.Pinned.pair0027_mem
#print axioms AspisRefine.Pinned.pair0027_mem
#check @AspisRefine.Pinned.pair0028_mem
#print axioms AspisRefine.Pinned.pair0028_mem
#check @AspisRefine.Pinned.pair0029_mem
#print axioms AspisRefine.Pinned.pair0029_mem
#check @AspisRefine.Pinned.pair0030_mem
#print axioms AspisRefine.Pinned.pair0030_mem
#check @AspisRefine.Pinned.pair0031_mem
#print axioms AspisRefine.Pinned.pair0031_mem
#check @AspisRefine.Pinned.pair0032_mem
#print axioms AspisRefine.Pinned.pair0032_mem
#check @AspisRefine.Pinned.pair0033_mem
#print axioms AspisRefine.Pinned.pair0033_mem
#check @AspisRefine.Pinned.pair0034_mem
#print axioms AspisRefine.Pinned.pair0034_mem
#check @AspisRefine.Pinned.pair0035_mem
#print axioms AspisRefine.Pinned.pair0035_mem
#check @AspisRefine.Pinned.pair0036_mem
#print axioms AspisRefine.Pinned.pair0036_mem
#check @AspisRefine.Pinned.pair0037_mem
#print axioms AspisRefine.Pinned.pair0037_mem
#check @AspisRefine.Pinned.pair0038_mem
#print axioms AspisRefine.Pinned.pair0038_mem
#check @AspisRefine.Pinned.pair0039_mem
#print axioms AspisRefine.Pinned.pair0039_mem
#check @AspisRefine.Pinned.pair0040_mem
#print axioms AspisRefine.Pinned.pair0040_mem
#check @AspisRefine.Pinned.pair0041_mem
#print axioms AspisRefine.Pinned.pair0041_mem
#check @AspisRefine.Pinned.pair0042_mem
#print axioms AspisRefine.Pinned.pair0042_mem
#check @AspisRefine.Pinned.pair0043_mem
#print axioms AspisRefine.Pinned.pair0043_mem
#check @AspisRefine.Pinned.pair0044_mem
#print axioms AspisRefine.Pinned.pair0044_mem
#check @AspisRefine.Pinned.pair0045_mem
#print axioms AspisRefine.Pinned.pair0045_mem
#check @AspisRefine.Pinned.pair0046_mem
#print axioms AspisRefine.Pinned.pair0046_mem
#check @AspisRefine.Pinned.pair0047_mem
#print axioms AspisRefine.Pinned.pair0047_mem
#check @AspisRefine.Pinned.pair0048_mem
#print axioms AspisRefine.Pinned.pair0048_mem
#check @AspisRefine.Pinned.pair0049_mem
#print axioms AspisRefine.Pinned.pair0049_mem
#check @AspisRefine.Pinned.pair0050_mem
#print axioms AspisRefine.Pinned.pair0050_mem
#check @AspisRefine.Pinned.pair0051_mem
#print axioms AspisRefine.Pinned.pair0051_mem
#check @AspisRefine.Pinned.pair0052_mem
#print axioms AspisRefine.Pinned.pair0052_mem
#check @AspisRefine.Pinned.pair0053_mem
#print axioms AspisRefine.Pinned.pair0053_mem
#check @AspisRefine.Pinned.pair0054_mem
#print axioms AspisRefine.Pinned.pair0054_mem
#check @AspisRefine.Pinned.pair0055_mem
#print axioms AspisRefine.Pinned.pair0055_mem
#check @AspisRefine.Pinned.pair0056_mem
#print axioms AspisRefine.Pinned.pair0056_mem
#check @AspisRefine.Pinned.pair0057_mem
#print axioms AspisRefine.Pinned.pair0057_mem
#check @AspisRefine.Pinned.pair0058_mem
#print axioms AspisRefine.Pinned.pair0058_mem
#check @AspisRefine.Pinned.pair0059_mem
#print axioms AspisRefine.Pinned.pair0059_mem
#check @AspisRefine.Pinned.pair0060_mem
#print axioms AspisRefine.Pinned.pair0060_mem
#check @AspisRefine.Pinned.pair0061_mem
#print axioms AspisRefine.Pinned.pair0061_mem
#check @AspisRefine.Pinned.pair0062_mem
#print axioms AspisRefine.Pinned.pair0062_mem
#check @AspisRefine.Pinned.pair0063_mem
#print axioms AspisRefine.Pinned.pair0063_mem
#check @AspisRefine.Pinned.pair0064_mem
#print axioms AspisRefine.Pinned.pair0064_mem
#check @AspisRefine.Pinned.pair0065_mem
#print axioms AspisRefine.Pinned.pair0065_mem
#check @AspisRefine.Pinned.pair0066_mem
#print axioms AspisRefine.Pinned.pair0066_mem
#check @AspisRefine.Pinned.pair0067_mem
#print axioms AspisRefine.Pinned.pair0067_mem
#check @AspisRefine.Pinned.pair0068_mem
#print axioms AspisRefine.Pinned.pair0068_mem
#check @AspisRefine.Pinned.pair0069_mem
#print axioms AspisRefine.Pinned.pair0069_mem
#check @AspisRefine.Pinned.pair0070_mem
#print axioms AspisRefine.Pinned.pair0070_mem
#check @AspisRefine.Pinned.pair0071_mem
#print axioms AspisRefine.Pinned.pair0071_mem
#check @AspisRefine.Pinned.pair0072_mem
#print axioms AspisRefine.Pinned.pair0072_mem
#check @AspisRefine.Pinned.pair0073_mem
#print axioms AspisRefine.Pinned.pair0073_mem
#check @AspisRefine.Pinned.pair0074_mem
#print axioms AspisRefine.Pinned.pair0074_mem
#check @AspisRefine.Pinned.pair0075_mem
#print axioms AspisRefine.Pinned.pair0075_mem
#check @AspisRefine.Pinned.pair0076_mem
#print axioms AspisRefine.Pinned.pair0076_mem
#check @AspisRefine.Pinned.pair0077_mem
#print axioms AspisRefine.Pinned.pair0077_mem
#check @AspisRefine.Pinned.pair0078_mem
#print axioms AspisRefine.Pinned.pair0078_mem
#check @AspisRefine.Pinned.pair0079_mem
#print axioms AspisRefine.Pinned.pair0079_mem
#check @AspisRefine.Pinned.pair0080_mem
#print axioms AspisRefine.Pinned.pair0080_mem
#check @AspisRefine.Pinned.pair0081_mem
#print axioms AspisRefine.Pinned.pair0081_mem
#check @AspisRefine.Pinned.pair0082_mem
#print axioms AspisRefine.Pinned.pair0082_mem
#check @AspisRefine.Pinned.pair0083_mem
#print axioms AspisRefine.Pinned.pair0083_mem
#check @AspisRefine.Pinned.pair0084_mem
#print axioms AspisRefine.Pinned.pair0084_mem
#check @AspisRefine.Pinned.pair0085_mem
#print axioms AspisRefine.Pinned.pair0085_mem
#check @AspisRefine.Pinned.pair0086_mem
#print axioms AspisRefine.Pinned.pair0086_mem
#check @AspisRefine.Pinned.pair0087_mem
#print axioms AspisRefine.Pinned.pair0087_mem
#check @AspisRefine.Pinned.pair0088_mem
#print axioms AspisRefine.Pinned.pair0088_mem
#check @AspisRefine.Pinned.pair0089_mem
#print axioms AspisRefine.Pinned.pair0089_mem
#check @AspisRefine.Pinned.pair0090_mem
#print axioms AspisRefine.Pinned.pair0090_mem
#check @AspisRefine.Pinned.pair0091_mem
#print axioms AspisRefine.Pinned.pair0091_mem
#check @AspisRefine.Pinned.pair0092_mem
#print axioms AspisRefine.Pinned.pair0092_mem
#check @AspisRefine.Pinned.pair0093_mem
#print axioms AspisRefine.Pinned.pair0093_mem
#check @AspisRefine.Pinned.pair0094_mem
#print axioms AspisRefine.Pinned.pair0094_mem
#check @AspisRefine.Pinned.pair0095_mem
#print axioms AspisRefine.Pinned.pair0095_mem
#check @AspisRefine.Pinned.pair0096_mem
#print axioms AspisRefine.Pinned.pair0096_mem
#check @AspisRefine.Pinned.pair0097_mem
#print axioms AspisRefine.Pinned.pair0097_mem
#check @AspisRefine.Pinned.pair0098_mem
#print axioms AspisRefine.Pinned.pair0098_mem
#check @AspisRefine.Pinned.pair0099_mem
#print axioms AspisRefine.Pinned.pair0099_mem
#check @AspisRefine.Pinned.pair0100_mem
#print axioms AspisRefine.Pinned.pair0100_mem
#check @AspisRefine.Pinned.pair0101_mem
#print axioms AspisRefine.Pinned.pair0101_mem
#check @AspisRefine.Pinned.pair0102_mem
#print axioms AspisRefine.Pinned.pair0102_mem
#check @AspisRefine.Pinned.pair0103_mem
#print axioms AspisRefine.Pinned.pair0103_mem
#check @AspisRefine.Pinned.pair0104_mem
#print axioms AspisRefine.Pinned.pair0104_mem
#check @AspisRefine.Pinned.pair0105_mem
#print axioms AspisRefine.Pinned.pair0105_mem
#check @AspisRefine.Pinned.pair0106_mem
#print axioms AspisRefine.Pinned.pair0106_mem
#check @AspisRefine.Pinned.pair0107_mem
#print axioms AspisRefine.Pinned.pair0107_mem
#check @AspisRefine.Pinned.pair0108_mem
#print axioms AspisRefine.Pinned.pair0108_mem
#check @AspisRefine.Pinned.pair0109_mem
#print axioms AspisRefine.Pinned.pair0109_mem
#check @AspisRefine.Pinned.pair0110_mem
#print axioms AspisRefine.Pinned.pair0110_mem
#check @AspisRefine.Pinned.pair0111_mem
#print axioms AspisRefine.Pinned.pair0111_mem
#check @AspisRefine.Pinned.pair0112_mem
#print axioms AspisRefine.Pinned.pair0112_mem
#check @AspisRefine.Pinned.pair0113_mem
#print axioms AspisRefine.Pinned.pair0113_mem
#check @AspisRefine.Pinned.pair0114_mem
#print axioms AspisRefine.Pinned.pair0114_mem
#check @AspisRefine.Pinned.pair0115_mem
#print axioms AspisRefine.Pinned.pair0115_mem
#check @AspisRefine.Pinned.pair0116_mem
#print axioms AspisRefine.Pinned.pair0116_mem
#check @AspisRefine.Pinned.pair0117_mem
#print axioms AspisRefine.Pinned.pair0117_mem
#check @AspisRefine.Pinned.pair0118_mem
#print axioms AspisRefine.Pinned.pair0118_mem
#check @AspisRefine.Pinned.pair0119_mem
#print axioms AspisRefine.Pinned.pair0119_mem
#check @AspisRefine.Pinned.pair0120_mem
#print axioms AspisRefine.Pinned.pair0120_mem
#check @AspisRefine.Pinned.pair0121_mem
#print axioms AspisRefine.Pinned.pair0121_mem
#check @AspisRefine.Pinned.pair0122_mem
#print axioms AspisRefine.Pinned.pair0122_mem
#check @AspisRefine.Pinned.pair0123_mem
#print axioms AspisRefine.Pinned.pair0123_mem
#check @AspisRefine.Pinned.pair0124_mem
#print axioms AspisRefine.Pinned.pair0124_mem
#check @AspisRefine.Pinned.pair0125_mem
#print axioms AspisRefine.Pinned.pair0125_mem
#check @AspisRefine.Pinned.pair0126_mem
#print axioms AspisRefine.Pinned.pair0126_mem
#check @AspisRefine.Pinned.pair0127_mem
#print axioms AspisRefine.Pinned.pair0127_mem
#check @AspisRefine.Pinned.pair0128_mem
#print axioms AspisRefine.Pinned.pair0128_mem
#check @AspisRefine.Pinned.pair0129_mem
#print axioms AspisRefine.Pinned.pair0129_mem
#check @AspisRefine.Pinned.pair0130_mem
#print axioms AspisRefine.Pinned.pair0130_mem
#check @AspisRefine.Pinned.pair0131_mem
#print axioms AspisRefine.Pinned.pair0131_mem
#check @AspisRefine.Pinned.pair0132_mem
#print axioms AspisRefine.Pinned.pair0132_mem
#check @AspisRefine.Pinned.pair0133_mem
#print axioms AspisRefine.Pinned.pair0133_mem
#check @AspisRefine.Pinned.pair0134_mem
#print axioms AspisRefine.Pinned.pair0134_mem
#check @AspisRefine.Pinned.pair0135_mem
#print axioms AspisRefine.Pinned.pair0135_mem
#check @AspisRefine.Pinned.pair0136_mem
#print axioms AspisRefine.Pinned.pair0136_mem
#check @AspisRefine.Pinned.pair0137_mem
#print axioms AspisRefine.Pinned.pair0137_mem
#check @AspisRefine.Pinned.pair0138_mem
#print axioms AspisRefine.Pinned.pair0138_mem
#check @AspisRefine.Pinned.pair0139_mem
#print axioms AspisRefine.Pinned.pair0139_mem
#check @AspisRefine.Pinned.pair0140_mem
#print axioms AspisRefine.Pinned.pair0140_mem
#check @AspisRefine.Pinned.pair0141_mem
#print axioms AspisRefine.Pinned.pair0141_mem
#check @AspisRefine.Pinned.pair0142_mem
#print axioms AspisRefine.Pinned.pair0142_mem
#check @AspisRefine.Pinned.pair0143_mem
#print axioms AspisRefine.Pinned.pair0143_mem
#check @AspisRefine.Pinned.pair0144_mem
#print axioms AspisRefine.Pinned.pair0144_mem
#check @AspisRefine.Pinned.pair0145_mem
#print axioms AspisRefine.Pinned.pair0145_mem
#check @AspisRefine.Pinned.pair0146_mem
#print axioms AspisRefine.Pinned.pair0146_mem
#check @AspisRefine.Pinned.pair0147_mem
#print axioms AspisRefine.Pinned.pair0147_mem
#check @AspisRefine.Pinned.pair0148_mem
#print axioms AspisRefine.Pinned.pair0148_mem
#check @AspisRefine.Pinned.pair0149_mem
#print axioms AspisRefine.Pinned.pair0149_mem
#check @AspisRefine.Pinned.pair0150_mem
#print axioms AspisRefine.Pinned.pair0150_mem
#check @AspisRefine.Pinned.pair0151_mem
#print axioms AspisRefine.Pinned.pair0151_mem
#check @AspisRefine.Pinned.pair0152_mem
#print axioms AspisRefine.Pinned.pair0152_mem
#check @AspisRefine.Pinned.pair0153_mem
#print axioms AspisRefine.Pinned.pair0153_mem
#check @AspisRefine.Pinned.pair0154_mem
#print axioms AspisRefine.Pinned.pair0154_mem
#check @AspisRefine.Pinned.pair0155_mem
#print axioms AspisRefine.Pinned.pair0155_mem
#check @AspisRefine.Pinned.pair0156_mem
#print axioms AspisRefine.Pinned.pair0156_mem
#check @AspisRefine.Pinned.pair0157_mem
#print axioms AspisRefine.Pinned.pair0157_mem
#check @AspisRefine.Pinned.pair0158_mem
#print axioms AspisRefine.Pinned.pair0158_mem
#check @AspisRefine.Pinned.pair0159_mem
#print axioms AspisRefine.Pinned.pair0159_mem
#check @AspisRefine.Pinned.pair0160_mem
#print axioms AspisRefine.Pinned.pair0160_mem
#check @AspisRefine.Pinned.pair0161_mem
#print axioms AspisRefine.Pinned.pair0161_mem
#check @AspisRefine.Pinned.pair0162_mem
#print axioms AspisRefine.Pinned.pair0162_mem
#check @AspisRefine.Pinned.pair0163_mem
#print axioms AspisRefine.Pinned.pair0163_mem
#check @AspisRefine.Pinned.pair0164_mem
#print axioms AspisRefine.Pinned.pair0164_mem
#check @AspisRefine.Pinned.pair0165_mem
#print axioms AspisRefine.Pinned.pair0165_mem
#check @AspisRefine.Pinned.pair0166_mem
#print axioms AspisRefine.Pinned.pair0166_mem
#check @AspisRefine.Pinned.pair0167_mem
#print axioms AspisRefine.Pinned.pair0167_mem
#check @AspisRefine.Pinned.pair0168_mem
#print axioms AspisRefine.Pinned.pair0168_mem
#check @AspisRefine.Pinned.pair0169_mem
#print axioms AspisRefine.Pinned.pair0169_mem
#check @AspisRefine.Pinned.pair0170_mem
#print axioms AspisRefine.Pinned.pair0170_mem
#check @AspisRefine.Pinned.pair0171_mem
#print axioms AspisRefine.Pinned.pair0171_mem
#check @AspisRefine.Pinned.pair0172_mem
#print axioms AspisRefine.Pinned.pair0172_mem
#check @AspisRefine.Pinned.pair0173_mem
#print axioms AspisRefine.Pinned.pair0173_mem
#check @AspisRefine.Pinned.pair0174_mem
#print axioms AspisRefine.Pinned.pair0174_mem
#check @AspisRefine.Pinned.pair0175_mem
#print axioms AspisRefine.Pinned.pair0175_mem
#check @AspisRefine.Pinned.pair0176_mem
#print axioms AspisRefine.Pinned.pair0176_mem
#check @AspisRefine.Pinned.pair0177_mem
#print axioms AspisRefine.Pinned.pair0177_mem
#check @AspisRefine.Pinned.pair0178_mem
#print axioms AspisRefine.Pinned.pair0178_mem
#check @AspisRefine.Pinned.pair0179_mem
#print axioms AspisRefine.Pinned.pair0179_mem
#check @AspisRefine.Pinned.pair0180_mem
#print axioms AspisRefine.Pinned.pair0180_mem
#check @AspisRefine.Pinned.pair0181_mem
#print axioms AspisRefine.Pinned.pair0181_mem
#check @AspisRefine.Pinned.pair0182_mem
#print axioms AspisRefine.Pinned.pair0182_mem
#check @AspisRefine.Pinned.pair0183_mem
#print axioms AspisRefine.Pinned.pair0183_mem
#check @AspisRefine.Pinned.pair0184_mem
#print axioms AspisRefine.Pinned.pair0184_mem
#check @AspisRefine.Pinned.pair0185_mem
#print axioms AspisRefine.Pinned.pair0185_mem
#check @AspisRefine.Pinned.pair0186_mem
#print axioms AspisRefine.Pinned.pair0186_mem
#check @AspisRefine.Pinned.pair0187_mem
#print axioms AspisRefine.Pinned.pair0187_mem
#check @AspisRefine.Pinned.pair0188_mem
#print axioms AspisRefine.Pinned.pair0188_mem
#check @AspisRefine.Pinned.pair0189_mem
#print axioms AspisRefine.Pinned.pair0189_mem
#check @AspisRefine.Pinned.pair0190_mem
#print axioms AspisRefine.Pinned.pair0190_mem
#check @AspisRefine.Pinned.pair0191_mem
#print axioms AspisRefine.Pinned.pair0191_mem
#check @AspisRefine.Pinned.pair0192_mem
#print axioms AspisRefine.Pinned.pair0192_mem
#check @AspisRefine.Pinned.pair0193_mem
#print axioms AspisRefine.Pinned.pair0193_mem
#check @AspisRefine.Pinned.pair0194_mem
#print axioms AspisRefine.Pinned.pair0194_mem
#check @AspisRefine.Pinned.pair0195_mem
#print axioms AspisRefine.Pinned.pair0195_mem
#check @AspisRefine.Pinned.pair0196_mem
#print axioms AspisRefine.Pinned.pair0196_mem
#check @AspisRefine.Pinned.pair0197_mem
#print axioms AspisRefine.Pinned.pair0197_mem
#check @AspisRefine.Pinned.pair0198_mem
#print axioms AspisRefine.Pinned.pair0198_mem
#check @AspisRefine.Pinned.pair0199_mem
#print axioms AspisRefine.Pinned.pair0199_mem
#check @AspisRefine.Pinned.pair0200_mem
#print axioms AspisRefine.Pinned.pair0200_mem
#check @AspisRefine.Pinned.pair0201_mem
#print axioms AspisRefine.Pinned.pair0201_mem
#check @AspisRefine.Pinned.pair0202_mem
#print axioms AspisRefine.Pinned.pair0202_mem
#check @AspisRefine.Pinned.pair0203_mem
#print axioms AspisRefine.Pinned.pair0203_mem
#check @AspisRefine.Pinned.pair0204_mem
#print axioms AspisRefine.Pinned.pair0204_mem
#check @AspisRefine.Pinned.pair0205_mem
#print axioms AspisRefine.Pinned.pair0205_mem
#check @AspisRefine.Pinned.pair0206_mem
#print axioms AspisRefine.Pinned.pair0206_mem
#check @AspisRefine.Pinned.pair0207_mem
#print axioms AspisRefine.Pinned.pair0207_mem
#check @AspisRefine.Pinned.pair0208_mem
#print axioms AspisRefine.Pinned.pair0208_mem
#check @AspisRefine.Pinned.pair0209_mem
#print axioms AspisRefine.Pinned.pair0209_mem
#check @AspisRefine.Pinned.pair0210_mem
#print axioms AspisRefine.Pinned.pair0210_mem
#check @AspisRefine.Pinned.pair0211_mem
#print axioms AspisRefine.Pinned.pair0211_mem
#check @AspisRefine.Pinned.pair0212_mem
#print axioms AspisRefine.Pinned.pair0212_mem
#check @AspisRefine.Pinned.pair0213_mem
#print axioms AspisRefine.Pinned.pair0213_mem
#check @AspisRefine.Pinned.pair0214_mem
#print axioms AspisRefine.Pinned.pair0214_mem
#check @AspisRefine.Pinned.pair0215_mem
#print axioms AspisRefine.Pinned.pair0215_mem
#check @AspisRefine.Pinned.pair0216_mem
#print axioms AspisRefine.Pinned.pair0216_mem
#check @AspisRefine.Pinned.pair0217_mem
#print axioms AspisRefine.Pinned.pair0217_mem
#check @AspisRefine.Pinned.pair0218_mem
#print axioms AspisRefine.Pinned.pair0218_mem
#check @AspisRefine.Pinned.pair0219_mem
#print axioms AspisRefine.Pinned.pair0219_mem
#check @AspisRefine.Pinned.pair0220_mem
#print axioms AspisRefine.Pinned.pair0220_mem
#check @AspisRefine.Pinned.pair0221_mem
#print axioms AspisRefine.Pinned.pair0221_mem
#check @AspisRefine.Pinned.pair0222_mem
#print axioms AspisRefine.Pinned.pair0222_mem
#check @AspisRefine.Pinned.pair0223_mem
#print axioms AspisRefine.Pinned.pair0223_mem
#check @AspisRefine.Pinned.pair0224_mem
#print axioms AspisRefine.Pinned.pair0224_mem
#check @AspisRefine.Pinned.pair0225_mem
#print axioms AspisRefine.Pinned.pair0225_mem
#check @AspisRefine.Pinned.pair0226_mem
#print axioms AspisRefine.Pinned.pair0226_mem
#check @AspisRefine.Pinned.pair0227_mem
#print axioms AspisRefine.Pinned.pair0227_mem
#check @AspisRefine.Pinned.pair0228_mem
#print axioms AspisRefine.Pinned.pair0228_mem
#check @AspisRefine.Pinned.pair0229_mem
#print axioms AspisRefine.Pinned.pair0229_mem
#check @AspisRefine.Pinned.pair0230_mem
#print axioms AspisRefine.Pinned.pair0230_mem
#check @AspisRefine.Pinned.pair0231_mem
#print axioms AspisRefine.Pinned.pair0231_mem
#check @AspisRefine.Pinned.pair0232_mem
#print axioms AspisRefine.Pinned.pair0232_mem
#check @AspisRefine.Pinned.pair0233_mem
#print axioms AspisRefine.Pinned.pair0233_mem
#check @AspisRefine.Pinned.pair0234_mem
#print axioms AspisRefine.Pinned.pair0234_mem
#check @AspisRefine.Pinned.pair0235_mem
#print axioms AspisRefine.Pinned.pair0235_mem
#check @AspisRefine.Pinned.pair0236_mem
#print axioms AspisRefine.Pinned.pair0236_mem
#check @AspisRefine.Pinned.pair0237_mem
#print axioms AspisRefine.Pinned.pair0237_mem
#check @AspisRefine.Pinned.pair0238_mem
#print axioms AspisRefine.Pinned.pair0238_mem
#check @AspisRefine.Pinned.pair0239_mem
#print axioms AspisRefine.Pinned.pair0239_mem
#check @AspisRefine.Pinned.pair0240_mem
#print axioms AspisRefine.Pinned.pair0240_mem
#check @AspisRefine.Pinned.pair0241_mem
#print axioms AspisRefine.Pinned.pair0241_mem
#check @AspisRefine.Pinned.pair0242_mem
#print axioms AspisRefine.Pinned.pair0242_mem
#check @AspisRefine.Pinned.pair0243_mem
#print axioms AspisRefine.Pinned.pair0243_mem
#check @AspisRefine.Pinned.pair0244_mem
#print axioms AspisRefine.Pinned.pair0244_mem
#check @AspisRefine.Pinned.pair0245_mem
#print axioms AspisRefine.Pinned.pair0245_mem
#check @AspisRefine.Pinned.pair0246_mem
#print axioms AspisRefine.Pinned.pair0246_mem
#check @AspisRefine.Pinned.pair0247_mem
#print axioms AspisRefine.Pinned.pair0247_mem
#check @AspisRefine.Pinned.pair0248_mem
#print axioms AspisRefine.Pinned.pair0248_mem
#check @AspisRefine.Pinned.pair0249_mem
#print axioms AspisRefine.Pinned.pair0249_mem
#check @AspisRefine.Pinned.pair0250_mem
#print axioms AspisRefine.Pinned.pair0250_mem
#check @AspisRefine.Pinned.pair0251_mem
#print axioms AspisRefine.Pinned.pair0251_mem
#check @AspisRefine.Pinned.pair0252_mem
#print axioms AspisRefine.Pinned.pair0252_mem
#check @AspisRefine.Pinned.pair0253_mem
#print axioms AspisRefine.Pinned.pair0253_mem
#check @AspisRefine.Pinned.pair0254_mem
#print axioms AspisRefine.Pinned.pair0254_mem
#check @AspisRefine.Pinned.pair0255_mem
#print axioms AspisRefine.Pinned.pair0255_mem
#check @AspisRefine.Pinned.pair0256_mem
#print axioms AspisRefine.Pinned.pair0256_mem
#check @AspisRefine.Pinned.pair0257_mem
#print axioms AspisRefine.Pinned.pair0257_mem
#check @AspisRefine.Pinned.pair0258_mem
#print axioms AspisRefine.Pinned.pair0258_mem
#check @AspisRefine.Pinned.pair0259_mem
#print axioms AspisRefine.Pinned.pair0259_mem
#check @AspisRefine.Pinned.pair0260_mem
#print axioms AspisRefine.Pinned.pair0260_mem
#check @AspisRefine.Pinned.pair0261_mem
#print axioms AspisRefine.Pinned.pair0261_mem
#check @AspisRefine.Pinned.pair0262_mem
#print axioms AspisRefine.Pinned.pair0262_mem
#check @AspisRefine.Pinned.pair0263_mem
#print axioms AspisRefine.Pinned.pair0263_mem
#check @AspisRefine.Pinned.pair0264_mem
#print axioms AspisRefine.Pinned.pair0264_mem
#check @AspisRefine.Pinned.pair0265_mem
#print axioms AspisRefine.Pinned.pair0265_mem
#check @AspisRefine.Pinned.pair0266_mem
#print axioms AspisRefine.Pinned.pair0266_mem
#check @AspisRefine.Pinned.pair0267_mem
#print axioms AspisRefine.Pinned.pair0267_mem
#check @AspisRefine.Pinned.pair0268_mem
#print axioms AspisRefine.Pinned.pair0268_mem
#check @AspisRefine.Pinned.pair0269_mem
#print axioms AspisRefine.Pinned.pair0269_mem
#check @AspisRefine.Pinned.pair0270_mem
#print axioms AspisRefine.Pinned.pair0270_mem
#check @AspisRefine.Pinned.pair0271_mem
#print axioms AspisRefine.Pinned.pair0271_mem
#check @AspisRefine.Pinned.pair0272_mem
#print axioms AspisRefine.Pinned.pair0272_mem
#check @AspisRefine.Pinned.pair0273_mem
#print axioms AspisRefine.Pinned.pair0273_mem
#check @AspisRefine.Pinned.pair0274_mem
#print axioms AspisRefine.Pinned.pair0274_mem
#check @AspisRefine.Pinned.pair0275_mem
#print axioms AspisRefine.Pinned.pair0275_mem
#check @AspisRefine.Pinned.pair0276_mem
#print axioms AspisRefine.Pinned.pair0276_mem
#check @AspisRefine.Pinned.pair0277_mem
#print axioms AspisRefine.Pinned.pair0277_mem
#check @AspisRefine.Pinned.pair0278_mem
#print axioms AspisRefine.Pinned.pair0278_mem
#check @AspisRefine.Pinned.pair0279_mem
#print axioms AspisRefine.Pinned.pair0279_mem
#check @AspisRefine.Pinned.pair0280_mem
#print axioms AspisRefine.Pinned.pair0280_mem
#check @AspisRefine.Pinned.pair0281_mem
#print axioms AspisRefine.Pinned.pair0281_mem
#check @AspisRefine.Pinned.pair0282_mem
#print axioms AspisRefine.Pinned.pair0282_mem
#check @AspisRefine.Pinned.pair0283_mem
#print axioms AspisRefine.Pinned.pair0283_mem
#check @AspisRefine.Pinned.pair0284_mem
#print axioms AspisRefine.Pinned.pair0284_mem
#check @AspisRefine.Pinned.pair0285_mem
#print axioms AspisRefine.Pinned.pair0285_mem
#check @AspisRefine.Pinned.pair0286_mem
#print axioms AspisRefine.Pinned.pair0286_mem
#check @AspisRefine.Pinned.pair0287_mem
#print axioms AspisRefine.Pinned.pair0287_mem
#check @AspisRefine.Pinned.pair0288_mem
#print axioms AspisRefine.Pinned.pair0288_mem
#check @AspisRefine.Pinned.pair0289_mem
#print axioms AspisRefine.Pinned.pair0289_mem
#check @AspisRefine.Pinned.pair0290_mem
#print axioms AspisRefine.Pinned.pair0290_mem
#check @AspisRefine.Pinned.pair0291_mem
#print axioms AspisRefine.Pinned.pair0291_mem
#check @AspisRefine.Pinned.pair0292_mem
#print axioms AspisRefine.Pinned.pair0292_mem
#check @AspisRefine.Pinned.pair0293_mem
#print axioms AspisRefine.Pinned.pair0293_mem
#check @AspisRefine.Pinned.pair0294_mem
#print axioms AspisRefine.Pinned.pair0294_mem
#check @AspisRefine.Pinned.pair0295_mem
#print axioms AspisRefine.Pinned.pair0295_mem
#check @AspisRefine.Pinned.pair0296_mem
#print axioms AspisRefine.Pinned.pair0296_mem
#check @AspisRefine.Pinned.pair0297_mem
#print axioms AspisRefine.Pinned.pair0297_mem
#check @AspisRefine.Pinned.pair0298_mem
#print axioms AspisRefine.Pinned.pair0298_mem
#check @AspisRefine.Pinned.pair0299_mem
#print axioms AspisRefine.Pinned.pair0299_mem
#check @AspisRefine.Pinned.pair0300_mem
#print axioms AspisRefine.Pinned.pair0300_mem
#check @AspisRefine.Pinned.pair0301_mem
#print axioms AspisRefine.Pinned.pair0301_mem
#check @AspisRefine.Pinned.pair0302_mem
#print axioms AspisRefine.Pinned.pair0302_mem
#check @AspisRefine.Pinned.pair0303_mem
#print axioms AspisRefine.Pinned.pair0303_mem
#check @AspisRefine.Pinned.pair0304_mem
#print axioms AspisRefine.Pinned.pair0304_mem
#check @AspisRefine.Pinned.pair0305_mem
#print axioms AspisRefine.Pinned.pair0305_mem
#check @AspisRefine.Pinned.pair0306_mem
#print axioms AspisRefine.Pinned.pair0306_mem
#check @AspisRefine.Pinned.pair0307_mem
#print axioms AspisRefine.Pinned.pair0307_mem
#check @AspisRefine.Pinned.pair0308_mem
#print axioms AspisRefine.Pinned.pair0308_mem
#check @AspisRefine.Pinned.pair0309_mem
#print axioms AspisRefine.Pinned.pair0309_mem
#check @AspisRefine.Pinned.pair0310_mem
#print axioms AspisRefine.Pinned.pair0310_mem
#check @AspisRefine.Pinned.pair0311_mem
#print axioms AspisRefine.Pinned.pair0311_mem
#check @AspisRefine.Pinned.pair0312_mem
#print axioms AspisRefine.Pinned.pair0312_mem
#check @AspisRefine.Pinned.pair0313_mem
#print axioms AspisRefine.Pinned.pair0313_mem
#check @AspisRefine.Pinned.pair0314_mem
#print axioms AspisRefine.Pinned.pair0314_mem
#check @AspisRefine.Pinned.pair0315_mem
#print axioms AspisRefine.Pinned.pair0315_mem
#check @AspisRefine.Pinned.pair0316_mem
#print axioms AspisRefine.Pinned.pair0316_mem
#check @AspisRefine.Pinned.pair0317_mem
#print axioms AspisRefine.Pinned.pair0317_mem
#check @AspisRefine.Pinned.pair0318_mem
#print axioms AspisRefine.Pinned.pair0318_mem
#check @AspisRefine.Pinned.pair0319_mem
#print axioms AspisRefine.Pinned.pair0319_mem
#check @AspisRefine.Pinned.pair0320_mem
#print axioms AspisRefine.Pinned.pair0320_mem
#check @AspisRefine.Pinned.pair0321_mem
#print axioms AspisRefine.Pinned.pair0321_mem
#check @AspisRefine.Pinned.pair0322_mem
#print axioms AspisRefine.Pinned.pair0322_mem
#check @AspisRefine.Pinned.pair0323_mem
#print axioms AspisRefine.Pinned.pair0323_mem
#check @AspisRefine.Pinned.pair0324_mem
#print axioms AspisRefine.Pinned.pair0324_mem
#check @AspisRefine.Pinned.pair0325_mem
#print axioms AspisRefine.Pinned.pair0325_mem
#check @AspisRefine.Pinned.pair0326_mem
#print axioms AspisRefine.Pinned.pair0326_mem
#check @AspisRefine.Pinned.pair0327_mem
#print axioms AspisRefine.Pinned.pair0327_mem
#check @AspisRefine.Pinned.pair0328_mem
#print axioms AspisRefine.Pinned.pair0328_mem
#check @AspisRefine.Pinned.pair0329_mem
#print axioms AspisRefine.Pinned.pair0329_mem
#check @AspisRefine.Pinned.pair0330_mem
#print axioms AspisRefine.Pinned.pair0330_mem
#check @AspisRefine.Pinned.pair0331_mem
#print axioms AspisRefine.Pinned.pair0331_mem
#check @AspisRefine.Pinned.pair0332_mem
#print axioms AspisRefine.Pinned.pair0332_mem
#check @AspisRefine.Pinned.pair0333_mem
#print axioms AspisRefine.Pinned.pair0333_mem
#check @AspisRefine.Pinned.pair0334_mem
#print axioms AspisRefine.Pinned.pair0334_mem
#check @AspisRefine.Pinned.pair0335_mem
#print axioms AspisRefine.Pinned.pair0335_mem
#check @AspisRefine.Pinned.pair0336_mem
#print axioms AspisRefine.Pinned.pair0336_mem
#check @AspisRefine.Pinned.pair0337_mem
#print axioms AspisRefine.Pinned.pair0337_mem
#check @AspisRefine.Pinned.pair0338_mem
#print axioms AspisRefine.Pinned.pair0338_mem
#check @AspisRefine.Pinned.pair0339_mem
#print axioms AspisRefine.Pinned.pair0339_mem
#check @AspisRefine.Pinned.pair0340_mem
#print axioms AspisRefine.Pinned.pair0340_mem
#check @AspisRefine.Pinned.pair0341_mem
#print axioms AspisRefine.Pinned.pair0341_mem
#check @AspisRefine.Pinned.pair0342_mem
#print axioms AspisRefine.Pinned.pair0342_mem
#check @AspisRefine.Pinned.pair0343_mem
#print axioms AspisRefine.Pinned.pair0343_mem
#check @AspisRefine.Pinned.pair0344_mem
#print axioms AspisRefine.Pinned.pair0344_mem
#check @AspisRefine.Pinned.pair0345_mem
#print axioms AspisRefine.Pinned.pair0345_mem
#check @AspisRefine.Pinned.pair0346_mem
#print axioms AspisRefine.Pinned.pair0346_mem
#check @AspisRefine.Pinned.pair0347_mem
#print axioms AspisRefine.Pinned.pair0347_mem
#check @AspisRefine.Pinned.pair0348_mem
#print axioms AspisRefine.Pinned.pair0348_mem
#check @AspisRefine.Pinned.pair0349_mem
#print axioms AspisRefine.Pinned.pair0349_mem
#check @AspisRefine.Pinned.pair0350_mem
#print axioms AspisRefine.Pinned.pair0350_mem
#check @AspisRefine.Pinned.pair0351_mem
#print axioms AspisRefine.Pinned.pair0351_mem
#check @AspisRefine.Pinned.pair0352_mem
#print axioms AspisRefine.Pinned.pair0352_mem
#check @AspisRefine.Pinned.pair0353_mem
#print axioms AspisRefine.Pinned.pair0353_mem
#check @AspisRefine.Pinned.pair0354_mem
#print axioms AspisRefine.Pinned.pair0354_mem
#check @AspisRefine.Pinned.pair0355_mem
#print axioms AspisRefine.Pinned.pair0355_mem
#check @AspisRefine.Pinned.pair0356_mem
#print axioms AspisRefine.Pinned.pair0356_mem
#check @AspisRefine.Pinned.pair0357_mem
#print axioms AspisRefine.Pinned.pair0357_mem
#check @AspisRefine.Pinned.pair0358_mem
#print axioms AspisRefine.Pinned.pair0358_mem
#check @AspisRefine.Pinned.pair0359_mem
#print axioms AspisRefine.Pinned.pair0359_mem
#check @AspisRefine.Pinned.pair0360_mem
#print axioms AspisRefine.Pinned.pair0360_mem
#check @AspisRefine.Pinned.pair0361_mem
#print axioms AspisRefine.Pinned.pair0361_mem
#check @AspisRefine.Pinned.pair0362_mem
#print axioms AspisRefine.Pinned.pair0362_mem
#check @AspisRefine.Pinned.pair0363_mem
#print axioms AspisRefine.Pinned.pair0363_mem
#check @AspisRefine.Pinned.pair0364_mem
#print axioms AspisRefine.Pinned.pair0364_mem
#check @AspisRefine.Pinned.pair0365_mem
#print axioms AspisRefine.Pinned.pair0365_mem
#check @AspisRefine.Pinned.pair0366_mem
#print axioms AspisRefine.Pinned.pair0366_mem
#check @AspisRefine.Pinned.pair0367_mem
#print axioms AspisRefine.Pinned.pair0367_mem
#check @AspisRefine.Pinned.pair0368_mem
#print axioms AspisRefine.Pinned.pair0368_mem
#check @AspisRefine.Pinned.pair0369_mem
#print axioms AspisRefine.Pinned.pair0369_mem
#check @AspisRefine.Pinned.pair0370_mem
#print axioms AspisRefine.Pinned.pair0370_mem
#check @AspisRefine.Pinned.pair0371_mem
#print axioms AspisRefine.Pinned.pair0371_mem
#check @AspisRefine.Pinned.pair0372_mem
#print axioms AspisRefine.Pinned.pair0372_mem
#check @AspisRefine.Pinned.pair0373_mem
#print axioms AspisRefine.Pinned.pair0373_mem
#check @AspisRefine.Pinned.pair0374_mem
#print axioms AspisRefine.Pinned.pair0374_mem
#check @AspisRefine.Pinned.pair0375_mem
#print axioms AspisRefine.Pinned.pair0375_mem
#check @AspisRefine.Pinned.pair0376_mem
#print axioms AspisRefine.Pinned.pair0376_mem
#check @AspisRefine.Pinned.pair0377_mem
#print axioms AspisRefine.Pinned.pair0377_mem
#check @AspisRefine.Pinned.pair0378_mem
#print axioms AspisRefine.Pinned.pair0378_mem
#check @AspisRefine.Pinned.pair0379_mem
#print axioms AspisRefine.Pinned.pair0379_mem
#check @AspisRefine.Pinned.pair0380_mem
#print axioms AspisRefine.Pinned.pair0380_mem
#check @AspisRefine.Pinned.pair0381_mem
#print axioms AspisRefine.Pinned.pair0381_mem
#check @AspisRefine.Pinned.pair0382_mem
#print axioms AspisRefine.Pinned.pair0382_mem
#check @AspisRefine.Pinned.pair0383_mem
#print axioms AspisRefine.Pinned.pair0383_mem
#check @AspisRefine.Pinned.pair0384_mem
#print axioms AspisRefine.Pinned.pair0384_mem
#check @AspisRefine.Pinned.pair0385_mem
#print axioms AspisRefine.Pinned.pair0385_mem
#check @AspisRefine.Pinned.pair0386_mem
#print axioms AspisRefine.Pinned.pair0386_mem
#check @AspisRefine.Pinned.pair0387_mem
#print axioms AspisRefine.Pinned.pair0387_mem
#check @AspisRefine.Pinned.pair0388_mem
#print axioms AspisRefine.Pinned.pair0388_mem
#check @AspisRefine.Pinned.pair0389_mem
#print axioms AspisRefine.Pinned.pair0389_mem
#check @AspisRefine.Pinned.pair0390_mem
#print axioms AspisRefine.Pinned.pair0390_mem
#check @AspisRefine.Pinned.pair0391_mem
#print axioms AspisRefine.Pinned.pair0391_mem
#check @AspisRefine.Pinned.pair0392_mem
#print axioms AspisRefine.Pinned.pair0392_mem
#check @AspisRefine.Pinned.pair0393_mem
#print axioms AspisRefine.Pinned.pair0393_mem
#check @AspisRefine.Pinned.pair0394_mem
#print axioms AspisRefine.Pinned.pair0394_mem
#check @AspisRefine.Pinned.pair0395_mem
#print axioms AspisRefine.Pinned.pair0395_mem
#check @AspisRefine.Pinned.pair0396_mem
#print axioms AspisRefine.Pinned.pair0396_mem
#check @AspisRefine.Pinned.pair0397_mem
#print axioms AspisRefine.Pinned.pair0397_mem
#check @AspisRefine.Pinned.pair0398_mem
#print axioms AspisRefine.Pinned.pair0398_mem
#check @AspisRefine.Pinned.pair0399_mem
#print axioms AspisRefine.Pinned.pair0399_mem
#check @AspisRefine.Pinned.pair0400_mem
#print axioms AspisRefine.Pinned.pair0400_mem
#check @AspisRefine.Pinned.pair0401_mem
#print axioms AspisRefine.Pinned.pair0401_mem
#check @AspisRefine.Pinned.pair0402_mem
#print axioms AspisRefine.Pinned.pair0402_mem
#check @AspisRefine.Pinned.pair0403_mem
#print axioms AspisRefine.Pinned.pair0403_mem
#check @AspisRefine.Pinned.pair0404_mem
#print axioms AspisRefine.Pinned.pair0404_mem
#check @AspisRefine.Pinned.pair0405_mem
#print axioms AspisRefine.Pinned.pair0405_mem
#check @AspisRefine.Pinned.pair0406_mem
#print axioms AspisRefine.Pinned.pair0406_mem
#check @AspisRefine.Pinned.pair0407_mem
#print axioms AspisRefine.Pinned.pair0407_mem
#check @AspisRefine.Pinned.pair0408_mem
#print axioms AspisRefine.Pinned.pair0408_mem
#check @AspisRefine.Pinned.pair0409_mem
#print axioms AspisRefine.Pinned.pair0409_mem
#check @AspisRefine.Pinned.pair0410_mem
#print axioms AspisRefine.Pinned.pair0410_mem
#check @AspisRefine.Pinned.pair0411_mem
#print axioms AspisRefine.Pinned.pair0411_mem
#check @AspisRefine.Pinned.pair0412_mem
#print axioms AspisRefine.Pinned.pair0412_mem
#check @AspisRefine.Pinned.pair0413_mem
#print axioms AspisRefine.Pinned.pair0413_mem
#check @AspisRefine.Pinned.pair0414_mem
#print axioms AspisRefine.Pinned.pair0414_mem
#check @AspisRefine.Pinned.pair0415_mem
#print axioms AspisRefine.Pinned.pair0415_mem
#check @AspisRefine.Pinned.pair0416_mem
#print axioms AspisRefine.Pinned.pair0416_mem
#check @AspisRefine.Pinned.pair0417_mem
#print axioms AspisRefine.Pinned.pair0417_mem
#check @AspisRefine.Pinned.pair0418_mem
#print axioms AspisRefine.Pinned.pair0418_mem
#check @AspisRefine.Pinned.pair0419_mem
#print axioms AspisRefine.Pinned.pair0419_mem
#check @AspisRefine.Pinned.pair0420_mem
#print axioms AspisRefine.Pinned.pair0420_mem
#check @AspisRefine.Pinned.pair0421_mem
#print axioms AspisRefine.Pinned.pair0421_mem
#check @AspisRefine.Pinned.pair0422_mem
#print axioms AspisRefine.Pinned.pair0422_mem
#check @AspisRefine.Pinned.pair0423_mem
#print axioms AspisRefine.Pinned.pair0423_mem
#check @AspisRefine.Pinned.pair0424_mem
#print axioms AspisRefine.Pinned.pair0424_mem
#check @AspisRefine.Pinned.pair0425_mem
#print axioms AspisRefine.Pinned.pair0425_mem
#check @AspisRefine.Pinned.pair0426_mem
#print axioms AspisRefine.Pinned.pair0426_mem
#check @AspisRefine.Pinned.pair0427_mem
#print axioms AspisRefine.Pinned.pair0427_mem
#check @AspisRefine.Pinned.pair0428_mem
#print axioms AspisRefine.Pinned.pair0428_mem
#check @AspisRefine.Pinned.pair0429_mem
#print axioms AspisRefine.Pinned.pair0429_mem
#check @AspisRefine.Pinned.pair0430_mem
#print axioms AspisRefine.Pinned.pair0430_mem
#check @AspisRefine.Pinned.pair0431_mem
#print axioms AspisRefine.Pinned.pair0431_mem
#check @AspisRefine.Pinned.pair0432_mem
#print axioms AspisRefine.Pinned.pair0432_mem
#check @AspisRefine.Pinned.pair0433_mem
#print axioms AspisRefine.Pinned.pair0433_mem
#check @AspisRefine.Pinned.pair0434_mem
#print axioms AspisRefine.Pinned.pair0434_mem
#check @AspisRefine.Pinned.pair0435_mem
#print axioms AspisRefine.Pinned.pair0435_mem
#check @AspisRefine.Pinned.pair0436_mem
#print axioms AspisRefine.Pinned.pair0436_mem
#check @AspisRefine.Pinned.pair0437_mem
#print axioms AspisRefine.Pinned.pair0437_mem
#check @AspisRefine.Pinned.pair0438_mem
#print axioms AspisRefine.Pinned.pair0438_mem
#check @AspisRefine.Pinned.pair0439_mem
#print axioms AspisRefine.Pinned.pair0439_mem
#check @AspisRefine.Pinned.pair0440_mem
#print axioms AspisRefine.Pinned.pair0440_mem
#check @AspisRefine.Pinned.pair0441_mem
#print axioms AspisRefine.Pinned.pair0441_mem
#check @AspisRefine.Pinned.pair0442_mem
#print axioms AspisRefine.Pinned.pair0442_mem
#check @AspisRefine.Pinned.pair0443_mem
#print axioms AspisRefine.Pinned.pair0443_mem
#check @AspisRefine.Pinned.pair0444_mem
#print axioms AspisRefine.Pinned.pair0444_mem
#check @AspisRefine.Pinned.pair0445_mem
#print axioms AspisRefine.Pinned.pair0445_mem
#check @AspisRefine.Pinned.pair0446_mem
#print axioms AspisRefine.Pinned.pair0446_mem
#check @AspisRefine.Pinned.pair0447_mem
#print axioms AspisRefine.Pinned.pair0447_mem
#check @AspisRefine.Pinned.pair0448_mem
#print axioms AspisRefine.Pinned.pair0448_mem
#check @AspisRefine.Pinned.pair0449_mem
#print axioms AspisRefine.Pinned.pair0449_mem
#check @AspisRefine.Pinned.pair0450_mem
#print axioms AspisRefine.Pinned.pair0450_mem
#check @AspisRefine.Pinned.pair0451_mem
#print axioms AspisRefine.Pinned.pair0451_mem
#check @AspisRefine.Pinned.pair0452_mem
#print axioms AspisRefine.Pinned.pair0452_mem
#check @AspisRefine.Pinned.pair0453_mem
#print axioms AspisRefine.Pinned.pair0453_mem
#check @AspisRefine.Pinned.pair0454_mem
#print axioms AspisRefine.Pinned.pair0454_mem
#check @AspisRefine.Pinned.pair0455_mem
#print axioms AspisRefine.Pinned.pair0455_mem
#check @AspisRefine.Pinned.pair0456_mem
#print axioms AspisRefine.Pinned.pair0456_mem
#check @AspisRefine.Pinned.pair0457_mem
#print axioms AspisRefine.Pinned.pair0457_mem
#check @AspisRefine.Pinned.pair0458_mem
#print axioms AspisRefine.Pinned.pair0458_mem
#check @AspisRefine.Pinned.pair0459_mem
#print axioms AspisRefine.Pinned.pair0459_mem
#check @AspisRefine.Pinned.pair0460_mem
#print axioms AspisRefine.Pinned.pair0460_mem
#check @AspisRefine.Pinned.pair0461_mem
#print axioms AspisRefine.Pinned.pair0461_mem
#check @AspisRefine.Pinned.pair0462_mem
#print axioms AspisRefine.Pinned.pair0462_mem
#check @AspisRefine.Pinned.pair0463_mem
#print axioms AspisRefine.Pinned.pair0463_mem
#check @AspisRefine.Pinned.pair0464_mem
#print axioms AspisRefine.Pinned.pair0464_mem
#check @AspisRefine.Pinned.pair0465_mem
#print axioms AspisRefine.Pinned.pair0465_mem
#check @AspisRefine.Pinned.pair0466_mem
#print axioms AspisRefine.Pinned.pair0466_mem
#check @AspisRefine.Pinned.pair0467_mem
#print axioms AspisRefine.Pinned.pair0467_mem
#check @AspisRefine.Pinned.pair0468_mem
#print axioms AspisRefine.Pinned.pair0468_mem
#check @AspisRefine.Pinned.pair0469_mem
#print axioms AspisRefine.Pinned.pair0469_mem
#check @AspisRefine.Pinned.pair0470_mem
#print axioms AspisRefine.Pinned.pair0470_mem
#check @AspisRefine.Pinned.pair0471_mem
#print axioms AspisRefine.Pinned.pair0471_mem
#check @AspisRefine.Pinned.pair0472_mem
#print axioms AspisRefine.Pinned.pair0472_mem
#check @AspisRefine.Pinned.pair0473_mem
#print axioms AspisRefine.Pinned.pair0473_mem
#check @AspisRefine.Pinned.pair0474_mem
#print axioms AspisRefine.Pinned.pair0474_mem
#check @AspisRefine.Pinned.pair0475_mem
#print axioms AspisRefine.Pinned.pair0475_mem
#check @AspisRefine.Pinned.pair0476_mem
#print axioms AspisRefine.Pinned.pair0476_mem
#check @AspisRefine.Pinned.pair0477_mem
#print axioms AspisRefine.Pinned.pair0477_mem
#check @AspisRefine.Pinned.pair0478_mem
#print axioms AspisRefine.Pinned.pair0478_mem
#check @AspisRefine.Pinned.pair0479_mem
#print axioms AspisRefine.Pinned.pair0479_mem
#check @AspisRefine.Pinned.pair0480_mem
#print axioms AspisRefine.Pinned.pair0480_mem
#check @AspisRefine.Pinned.pair0481_mem
#print axioms AspisRefine.Pinned.pair0481_mem
#check @AspisRefine.Pinned.pair0482_mem
#print axioms AspisRefine.Pinned.pair0482_mem
#check @AspisRefine.Pinned.pair0483_mem
#print axioms AspisRefine.Pinned.pair0483_mem
#check @AspisRefine.Pinned.pair0484_mem
#print axioms AspisRefine.Pinned.pair0484_mem
#check @AspisRefine.Pinned.pair0485_mem
#print axioms AspisRefine.Pinned.pair0485_mem
#check @AspisRefine.Pinned.pair0486_mem
#print axioms AspisRefine.Pinned.pair0486_mem
#check @AspisRefine.Pinned.pair0487_mem
#print axioms AspisRefine.Pinned.pair0487_mem
#check @AspisRefine.Pinned.pair0488_mem
#print axioms AspisRefine.Pinned.pair0488_mem
#check @AspisRefine.Pinned.pair0489_mem
#print axioms AspisRefine.Pinned.pair0489_mem
#check @AspisRefine.Pinned.pair0490_mem
#print axioms AspisRefine.Pinned.pair0490_mem
#check @AspisRefine.Pinned.pair0491_mem
#print axioms AspisRefine.Pinned.pair0491_mem
#check @AspisRefine.Pinned.pair0492_mem
#print axioms AspisRefine.Pinned.pair0492_mem
#check @AspisRefine.Pinned.pair0493_mem
#print axioms AspisRefine.Pinned.pair0493_mem
#check @AspisRefine.Pinned.pair0494_mem
#print axioms AspisRefine.Pinned.pair0494_mem
#check @AspisRefine.Pinned.pair0495_mem
#print axioms AspisRefine.Pinned.pair0495_mem
#check @AspisRefine.Pinned.pair0496_mem
#print axioms AspisRefine.Pinned.pair0496_mem
#check @AspisRefine.Pinned.pair0497_mem
#print axioms AspisRefine.Pinned.pair0497_mem
#check @AspisRefine.Pinned.pair0498_mem
#print axioms AspisRefine.Pinned.pair0498_mem
#check @AspisRefine.Pinned.pair0499_mem
#print axioms AspisRefine.Pinned.pair0499_mem
#check @AspisRefine.Pinned.pair0500_mem
#print axioms AspisRefine.Pinned.pair0500_mem
#check @AspisRefine.Pinned.pair0501_mem
#print axioms AspisRefine.Pinned.pair0501_mem
#check @AspisRefine.Pinned.pair0502_mem
#print axioms AspisRefine.Pinned.pair0502_mem
#check @AspisRefine.Pinned.pair0503_mem
#print axioms AspisRefine.Pinned.pair0503_mem
#check @AspisRefine.Pinned.pair0504_mem
#print axioms AspisRefine.Pinned.pair0504_mem
#check @AspisRefine.Pinned.pair0505_mem
#print axioms AspisRefine.Pinned.pair0505_mem
#check @AspisRefine.Pinned.pair0506_mem
#print axioms AspisRefine.Pinned.pair0506_mem
#check @AspisRefine.Pinned.pair0507_mem
#print axioms AspisRefine.Pinned.pair0507_mem
#check @AspisRefine.Pinned.pair0508_mem
#print axioms AspisRefine.Pinned.pair0508_mem
#check @AspisRefine.Pinned.pair0509_mem
#print axioms AspisRefine.Pinned.pair0509_mem
#check @AspisRefine.Pinned.pair0510_mem
#print axioms AspisRefine.Pinned.pair0510_mem
#check @AspisRefine.Pinned.pair0511_mem
#print axioms AspisRefine.Pinned.pair0511_mem
#check @AspisRefine.Pinned.pair0512_mem
#print axioms AspisRefine.Pinned.pair0512_mem
#check @AspisRefine.Pinned.pair0513_mem
#print axioms AspisRefine.Pinned.pair0513_mem
#check @AspisRefine.Pinned.pair0514_mem
#print axioms AspisRefine.Pinned.pair0514_mem
#check @AspisRefine.Pinned.pair0515_mem
#print axioms AspisRefine.Pinned.pair0515_mem
#check @AspisRefine.Pinned.pair0516_mem
#print axioms AspisRefine.Pinned.pair0516_mem
#check @AspisRefine.Pinned.pair0517_mem
#print axioms AspisRefine.Pinned.pair0517_mem
#check @AspisRefine.Pinned.pair0518_mem
#print axioms AspisRefine.Pinned.pair0518_mem
#check @AspisRefine.Pinned.pair0519_mem
#print axioms AspisRefine.Pinned.pair0519_mem
#check @AspisRefine.Pinned.pair0520_mem
#print axioms AspisRefine.Pinned.pair0520_mem
#check @AspisRefine.Pinned.pair0521_mem
#print axioms AspisRefine.Pinned.pair0521_mem
#check @AspisRefine.Pinned.pair0522_mem
#print axioms AspisRefine.Pinned.pair0522_mem
#check @AspisRefine.Pinned.pair0523_mem
#print axioms AspisRefine.Pinned.pair0523_mem
#check @AspisRefine.Pinned.pair0524_mem
#print axioms AspisRefine.Pinned.pair0524_mem
#check @AspisRefine.Pinned.pair0525_mem
#print axioms AspisRefine.Pinned.pair0525_mem
#check @AspisRefine.Pinned.pair0526_mem
#print axioms AspisRefine.Pinned.pair0526_mem
#check @AspisRefine.Pinned.pair0527_mem
#print axioms AspisRefine.Pinned.pair0527_mem
#check @AspisRefine.Pinned.pair0528_mem
#print axioms AspisRefine.Pinned.pair0528_mem
#check @AspisRefine.Pinned.pair0529_mem
#print axioms AspisRefine.Pinned.pair0529_mem
#check @AspisRefine.Pinned.pair0530_mem
#print axioms AspisRefine.Pinned.pair0530_mem
#check @AspisRefine.Pinned.pair0531_mem
#print axioms AspisRefine.Pinned.pair0531_mem
#check @AspisRefine.Pinned.pair0532_mem
#print axioms AspisRefine.Pinned.pair0532_mem
#check @AspisRefine.Pinned.pair0533_mem
#print axioms AspisRefine.Pinned.pair0533_mem
#check @AspisRefine.Pinned.pair0534_mem
#print axioms AspisRefine.Pinned.pair0534_mem
#check @AspisRefine.Pinned.pair0535_mem
#print axioms AspisRefine.Pinned.pair0535_mem
#check @AspisRefine.Pinned.pair0536_mem
#print axioms AspisRefine.Pinned.pair0536_mem
#check @AspisRefine.Pinned.pair0537_mem
#print axioms AspisRefine.Pinned.pair0537_mem
#check @AspisRefine.Pinned.pair0538_mem
#print axioms AspisRefine.Pinned.pair0538_mem
#check @AspisRefine.Pinned.pair0539_mem
#print axioms AspisRefine.Pinned.pair0539_mem
#check @AspisRefine.Pinned.pair0540_mem
#print axioms AspisRefine.Pinned.pair0540_mem
#check @AspisRefine.Pinned.pair0541_mem
#print axioms AspisRefine.Pinned.pair0541_mem
#check @AspisRefine.Pinned.pair0542_mem
#print axioms AspisRefine.Pinned.pair0542_mem
#check @AspisRefine.Pinned.pair0543_mem
#print axioms AspisRefine.Pinned.pair0543_mem
#check @AspisRefine.Pinned.pair0544_mem
#print axioms AspisRefine.Pinned.pair0544_mem
#check @AspisRefine.Pinned.pair0545_mem
#print axioms AspisRefine.Pinned.pair0545_mem
#check @AspisRefine.Pinned.pair0546_mem
#print axioms AspisRefine.Pinned.pair0546_mem
#check @AspisRefine.Pinned.pair0547_mem
#print axioms AspisRefine.Pinned.pair0547_mem
#check @AspisRefine.Pinned.pair0548_mem
#print axioms AspisRefine.Pinned.pair0548_mem
#check @AspisRefine.Pinned.pair0549_mem
#print axioms AspisRefine.Pinned.pair0549_mem
#check @AspisRefine.Pinned.pair0550_mem
#print axioms AspisRefine.Pinned.pair0550_mem
#check @AspisRefine.Pinned.pair0551_mem
#print axioms AspisRefine.Pinned.pair0551_mem
#check @AspisRefine.Pinned.pair0552_mem
#print axioms AspisRefine.Pinned.pair0552_mem
#check @AspisRefine.Pinned.pair0553_mem
#print axioms AspisRefine.Pinned.pair0553_mem
#check @AspisRefine.Pinned.pair0554_mem
#print axioms AspisRefine.Pinned.pair0554_mem
#check @AspisRefine.Pinned.pair0555_mem
#print axioms AspisRefine.Pinned.pair0555_mem
#check @AspisRefine.Pinned.pair0556_mem
#print axioms AspisRefine.Pinned.pair0556_mem
#check @AspisRefine.Pinned.pair0557_mem
#print axioms AspisRefine.Pinned.pair0557_mem
#check @AspisRefine.Pinned.pair0558_mem
#print axioms AspisRefine.Pinned.pair0558_mem
#check @AspisRefine.Pinned.pair0559_mem
#print axioms AspisRefine.Pinned.pair0559_mem
#check @AspisRefine.Pinned.pair0560_mem
#print axioms AspisRefine.Pinned.pair0560_mem
#check @AspisRefine.Pinned.pair0561_mem
#print axioms AspisRefine.Pinned.pair0561_mem
#check @AspisRefine.Pinned.pair0562_mem
#print axioms AspisRefine.Pinned.pair0562_mem
#check @AspisRefine.Pinned.pair0563_mem
#print axioms AspisRefine.Pinned.pair0563_mem
#check @AspisRefine.Pinned.pair0564_mem
#print axioms AspisRefine.Pinned.pair0564_mem
#check @AspisRefine.Pinned.pair0565_mem
#print axioms AspisRefine.Pinned.pair0565_mem
#check @AspisRefine.Pinned.pair0566_mem
#print axioms AspisRefine.Pinned.pair0566_mem
#check @AspisRefine.Pinned.pair0567_mem
#print axioms AspisRefine.Pinned.pair0567_mem
#check @AspisRefine.Pinned.pair0568_mem
#print axioms AspisRefine.Pinned.pair0568_mem
#check @AspisRefine.Pinned.pair0569_mem
#print axioms AspisRefine.Pinned.pair0569_mem
#check @AspisRefine.Pinned.pair0570_mem
#print axioms AspisRefine.Pinned.pair0570_mem
#check @AspisRefine.Pinned.pair0571_mem
#print axioms AspisRefine.Pinned.pair0571_mem
#check @AspisRefine.Pinned.pair0572_mem
#print axioms AspisRefine.Pinned.pair0572_mem
#check @AspisRefine.Pinned.pair0573_mem
#print axioms AspisRefine.Pinned.pair0573_mem
#check @AspisRefine.Pinned.pair0574_mem
#print axioms AspisRefine.Pinned.pair0574_mem
#check @AspisRefine.Pinned.pair0575_mem
#print axioms AspisRefine.Pinned.pair0575_mem
#check @AspisRefine.Pinned.pair0576_mem
#print axioms AspisRefine.Pinned.pair0576_mem
#check @AspisRefine.Pinned.pair0577_mem
#print axioms AspisRefine.Pinned.pair0577_mem
#check @AspisRefine.Pinned.pair0578_mem
#print axioms AspisRefine.Pinned.pair0578_mem
#check @AspisRefine.Pinned.pair0579_mem
#print axioms AspisRefine.Pinned.pair0579_mem
#check @AspisRefine.Pinned.pair0580_mem
#print axioms AspisRefine.Pinned.pair0580_mem
#check @AspisRefine.Pinned.pair0581_mem
#print axioms AspisRefine.Pinned.pair0581_mem
#check @AspisRefine.Pinned.pair0582_mem
#print axioms AspisRefine.Pinned.pair0582_mem
#check @AspisRefine.Pinned.pair0583_mem
#print axioms AspisRefine.Pinned.pair0583_mem
#check @AspisRefine.Pinned.pair0584_mem
#print axioms AspisRefine.Pinned.pair0584_mem
#check @AspisRefine.Pinned.pair0585_mem
#print axioms AspisRefine.Pinned.pair0585_mem
#check @AspisRefine.Pinned.pair0586_mem
#print axioms AspisRefine.Pinned.pair0586_mem
#check @AspisRefine.Pinned.pair0587_mem
#print axioms AspisRefine.Pinned.pair0587_mem
#check @AspisRefine.Pinned.pair0588_mem
#print axioms AspisRefine.Pinned.pair0588_mem
#check @AspisRefine.Pinned.pair0589_mem
#print axioms AspisRefine.Pinned.pair0589_mem
#check @AspisRefine.Pinned.pair0590_mem
#print axioms AspisRefine.Pinned.pair0590_mem
#check @AspisRefine.Pinned.pair0591_mem
#print axioms AspisRefine.Pinned.pair0591_mem
#check @AspisRefine.Pinned.pair0592_mem
#print axioms AspisRefine.Pinned.pair0592_mem
#check @AspisRefine.Pinned.pair0593_mem
#print axioms AspisRefine.Pinned.pair0593_mem
#check @AspisRefine.Pinned.pair0594_mem
#print axioms AspisRefine.Pinned.pair0594_mem
#check @AspisRefine.Pinned.pair0595_mem
#print axioms AspisRefine.Pinned.pair0595_mem
#check @AspisRefine.Pinned.pair0596_mem
#print axioms AspisRefine.Pinned.pair0596_mem
#check @AspisRefine.Pinned.pair0597_mem
#print axioms AspisRefine.Pinned.pair0597_mem
#check @AspisRefine.Pinned.pair0598_mem
#print axioms AspisRefine.Pinned.pair0598_mem
#check @AspisRefine.Pinned.pair0599_mem
#print axioms AspisRefine.Pinned.pair0599_mem
#check @AspisRefine.Pinned.pair0600_mem
#print axioms AspisRefine.Pinned.pair0600_mem
#check @AspisRefine.Pinned.pair0601_mem
#print axioms AspisRefine.Pinned.pair0601_mem
#check @AspisRefine.Pinned.pair0602_mem
#print axioms AspisRefine.Pinned.pair0602_mem
#check @AspisRefine.Pinned.pair0603_mem
#print axioms AspisRefine.Pinned.pair0603_mem
#check @AspisRefine.Pinned.pair0604_mem
#print axioms AspisRefine.Pinned.pair0604_mem
#check @AspisRefine.Pinned.pair0605_mem
#print axioms AspisRefine.Pinned.pair0605_mem
#check @AspisRefine.Pinned.pair0606_mem
#print axioms AspisRefine.Pinned.pair0606_mem
#check @AspisRefine.Pinned.pair0607_mem
#print axioms AspisRefine.Pinned.pair0607_mem
#check @AspisRefine.Pinned.pair0608_mem
#print axioms AspisRefine.Pinned.pair0608_mem
#check @AspisRefine.Pinned.pair0609_mem
#print axioms AspisRefine.Pinned.pair0609_mem
#check @AspisRefine.Pinned.pair0610_mem
#print axioms AspisRefine.Pinned.pair0610_mem
#check @AspisRefine.Pinned.pair0611_mem
#print axioms AspisRefine.Pinned.pair0611_mem
#check @AspisRefine.Pinned.pair0612_mem
#print axioms AspisRefine.Pinned.pair0612_mem
#check @AspisRefine.Pinned.pair0613_mem
#print axioms AspisRefine.Pinned.pair0613_mem
#check @AspisRefine.Pinned.pair0614_mem
#print axioms AspisRefine.Pinned.pair0614_mem
#check @AspisRefine.Pinned.pair0615_mem
#print axioms AspisRefine.Pinned.pair0615_mem
#check @AspisRefine.Pinned.pair0616_mem
#print axioms AspisRefine.Pinned.pair0616_mem
#check @AspisRefine.Pinned.pair0617_mem
#print axioms AspisRefine.Pinned.pair0617_mem
#check @AspisRefine.Pinned.pair0618_mem
#print axioms AspisRefine.Pinned.pair0618_mem
#check @AspisRefine.Pinned.pair0619_mem
#print axioms AspisRefine.Pinned.pair0619_mem
#check @AspisRefine.Pinned.pair0620_mem
#print axioms AspisRefine.Pinned.pair0620_mem
#check @AspisRefine.Pinned.pair0621_mem
#print axioms AspisRefine.Pinned.pair0621_mem
#check @AspisRefine.Pinned.pair0622_mem
#print axioms AspisRefine.Pinned.pair0622_mem
#check @AspisRefine.Pinned.pair0623_mem
#print axioms AspisRefine.Pinned.pair0623_mem
#check @AspisRefine.Pinned.pair0624_mem
#print axioms AspisRefine.Pinned.pair0624_mem
#check @AspisRefine.Pinned.pair0625_mem
#print axioms AspisRefine.Pinned.pair0625_mem
#check @AspisRefine.Pinned.pair0626_mem
#print axioms AspisRefine.Pinned.pair0626_mem
#check @AspisRefine.Pinned.pair0627_mem
#print axioms AspisRefine.Pinned.pair0627_mem
#check @AspisRefine.Pinned.pair0628_mem
#print axioms AspisRefine.Pinned.pair0628_mem
#check @AspisRefine.Pinned.pair0629_mem
#print axioms AspisRefine.Pinned.pair0629_mem
#check @AspisRefine.Pinned.pair0630_mem
#print axioms AspisRefine.Pinned.pair0630_mem
#check @AspisRefine.Pinned.pair0631_mem
#print axioms AspisRefine.Pinned.pair0631_mem
#check @AspisRefine.Pinned.pair0632_mem
#print axioms AspisRefine.Pinned.pair0632_mem
#check @AspisRefine.Pinned.pair0633_mem
#print axioms AspisRefine.Pinned.pair0633_mem
#check @AspisRefine.Pinned.pair0634_mem
#print axioms AspisRefine.Pinned.pair0634_mem
#check @AspisRefine.Pinned.pair0635_mem
#print axioms AspisRefine.Pinned.pair0635_mem
#check @AspisRefine.Pinned.pair0636_mem
#print axioms AspisRefine.Pinned.pair0636_mem
#check @AspisRefine.Pinned.pair0637_mem
#print axioms AspisRefine.Pinned.pair0637_mem
#check @AspisRefine.Pinned.pair0638_mem
#print axioms AspisRefine.Pinned.pair0638_mem
#check @AspisRefine.Pinned.pair0639_mem
#print axioms AspisRefine.Pinned.pair0639_mem
#check @AspisRefine.Pinned.pair0640_mem
#print axioms AspisRefine.Pinned.pair0640_mem
#check @AspisRefine.Pinned.pair0641_mem
#print axioms AspisRefine.Pinned.pair0641_mem
#check @AspisRefine.Pinned.pair0642_mem
#print axioms AspisRefine.Pinned.pair0642_mem
#check @AspisRefine.Pinned.pair0643_mem
#print axioms AspisRefine.Pinned.pair0643_mem
#check @AspisRefine.Pinned.pair0644_mem
#print axioms AspisRefine.Pinned.pair0644_mem
#check @AspisRefine.Pinned.pair0645_mem
#print axioms AspisRefine.Pinned.pair0645_mem
#check @AspisRefine.Pinned.pair0646_mem
#print axioms AspisRefine.Pinned.pair0646_mem
#check @AspisRefine.Pinned.pair0647_mem
#print axioms AspisRefine.Pinned.pair0647_mem
#check @AspisRefine.Pinned.pair0648_mem
#print axioms AspisRefine.Pinned.pair0648_mem
#check @AspisRefine.Pinned.pair0649_mem
#print axioms AspisRefine.Pinned.pair0649_mem
#check @AspisRefine.Pinned.pair0650_mem
#print axioms AspisRefine.Pinned.pair0650_mem
#check @AspisRefine.Pinned.pair0651_mem
#print axioms AspisRefine.Pinned.pair0651_mem
#check @AspisRefine.Pinned.pair0652_mem
#print axioms AspisRefine.Pinned.pair0652_mem
#check @AspisRefine.Pinned.pair0653_mem
#print axioms AspisRefine.Pinned.pair0653_mem
#check @AspisRefine.Pinned.pair0654_mem
#print axioms AspisRefine.Pinned.pair0654_mem
#check @AspisRefine.Pinned.pair0655_mem
#print axioms AspisRefine.Pinned.pair0655_mem
#check @AspisRefine.Pinned.pair0656_mem
#print axioms AspisRefine.Pinned.pair0656_mem
#check @AspisRefine.Pinned.pair0657_mem
#print axioms AspisRefine.Pinned.pair0657_mem
#check @AspisRefine.Pinned.pair0658_mem
#print axioms AspisRefine.Pinned.pair0658_mem
#check @AspisRefine.Pinned.pair0659_mem
#print axioms AspisRefine.Pinned.pair0659_mem
#check @AspisRefine.Pinned.pair0660_mem
#print axioms AspisRefine.Pinned.pair0660_mem
#check @AspisRefine.Pinned.pair0661_mem
#print axioms AspisRefine.Pinned.pair0661_mem
#check @AspisRefine.Pinned.pair0662_mem
#print axioms AspisRefine.Pinned.pair0662_mem
#check @AspisRefine.Pinned.pair0663_mem
#print axioms AspisRefine.Pinned.pair0663_mem
#check @AspisRefine.Pinned.pair0664_mem
#print axioms AspisRefine.Pinned.pair0664_mem
#check @AspisRefine.Pinned.pair0665_mem
#print axioms AspisRefine.Pinned.pair0665_mem
#check @AspisRefine.Pinned.pair0666_mem
#print axioms AspisRefine.Pinned.pair0666_mem
#check @AspisRefine.Pinned.pair0667_mem
#print axioms AspisRefine.Pinned.pair0667_mem
#check @AspisRefine.Pinned.pair0668_mem
#print axioms AspisRefine.Pinned.pair0668_mem
#check @AspisRefine.Pinned.pair0669_mem
#print axioms AspisRefine.Pinned.pair0669_mem
#check @AspisRefine.Pinned.pair0670_mem
#print axioms AspisRefine.Pinned.pair0670_mem
#check @AspisRefine.Pinned.pair0671_mem
#print axioms AspisRefine.Pinned.pair0671_mem
#check @AspisRefine.Pinned.pair0672_mem
#print axioms AspisRefine.Pinned.pair0672_mem
#check @AspisRefine.Pinned.pair0673_mem
#print axioms AspisRefine.Pinned.pair0673_mem
#check @AspisRefine.Pinned.pair0674_mem
#print axioms AspisRefine.Pinned.pair0674_mem
#check @AspisRefine.Pinned.pair0675_mem
#print axioms AspisRefine.Pinned.pair0675_mem
#check @AspisRefine.Pinned.pair0676_mem
#print axioms AspisRefine.Pinned.pair0676_mem
#check @AspisRefine.Pinned.pair0677_mem
#print axioms AspisRefine.Pinned.pair0677_mem
#check @AspisRefine.Pinned.pair0678_mem
#print axioms AspisRefine.Pinned.pair0678_mem
#check @AspisRefine.Pinned.pair0679_mem
#print axioms AspisRefine.Pinned.pair0679_mem
#check @AspisRefine.Pinned.pair0680_mem
#print axioms AspisRefine.Pinned.pair0680_mem
#check @AspisRefine.Pinned.pair0681_mem
#print axioms AspisRefine.Pinned.pair0681_mem
#check @AspisRefine.Pinned.pair0682_mem
#print axioms AspisRefine.Pinned.pair0682_mem
#check @AspisRefine.Pinned.pair0683_mem
#print axioms AspisRefine.Pinned.pair0683_mem
#check @AspisRefine.Pinned.pair0684_mem
#print axioms AspisRefine.Pinned.pair0684_mem
#check @AspisRefine.Pinned.pair0685_mem
#print axioms AspisRefine.Pinned.pair0685_mem
#check @AspisRefine.Pinned.pair0686_mem
#print axioms AspisRefine.Pinned.pair0686_mem
#check @AspisRefine.Pinned.pair0687_mem
#print axioms AspisRefine.Pinned.pair0687_mem
#check @AspisRefine.Pinned.pair0688_mem
#print axioms AspisRefine.Pinned.pair0688_mem
#check @AspisRefine.Pinned.pair0689_mem
#print axioms AspisRefine.Pinned.pair0689_mem
#check @AspisRefine.Pinned.pair0690_mem
#print axioms AspisRefine.Pinned.pair0690_mem
#check @AspisRefine.Pinned.pair0691_mem
#print axioms AspisRefine.Pinned.pair0691_mem
#check @AspisRefine.Pinned.pair0692_mem
#print axioms AspisRefine.Pinned.pair0692_mem
#check @AspisRefine.Pinned.pair0693_mem
#print axioms AspisRefine.Pinned.pair0693_mem
#check @AspisRefine.Pinned.pair0694_mem
#print axioms AspisRefine.Pinned.pair0694_mem
#check @AspisRefine.Pinned.pair0695_mem
#print axioms AspisRefine.Pinned.pair0695_mem
#check @AspisRefine.Pinned.pair0696_mem
#print axioms AspisRefine.Pinned.pair0696_mem
#check @AspisRefine.Pinned.pair0697_mem
#print axioms AspisRefine.Pinned.pair0697_mem
#check @AspisRefine.Pinned.pair0698_mem
#print axioms AspisRefine.Pinned.pair0698_mem
#check @AspisRefine.Pinned.pair0699_mem
#print axioms AspisRefine.Pinned.pair0699_mem
#check @AspisRefine.Pinned.pair0700_mem
#print axioms AspisRefine.Pinned.pair0700_mem
#check @AspisRefine.Pinned.pair0701_mem
#print axioms AspisRefine.Pinned.pair0701_mem
#check @AspisRefine.Pinned.pair0702_mem
#print axioms AspisRefine.Pinned.pair0702_mem
#check @AspisRefine.Pinned.pair0703_mem
#print axioms AspisRefine.Pinned.pair0703_mem
#check @AspisRefine.Pinned.pair0704_mem
#print axioms AspisRefine.Pinned.pair0704_mem
#check @AspisRefine.Pinned.pair0705_mem
#print axioms AspisRefine.Pinned.pair0705_mem
#check @AspisRefine.Pinned.pair0706_mem
#print axioms AspisRefine.Pinned.pair0706_mem
#check @AspisRefine.Pinned.pair0707_mem
#print axioms AspisRefine.Pinned.pair0707_mem
#check @AspisRefine.Pinned.pair0708_mem
#print axioms AspisRefine.Pinned.pair0708_mem
#check @AspisRefine.Pinned.pair0709_mem
#print axioms AspisRefine.Pinned.pair0709_mem
#check @AspisRefine.Pinned.pair0710_mem
#print axioms AspisRefine.Pinned.pair0710_mem
#check @AspisRefine.Pinned.pair0711_mem
#print axioms AspisRefine.Pinned.pair0711_mem
#check @AspisRefine.Pinned.pair0712_mem
#print axioms AspisRefine.Pinned.pair0712_mem
#check @AspisRefine.Pinned.pair0713_mem
#print axioms AspisRefine.Pinned.pair0713_mem
#check @AspisRefine.Pinned.pair0714_mem
#print axioms AspisRefine.Pinned.pair0714_mem
#check @AspisRefine.Pinned.pair0715_mem
#print axioms AspisRefine.Pinned.pair0715_mem
#check @AspisRefine.Pinned.pair0716_mem
#print axioms AspisRefine.Pinned.pair0716_mem
#check @AspisRefine.Pinned.pair0717_mem
#print axioms AspisRefine.Pinned.pair0717_mem
#check @AspisRefine.Pinned.pair0718_mem
#print axioms AspisRefine.Pinned.pair0718_mem
#check @AspisRefine.Pinned.pair0719_mem
#print axioms AspisRefine.Pinned.pair0719_mem
#check @AspisRefine.Pinned.pair0720_mem
#print axioms AspisRefine.Pinned.pair0720_mem
#check @AspisRefine.Pinned.pair0721_mem
#print axioms AspisRefine.Pinned.pair0721_mem
#check @AspisRefine.Pinned.pair0722_mem
#print axioms AspisRefine.Pinned.pair0722_mem
#check @AspisRefine.Pinned.pair0723_mem
#print axioms AspisRefine.Pinned.pair0723_mem
#check @AspisRefine.Pinned.pair0724_mem
#print axioms AspisRefine.Pinned.pair0724_mem
#check @AspisRefine.Pinned.pair0725_mem
#print axioms AspisRefine.Pinned.pair0725_mem
#check @AspisRefine.Pinned.pair0726_mem
#print axioms AspisRefine.Pinned.pair0726_mem
#check @AspisRefine.Pinned.pair0727_mem
#print axioms AspisRefine.Pinned.pair0727_mem
#check @AspisRefine.Pinned.pair0728_mem
#print axioms AspisRefine.Pinned.pair0728_mem
#check @AspisRefine.Pinned.pair0729_mem
#print axioms AspisRefine.Pinned.pair0729_mem
#check @AspisRefine.Pinned.pair0730_mem
#print axioms AspisRefine.Pinned.pair0730_mem
#check @AspisRefine.Pinned.pair0731_mem
#print axioms AspisRefine.Pinned.pair0731_mem
#check @AspisRefine.Pinned.pair0732_mem
#print axioms AspisRefine.Pinned.pair0732_mem
#check @AspisRefine.Pinned.pair0733_mem
#print axioms AspisRefine.Pinned.pair0733_mem
#check @AspisRefine.Pinned.pair0734_mem
#print axioms AspisRefine.Pinned.pair0734_mem
#check @AspisRefine.Pinned.pair0735_mem
#print axioms AspisRefine.Pinned.pair0735_mem
#check @AspisRefine.Pinned.pair0736_mem
#print axioms AspisRefine.Pinned.pair0736_mem
#check @AspisRefine.Pinned.pair0737_mem
#print axioms AspisRefine.Pinned.pair0737_mem
#check @AspisRefine.Pinned.pair0738_mem
#print axioms AspisRefine.Pinned.pair0738_mem
#check @AspisRefine.Pinned.pair0739_mem
#print axioms AspisRefine.Pinned.pair0739_mem
#check @AspisRefine.Pinned.pair0740_mem
#print axioms AspisRefine.Pinned.pair0740_mem
#check @AspisRefine.Pinned.pair0741_mem
#print axioms AspisRefine.Pinned.pair0741_mem
#check @AspisRefine.Pinned.pair0742_mem
#print axioms AspisRefine.Pinned.pair0742_mem
#check @AspisRefine.Pinned.pair0743_mem
#print axioms AspisRefine.Pinned.pair0743_mem
#check @AspisRefine.Pinned.pair0744_mem
#print axioms AspisRefine.Pinned.pair0744_mem
#check @AspisRefine.Pinned.pair0745_mem
#print axioms AspisRefine.Pinned.pair0745_mem
#check @AspisRefine.Pinned.pair0746_mem
#print axioms AspisRefine.Pinned.pair0746_mem
#check @AspisRefine.Pinned.pair0747_mem
#print axioms AspisRefine.Pinned.pair0747_mem
#check @AspisRefine.Pinned.pair0748_mem
#print axioms AspisRefine.Pinned.pair0748_mem
#check @AspisRefine.Pinned.pair0749_mem
#print axioms AspisRefine.Pinned.pair0749_mem
#check @AspisRefine.Pinned.pair0750_mem
#print axioms AspisRefine.Pinned.pair0750_mem
#check @AspisRefine.Pinned.pair0751_mem
#print axioms AspisRefine.Pinned.pair0751_mem
#check @AspisRefine.Pinned.pair0752_mem
#print axioms AspisRefine.Pinned.pair0752_mem
#check @AspisRefine.Pinned.pair0753_mem
#print axioms AspisRefine.Pinned.pair0753_mem
#check @AspisRefine.Pinned.pair0754_mem
#print axioms AspisRefine.Pinned.pair0754_mem
#check @AspisRefine.Pinned.pair0755_mem
#print axioms AspisRefine.Pinned.pair0755_mem
#check @AspisRefine.Pinned.pair0756_mem
#print axioms AspisRefine.Pinned.pair0756_mem
#check @AspisRefine.Pinned.pair0757_mem
#print axioms AspisRefine.Pinned.pair0757_mem
#check @AspisRefine.Pinned.pair0758_mem
#print axioms AspisRefine.Pinned.pair0758_mem
#check @AspisRefine.Pinned.pair0759_mem
#print axioms AspisRefine.Pinned.pair0759_mem
#check @AspisRefine.Pinned.pair0760_mem
#print axioms AspisRefine.Pinned.pair0760_mem
#check @AspisRefine.Pinned.pair0761_mem
#print axioms AspisRefine.Pinned.pair0761_mem
#check @AspisRefine.Pinned.pair0762_mem
#print axioms AspisRefine.Pinned.pair0762_mem
#check @AspisRefine.Pinned.pair0763_mem
#print axioms AspisRefine.Pinned.pair0763_mem
#check @AspisRefine.Pinned.pair0764_mem
#print axioms AspisRefine.Pinned.pair0764_mem
#check @AspisRefine.Pinned.pair0765_mem
#print axioms AspisRefine.Pinned.pair0765_mem
#check @AspisRefine.Pinned.pair0766_mem
#print axioms AspisRefine.Pinned.pair0766_mem
#check @AspisRefine.Pinned.pair0767_mem
#print axioms AspisRefine.Pinned.pair0767_mem
#check @AspisRefine.Pinned.pair0768_mem
#print axioms AspisRefine.Pinned.pair0768_mem
#check @AspisRefine.Pinned.pair0769_mem
#print axioms AspisRefine.Pinned.pair0769_mem
#check @AspisRefine.Pinned.pair0770_mem
#print axioms AspisRefine.Pinned.pair0770_mem
#check @AspisRefine.Pinned.pair0771_mem
#print axioms AspisRefine.Pinned.pair0771_mem
#check @AspisRefine.Pinned.pair0772_mem
#print axioms AspisRefine.Pinned.pair0772_mem
#check @AspisRefine.Pinned.pair0773_mem
#print axioms AspisRefine.Pinned.pair0773_mem
#check @AspisRefine.Pinned.pair0774_mem
#print axioms AspisRefine.Pinned.pair0774_mem
#check @AspisRefine.Pinned.pair0775_mem
#print axioms AspisRefine.Pinned.pair0775_mem
#check @AspisRefine.Pinned.pair0776_mem
#print axioms AspisRefine.Pinned.pair0776_mem
#check @AspisRefine.Pinned.pair0777_mem
#print axioms AspisRefine.Pinned.pair0777_mem
#check @AspisRefine.Pinned.pair0778_mem
#print axioms AspisRefine.Pinned.pair0778_mem
#check @AspisRefine.Pinned.pair0779_mem
#print axioms AspisRefine.Pinned.pair0779_mem
#check @AspisRefine.Pinned.pair0780_mem
#print axioms AspisRefine.Pinned.pair0780_mem
#check @AspisRefine.Pinned.pair0781_mem
#print axioms AspisRefine.Pinned.pair0781_mem
#check @AspisRefine.Pinned.pair0782_mem
#print axioms AspisRefine.Pinned.pair0782_mem
#check @AspisRefine.Pinned.pair0783_mem
#print axioms AspisRefine.Pinned.pair0783_mem
#check @AspisRefine.Pinned.pair0784_mem
#print axioms AspisRefine.Pinned.pair0784_mem
#check @AspisRefine.Pinned.pair0785_mem
#print axioms AspisRefine.Pinned.pair0785_mem
#check @AspisRefine.Pinned.pair0786_mem
#print axioms AspisRefine.Pinned.pair0786_mem
#check @AspisRefine.Pinned.pair0787_mem
#print axioms AspisRefine.Pinned.pair0787_mem
#check @AspisRefine.Pinned.pair0788_mem
#print axioms AspisRefine.Pinned.pair0788_mem
#check @AspisRefine.Pinned.pair0789_mem
#print axioms AspisRefine.Pinned.pair0789_mem
#check @AspisRefine.Pinned.pair0790_mem
#print axioms AspisRefine.Pinned.pair0790_mem
#check @AspisRefine.Pinned.pair0791_mem
#print axioms AspisRefine.Pinned.pair0791_mem
#check @AspisRefine.Pinned.pair0792_mem
#print axioms AspisRefine.Pinned.pair0792_mem
#check @AspisRefine.Pinned.pair0793_mem
#print axioms AspisRefine.Pinned.pair0793_mem
#check @AspisRefine.Pinned.pair0794_mem
#print axioms AspisRefine.Pinned.pair0794_mem
#check @AspisRefine.Pinned.pair0795_mem
#print axioms AspisRefine.Pinned.pair0795_mem
#check @AspisRefine.Pinned.pair0796_mem
#print axioms AspisRefine.Pinned.pair0796_mem
#check @AspisRefine.Pinned.pair0797_mem
#print axioms AspisRefine.Pinned.pair0797_mem
#check @AspisRefine.Pinned.pair0798_mem
#print axioms AspisRefine.Pinned.pair0798_mem
#check @AspisRefine.Pinned.pair0799_mem
#print axioms AspisRefine.Pinned.pair0799_mem
#check @AspisRefine.Pinned.pair0800_mem
#print axioms AspisRefine.Pinned.pair0800_mem
#check @AspisRefine.Pinned.pair0801_mem
#print axioms AspisRefine.Pinned.pair0801_mem
#check @AspisRefine.Pinned.pair0802_mem
#print axioms AspisRefine.Pinned.pair0802_mem
#check @AspisRefine.Pinned.pair0803_mem
#print axioms AspisRefine.Pinned.pair0803_mem
#check @AspisRefine.Pinned.pair0804_mem
#print axioms AspisRefine.Pinned.pair0804_mem
#check @AspisRefine.Pinned.pair0805_mem
#print axioms AspisRefine.Pinned.pair0805_mem
#check @AspisRefine.Pinned.pair0806_mem
#print axioms AspisRefine.Pinned.pair0806_mem
#check @AspisRefine.Pinned.pair0807_mem
#print axioms AspisRefine.Pinned.pair0807_mem
#check @AspisRefine.Pinned.pair0808_mem
#print axioms AspisRefine.Pinned.pair0808_mem
#check @AspisRefine.Pinned.pair0809_mem
#print axioms AspisRefine.Pinned.pair0809_mem
#check @AspisRefine.Pinned.pair0810_mem
#print axioms AspisRefine.Pinned.pair0810_mem
#check @AspisRefine.Pinned.pair0811_mem
#print axioms AspisRefine.Pinned.pair0811_mem
#check @AspisRefine.Pinned.pair0812_mem
#print axioms AspisRefine.Pinned.pair0812_mem
#check @AspisRefine.Pinned.pair0813_mem
#print axioms AspisRefine.Pinned.pair0813_mem
#check @AspisRefine.Pinned.pair0814_mem
#print axioms AspisRefine.Pinned.pair0814_mem
#check @AspisRefine.Pinned.pair0815_mem
#print axioms AspisRefine.Pinned.pair0815_mem
#check @AspisRefine.Pinned.pair0816_mem
#print axioms AspisRefine.Pinned.pair0816_mem
#check @AspisRefine.Pinned.pair0817_mem
#print axioms AspisRefine.Pinned.pair0817_mem
#check @AspisRefine.Pinned.pair0818_mem
#print axioms AspisRefine.Pinned.pair0818_mem
#check @AspisRefine.Pinned.pair0819_mem
#print axioms AspisRefine.Pinned.pair0819_mem
#check @AspisRefine.Pinned.pair0820_mem
#print axioms AspisRefine.Pinned.pair0820_mem
#check @AspisRefine.Pinned.pair0821_mem
#print axioms AspisRefine.Pinned.pair0821_mem
#check @AspisRefine.Pinned.pair0822_mem
#print axioms AspisRefine.Pinned.pair0822_mem
#check @AspisRefine.Pinned.pair0823_mem
#print axioms AspisRefine.Pinned.pair0823_mem
#check @AspisRefine.Pinned.pair0824_mem
#print axioms AspisRefine.Pinned.pair0824_mem
#check @AspisRefine.Pinned.pair0825_mem
#print axioms AspisRefine.Pinned.pair0825_mem
#check @AspisRefine.Pinned.pair0826_mem
#print axioms AspisRefine.Pinned.pair0826_mem
#check @AspisRefine.Pinned.pair0827_mem
#print axioms AspisRefine.Pinned.pair0827_mem
#check @AspisRefine.Pinned.pair0828_mem
#print axioms AspisRefine.Pinned.pair0828_mem
#check @AspisRefine.Pinned.pair0829_mem
#print axioms AspisRefine.Pinned.pair0829_mem
#check @AspisRefine.Pinned.pair0830_mem
#print axioms AspisRefine.Pinned.pair0830_mem
#check @AspisRefine.Pinned.pair0831_mem
#print axioms AspisRefine.Pinned.pair0831_mem
#check @AspisRefine.Pinned.pair0832_mem
#print axioms AspisRefine.Pinned.pair0832_mem
#check @AspisRefine.Pinned.pair0833_mem
#print axioms AspisRefine.Pinned.pair0833_mem
#check @AspisRefine.Pinned.pair0834_mem
#print axioms AspisRefine.Pinned.pair0834_mem
#check @AspisRefine.Pinned.pair0835_mem
#print axioms AspisRefine.Pinned.pair0835_mem
#check @AspisRefine.Pinned.pair0836_mem
#print axioms AspisRefine.Pinned.pair0836_mem
#check @AspisRefine.Pinned.pair0837_mem
#print axioms AspisRefine.Pinned.pair0837_mem
#check @AspisRefine.Pinned.pair0838_mem
#print axioms AspisRefine.Pinned.pair0838_mem
#check @AspisRefine.Pinned.pair0839_mem
#print axioms AspisRefine.Pinned.pair0839_mem
#check @AspisRefine.Pinned.pair0840_mem
#print axioms AspisRefine.Pinned.pair0840_mem
#check @AspisRefine.Pinned.pair0841_mem
#print axioms AspisRefine.Pinned.pair0841_mem
#check @AspisRefine.Pinned.pair0842_mem
#print axioms AspisRefine.Pinned.pair0842_mem
#check @AspisRefine.Pinned.pair0843_mem
#print axioms AspisRefine.Pinned.pair0843_mem
#check @AspisRefine.Pinned.pair0844_mem
#print axioms AspisRefine.Pinned.pair0844_mem
#check @AspisRefine.Pinned.pair0845_mem
#print axioms AspisRefine.Pinned.pair0845_mem
#check @AspisRefine.Pinned.pair0846_mem
#print axioms AspisRefine.Pinned.pair0846_mem
#check @AspisRefine.Pinned.pair0847_mem
#print axioms AspisRefine.Pinned.pair0847_mem
#check @AspisRefine.Pinned.pair0848_mem
#print axioms AspisRefine.Pinned.pair0848_mem
#check @AspisRefine.Pinned.pair0849_mem
#print axioms AspisRefine.Pinned.pair0849_mem
#check @AspisRefine.Pinned.pair0850_mem
#print axioms AspisRefine.Pinned.pair0850_mem
#check @AspisRefine.Pinned.pair0851_mem
#print axioms AspisRefine.Pinned.pair0851_mem
#check @AspisRefine.Pinned.pair0852_mem
#print axioms AspisRefine.Pinned.pair0852_mem
#check @AspisRefine.Pinned.pair0853_mem
#print axioms AspisRefine.Pinned.pair0853_mem
#check @AspisRefine.Pinned.pair0854_mem
#print axioms AspisRefine.Pinned.pair0854_mem
#check @AspisRefine.Pinned.pair0855_mem
#print axioms AspisRefine.Pinned.pair0855_mem
#check @AspisRefine.Pinned.pair0856_mem
#print axioms AspisRefine.Pinned.pair0856_mem
#check @AspisRefine.Pinned.pair0857_mem
#print axioms AspisRefine.Pinned.pair0857_mem
#check @AspisRefine.Pinned.pair0858_mem
#print axioms AspisRefine.Pinned.pair0858_mem
#check @AspisRefine.Pinned.pair0859_mem
#print axioms AspisRefine.Pinned.pair0859_mem
#check @AspisRefine.Pinned.pair0860_mem
#print axioms AspisRefine.Pinned.pair0860_mem
#check @AspisRefine.Pinned.pair0861_mem
#print axioms AspisRefine.Pinned.pair0861_mem
#check @AspisRefine.Pinned.pair0862_mem
#print axioms AspisRefine.Pinned.pair0862_mem
#check @AspisRefine.Pinned.pair0863_mem
#print axioms AspisRefine.Pinned.pair0863_mem
#check @AspisRefine.Pinned.pair0864_mem
#print axioms AspisRefine.Pinned.pair0864_mem
#check @AspisRefine.Pinned.pair0865_mem
#print axioms AspisRefine.Pinned.pair0865_mem
#check @AspisRefine.Pinned.pair0866_mem
#print axioms AspisRefine.Pinned.pair0866_mem
#check @AspisRefine.Pinned.pair0867_mem
#print axioms AspisRefine.Pinned.pair0867_mem
#check @AspisRefine.Pinned.pair0868_mem
#print axioms AspisRefine.Pinned.pair0868_mem
#check @AspisRefine.Pinned.pair0869_mem
#print axioms AspisRefine.Pinned.pair0869_mem
#check @AspisRefine.Pinned.pair0870_mem
#print axioms AspisRefine.Pinned.pair0870_mem
#check @AspisRefine.Pinned.pair0871_mem
#print axioms AspisRefine.Pinned.pair0871_mem
#check @AspisRefine.Pinned.pair0872_mem
#print axioms AspisRefine.Pinned.pair0872_mem
#check @AspisRefine.Pinned.pair0873_mem
#print axioms AspisRefine.Pinned.pair0873_mem
#check @AspisRefine.Pinned.pair0874_mem
#print axioms AspisRefine.Pinned.pair0874_mem
#check @AspisRefine.Pinned.pair0875_mem
#print axioms AspisRefine.Pinned.pair0875_mem
#check @AspisRefine.Pinned.pair0876_mem
#print axioms AspisRefine.Pinned.pair0876_mem
#check @AspisRefine.Pinned.pair0877_mem
#print axioms AspisRefine.Pinned.pair0877_mem
#check @AspisRefine.Pinned.pair0878_mem
#print axioms AspisRefine.Pinned.pair0878_mem
#check @AspisRefine.Pinned.pair0879_mem
#print axioms AspisRefine.Pinned.pair0879_mem
#check @AspisRefine.Pinned.pair0880_mem
#print axioms AspisRefine.Pinned.pair0880_mem
#check @AspisRefine.Pinned.pair0881_mem
#print axioms AspisRefine.Pinned.pair0881_mem
#check @AspisRefine.Pinned.pair0882_mem
#print axioms AspisRefine.Pinned.pair0882_mem
#check @AspisRefine.Pinned.pair0883_mem
#print axioms AspisRefine.Pinned.pair0883_mem
#check @AspisRefine.Pinned.pair0884_mem
#print axioms AspisRefine.Pinned.pair0884_mem
#check @AspisRefine.Pinned.pair0885_mem
#print axioms AspisRefine.Pinned.pair0885_mem
#check @AspisRefine.Pinned.pair0886_mem
#print axioms AspisRefine.Pinned.pair0886_mem
#check @AspisRefine.Pinned.pair0887_mem
#print axioms AspisRefine.Pinned.pair0887_mem
#check @AspisRefine.Pinned.pair0888_mem
#print axioms AspisRefine.Pinned.pair0888_mem
#check @AspisRefine.Pinned.pair0889_mem
#print axioms AspisRefine.Pinned.pair0889_mem
#check @AspisRefine.Pinned.pair0890_mem
#print axioms AspisRefine.Pinned.pair0890_mem
#check @AspisRefine.Pinned.pair0891_mem
#print axioms AspisRefine.Pinned.pair0891_mem
#check @AspisRefine.Pinned.pair0892_mem
#print axioms AspisRefine.Pinned.pair0892_mem
#check @AspisRefine.Pinned.pair0893_mem
#print axioms AspisRefine.Pinned.pair0893_mem
#check @AspisRefine.Pinned.pair0894_mem
#print axioms AspisRefine.Pinned.pair0894_mem
#check @AspisRefine.Pinned.pair0895_mem
#print axioms AspisRefine.Pinned.pair0895_mem
#check @AspisRefine.Pinned.pair0896_mem
#print axioms AspisRefine.Pinned.pair0896_mem
#check @AspisRefine.Pinned.pair0897_mem
#print axioms AspisRefine.Pinned.pair0897_mem
#check @AspisRefine.Pinned.pair0898_mem
#print axioms AspisRefine.Pinned.pair0898_mem
#check @AspisRefine.Pinned.pair0899_mem
#print axioms AspisRefine.Pinned.pair0899_mem
#check @AspisRefine.Pinned.pair0900_mem
#print axioms AspisRefine.Pinned.pair0900_mem
#check @AspisRefine.Pinned.pair0901_mem
#print axioms AspisRefine.Pinned.pair0901_mem
#check @AspisRefine.Pinned.pair0902_mem
#print axioms AspisRefine.Pinned.pair0902_mem
#check @AspisRefine.Pinned.pair0903_mem
#print axioms AspisRefine.Pinned.pair0903_mem
#check @AspisRefine.Pinned.pair0904_mem
#print axioms AspisRefine.Pinned.pair0904_mem
#check @AspisRefine.Pinned.pair0905_mem
#print axioms AspisRefine.Pinned.pair0905_mem
#check @AspisRefine.Pinned.pair0906_mem
#print axioms AspisRefine.Pinned.pair0906_mem
#check @AspisRefine.Pinned.pair0907_mem
#print axioms AspisRefine.Pinned.pair0907_mem
#check @AspisRefine.Pinned.pair0908_mem
#print axioms AspisRefine.Pinned.pair0908_mem
#check @AspisRefine.Pinned.pair0909_mem
#print axioms AspisRefine.Pinned.pair0909_mem
#check @AspisRefine.Pinned.pair0910_mem
#print axioms AspisRefine.Pinned.pair0910_mem
#check @AspisRefine.Pinned.pair0911_mem
#print axioms AspisRefine.Pinned.pair0911_mem
#check @AspisRefine.Pinned.pair0912_mem
#print axioms AspisRefine.Pinned.pair0912_mem
#check @AspisRefine.Pinned.pair0913_mem
#print axioms AspisRefine.Pinned.pair0913_mem
#check @AspisRefine.Pinned.pair0914_mem
#print axioms AspisRefine.Pinned.pair0914_mem
#check @AspisRefine.Pinned.pair0915_mem
#print axioms AspisRefine.Pinned.pair0915_mem
#check @AspisRefine.Pinned.pair0916_mem
#print axioms AspisRefine.Pinned.pair0916_mem
#check @AspisRefine.Pinned.pair0917_mem
#print axioms AspisRefine.Pinned.pair0917_mem
#check @AspisRefine.Pinned.pair0918_mem
#print axioms AspisRefine.Pinned.pair0918_mem
#check @AspisRefine.Pinned.pair0919_mem
#print axioms AspisRefine.Pinned.pair0919_mem
#check @AspisRefine.Pinned.pair0920_mem
#print axioms AspisRefine.Pinned.pair0920_mem
#check @AspisRefine.Pinned.pair0921_mem
#print axioms AspisRefine.Pinned.pair0921_mem
#check @AspisRefine.Pinned.pair0922_mem
#print axioms AspisRefine.Pinned.pair0922_mem
#check @AspisRefine.Pinned.pair0923_mem
#print axioms AspisRefine.Pinned.pair0923_mem
#check @AspisRefine.Pinned.pair0924_mem
#print axioms AspisRefine.Pinned.pair0924_mem
#check @AspisRefine.Pinned.pair0925_mem
#print axioms AspisRefine.Pinned.pair0925_mem
#check @AspisRefine.Pinned.pair0926_mem
#print axioms AspisRefine.Pinned.pair0926_mem
#check @AspisRefine.Pinned.pair0927_mem
#print axioms AspisRefine.Pinned.pair0927_mem
#check @AspisRefine.Pinned.pair0928_mem
#print axioms AspisRefine.Pinned.pair0928_mem
#check @AspisRefine.Pinned.pair0929_mem
#print axioms AspisRefine.Pinned.pair0929_mem
#check @AspisRefine.Pinned.pair0930_mem
#print axioms AspisRefine.Pinned.pair0930_mem
#check @AspisRefine.Pinned.pair0931_mem
#print axioms AspisRefine.Pinned.pair0931_mem
#check @AspisRefine.Pinned.pair0932_mem
#print axioms AspisRefine.Pinned.pair0932_mem
#check @AspisRefine.Pinned.pair0933_mem
#print axioms AspisRefine.Pinned.pair0933_mem
#check @AspisRefine.Pinned.pair0934_mem
#print axioms AspisRefine.Pinned.pair0934_mem
#check @AspisRefine.Pinned.pair0935_mem
#print axioms AspisRefine.Pinned.pair0935_mem
#check @AspisRefine.Pinned.pair0936_mem
#print axioms AspisRefine.Pinned.pair0936_mem
#check @AspisRefine.Pinned.pair0937_mem
#print axioms AspisRefine.Pinned.pair0937_mem
#check @AspisRefine.Pinned.pair0938_mem
#print axioms AspisRefine.Pinned.pair0938_mem
#check @AspisRefine.Pinned.pair0939_mem
#print axioms AspisRefine.Pinned.pair0939_mem
#check @AspisRefine.Pinned.pair0940_mem
#print axioms AspisRefine.Pinned.pair0940_mem
#check @AspisRefine.Pinned.pair0941_mem
#print axioms AspisRefine.Pinned.pair0941_mem
#check @AspisRefine.Pinned.pair0942_mem
#print axioms AspisRefine.Pinned.pair0942_mem
#check @AspisRefine.Pinned.pair0943_mem
#print axioms AspisRefine.Pinned.pair0943_mem
#check @AspisRefine.Pinned.pair0944_mem
#print axioms AspisRefine.Pinned.pair0944_mem
#check @AspisRefine.Pinned.pair0945_mem
#print axioms AspisRefine.Pinned.pair0945_mem
#check @AspisRefine.Pinned.pair0946_mem
#print axioms AspisRefine.Pinned.pair0946_mem
#check @AspisRefine.Pinned.pair0947_mem
#print axioms AspisRefine.Pinned.pair0947_mem
#check @AspisRefine.Pinned.pair0948_mem
#print axioms AspisRefine.Pinned.pair0948_mem
#check @AspisRefine.Pinned.pair0949_mem
#print axioms AspisRefine.Pinned.pair0949_mem
#check @AspisRefine.Pinned.pair0950_mem
#print axioms AspisRefine.Pinned.pair0950_mem
#check @AspisRefine.Pinned.pair0951_mem
#print axioms AspisRefine.Pinned.pair0951_mem
#check @AspisRefine.Pinned.pair0952_mem
#print axioms AspisRefine.Pinned.pair0952_mem
#check @AspisRefine.Pinned.pair0953_mem
#print axioms AspisRefine.Pinned.pair0953_mem
#check @AspisRefine.Pinned.pair0954_mem
#print axioms AspisRefine.Pinned.pair0954_mem
#check @AspisRefine.Pinned.pair0955_mem
#print axioms AspisRefine.Pinned.pair0955_mem
#check @AspisRefine.Pinned.pair0956_mem
#print axioms AspisRefine.Pinned.pair0956_mem
#check @AspisRefine.Pinned.pair0957_mem
#print axioms AspisRefine.Pinned.pair0957_mem
#check @AspisRefine.Pinned.pair0958_mem
#print axioms AspisRefine.Pinned.pair0958_mem
#check @AspisRefine.Pinned.pair0959_mem
#print axioms AspisRefine.Pinned.pair0959_mem
#check @AspisRefine.Pinned.pair0960_mem
#print axioms AspisRefine.Pinned.pair0960_mem
#check @AspisRefine.Pinned.pair0961_mem
#print axioms AspisRefine.Pinned.pair0961_mem
#check @AspisRefine.Pinned.pair0962_mem
#print axioms AspisRefine.Pinned.pair0962_mem
#check @AspisRefine.Pinned.pair0963_mem
#print axioms AspisRefine.Pinned.pair0963_mem
#check @AspisRefine.Pinned.pair0964_mem
#print axioms AspisRefine.Pinned.pair0964_mem
#check @AspisRefine.Pinned.pair0965_mem
#print axioms AspisRefine.Pinned.pair0965_mem
#check @AspisRefine.Pinned.pair0966_mem
#print axioms AspisRefine.Pinned.pair0966_mem
#check @AspisRefine.Pinned.pair0967_mem
#print axioms AspisRefine.Pinned.pair0967_mem
#check @AspisRefine.Pinned.pair0968_mem
#print axioms AspisRefine.Pinned.pair0968_mem
#check @AspisRefine.Pinned.pair0969_mem
#print axioms AspisRefine.Pinned.pair0969_mem
#check @AspisRefine.Pinned.pair0970_mem
#print axioms AspisRefine.Pinned.pair0970_mem
#check @AspisRefine.Pinned.pair0971_mem
#print axioms AspisRefine.Pinned.pair0971_mem
#check @AspisRefine.Pinned.pair0972_mem
#print axioms AspisRefine.Pinned.pair0972_mem
#check @AspisRefine.Pinned.pair0973_mem
#print axioms AspisRefine.Pinned.pair0973_mem
#check @AspisRefine.Pinned.pair0974_mem
#print axioms AspisRefine.Pinned.pair0974_mem
#check @AspisRefine.Pinned.pair0975_mem
#print axioms AspisRefine.Pinned.pair0975_mem
#check @AspisRefine.Pinned.pair0976_mem
#print axioms AspisRefine.Pinned.pair0976_mem
#check @AspisRefine.Pinned.pair0977_mem
#print axioms AspisRefine.Pinned.pair0977_mem
#check @AspisRefine.Pinned.pair0978_mem
#print axioms AspisRefine.Pinned.pair0978_mem
#check @AspisRefine.Pinned.pair0979_mem
#print axioms AspisRefine.Pinned.pair0979_mem
#check @AspisRefine.Pinned.pair0980_mem
#print axioms AspisRefine.Pinned.pair0980_mem
#check @AspisRefine.Pinned.pair0981_mem
#print axioms AspisRefine.Pinned.pair0981_mem
#check @AspisRefine.Pinned.pair0982_mem
#print axioms AspisRefine.Pinned.pair0982_mem
#check @AspisRefine.Pinned.pair0983_mem
#print axioms AspisRefine.Pinned.pair0983_mem
#check @AspisRefine.Pinned.pair0984_mem
#print axioms AspisRefine.Pinned.pair0984_mem
#check @AspisRefine.Pinned.pair0985_mem
#print axioms AspisRefine.Pinned.pair0985_mem
#check @AspisRefine.Pinned.pair0986_mem
#print axioms AspisRefine.Pinned.pair0986_mem
#check @AspisRefine.Pinned.pair0987_mem
#print axioms AspisRefine.Pinned.pair0987_mem
#check @AspisRefine.Pinned.pair0988_mem
#print axioms AspisRefine.Pinned.pair0988_mem
#check @AspisRefine.Pinned.pair0989_mem
#print axioms AspisRefine.Pinned.pair0989_mem
#check @AspisRefine.Pinned.pair0990_mem
#print axioms AspisRefine.Pinned.pair0990_mem
#check @AspisRefine.Pinned.pair0991_mem
#print axioms AspisRefine.Pinned.pair0991_mem
#check @AspisRefine.Pinned.pair0992_mem
#print axioms AspisRefine.Pinned.pair0992_mem
#check @AspisRefine.Pinned.pair0993_mem
#print axioms AspisRefine.Pinned.pair0993_mem
#check @AspisRefine.Pinned.pair0994_mem
#print axioms AspisRefine.Pinned.pair0994_mem
#check @AspisRefine.Pinned.pair0995_mem
#print axioms AspisRefine.Pinned.pair0995_mem
#check @AspisRefine.Pinned.pair0996_mem
#print axioms AspisRefine.Pinned.pair0996_mem
#check @AspisRefine.Pinned.pair0997_mem
#print axioms AspisRefine.Pinned.pair0997_mem
#check @AspisRefine.Pinned.pair0998_mem
#print axioms AspisRefine.Pinned.pair0998_mem
#check @AspisRefine.Pinned.pair0999_mem
#print axioms AspisRefine.Pinned.pair0999_mem
#check @AspisRefine.Pinned.pair1000_mem
#print axioms AspisRefine.Pinned.pair1000_mem
#check @AspisRefine.Pinned.pair1001_mem
#print axioms AspisRefine.Pinned.pair1001_mem
#check @AspisRefine.Pinned.pair1002_mem
#print axioms AspisRefine.Pinned.pair1002_mem
#check @AspisRefine.Pinned.pair1003_mem
#print axioms AspisRefine.Pinned.pair1003_mem
#check @AspisRefine.Pinned.pair1004_mem
#print axioms AspisRefine.Pinned.pair1004_mem
#check @AspisRefine.Pinned.pair1005_mem
#print axioms AspisRefine.Pinned.pair1005_mem
#check @AspisRefine.Pinned.pair1006_mem
#print axioms AspisRefine.Pinned.pair1006_mem
#check @AspisRefine.Pinned.pair1007_mem
#print axioms AspisRefine.Pinned.pair1007_mem
#check @AspisRefine.Pinned.pair1008_mem
#print axioms AspisRefine.Pinned.pair1008_mem
#check @AspisRefine.Pinned.pair1009_mem
#print axioms AspisRefine.Pinned.pair1009_mem
#check @AspisRefine.Pinned.pair1010_mem
#print axioms AspisRefine.Pinned.pair1010_mem
#check @AspisRefine.Pinned.pair1011_mem
#print axioms AspisRefine.Pinned.pair1011_mem
#check @AspisRefine.Pinned.pair1012_mem
#print axioms AspisRefine.Pinned.pair1012_mem
#check @AspisRefine.Pinned.pair1013_mem
#print axioms AspisRefine.Pinned.pair1013_mem
#check @AspisRefine.Pinned.pair1014_mem
#print axioms AspisRefine.Pinned.pair1014_mem
#check @AspisRefine.Pinned.pair1015_mem
#print axioms AspisRefine.Pinned.pair1015_mem
#check @AspisRefine.Pinned.pair1016_mem
#print axioms AspisRefine.Pinned.pair1016_mem
#check @AspisRefine.Pinned.pair1017_mem
#print axioms AspisRefine.Pinned.pair1017_mem
#check @AspisRefine.Pinned.pair1018_mem
#print axioms AspisRefine.Pinned.pair1018_mem
#check @AspisRefine.Pinned.pair1019_mem
#print axioms AspisRefine.Pinned.pair1019_mem
#check @AspisRefine.Pinned.pair1020_mem
#print axioms AspisRefine.Pinned.pair1020_mem
#check @AspisRefine.Pinned.pair1021_mem
#print axioms AspisRefine.Pinned.pair1021_mem
#check @AspisRefine.Pinned.pair1022_mem
#print axioms AspisRefine.Pinned.pair1022_mem
#check @AspisRefine.Pinned.pair1023_mem
#print axioms AspisRefine.Pinned.pair1023_mem
#check @AspisRefine.Pinned.pair1024_mem
#print axioms AspisRefine.Pinned.pair1024_mem
#check @AspisRefine.Pinned.pair1025_mem
#print axioms AspisRefine.Pinned.pair1025_mem
#check @AspisRefine.Pinned.pair1026_mem
#print axioms AspisRefine.Pinned.pair1026_mem
#check @AspisRefine.Pinned.pair1027_mem
#print axioms AspisRefine.Pinned.pair1027_mem
#check @AspisRefine.Pinned.pair1028_mem
#print axioms AspisRefine.Pinned.pair1028_mem
#check @AspisRefine.Pinned.pair1029_mem
#print axioms AspisRefine.Pinned.pair1029_mem
#check @AspisRefine.Pinned.pair1030_mem
#print axioms AspisRefine.Pinned.pair1030_mem
#check @AspisRefine.Pinned.pair1031_mem
#print axioms AspisRefine.Pinned.pair1031_mem
#check @AspisRefine.Pinned.pair1032_mem
#print axioms AspisRefine.Pinned.pair1032_mem
#check @AspisRefine.Pinned.pair1033_mem
#print axioms AspisRefine.Pinned.pair1033_mem
#check @AspisRefine.Pinned.pair1034_mem
#print axioms AspisRefine.Pinned.pair1034_mem
#check @AspisRefine.Pinned.pair1035_mem
#print axioms AspisRefine.Pinned.pair1035_mem
#check @AspisRefine.Pinned.pair1036_mem
#print axioms AspisRefine.Pinned.pair1036_mem
#check @AspisRefine.Pinned.pair1037_mem
#print axioms AspisRefine.Pinned.pair1037_mem
#check @AspisRefine.Pinned.pair1038_mem
#print axioms AspisRefine.Pinned.pair1038_mem
#check @AspisRefine.Pinned.pair1039_mem
#print axioms AspisRefine.Pinned.pair1039_mem
#check @AspisRefine.Pinned.pair1040_mem
#print axioms AspisRefine.Pinned.pair1040_mem
#check @AspisRefine.Pinned.pair1041_mem
#print axioms AspisRefine.Pinned.pair1041_mem
#check @AspisRefine.Pinned.pair1042_mem
#print axioms AspisRefine.Pinned.pair1042_mem
#check @AspisRefine.Pinned.pair1043_mem
#print axioms AspisRefine.Pinned.pair1043_mem
#check @AspisRefine.Pinned.pair1044_mem
#print axioms AspisRefine.Pinned.pair1044_mem
#check @AspisRefine.Pinned.pair1045_mem
#print axioms AspisRefine.Pinned.pair1045_mem
#check @AspisRefine.Pinned.pair1046_mem
#print axioms AspisRefine.Pinned.pair1046_mem
#check @AspisRefine.Pinned.pair1047_mem
#print axioms AspisRefine.Pinned.pair1047_mem
#check @AspisRefine.Pinned.pair1048_mem
#print axioms AspisRefine.Pinned.pair1048_mem
#check @AspisRefine.Pinned.pair1049_mem
#print axioms AspisRefine.Pinned.pair1049_mem
#check @AspisRefine.Pinned.pair1050_mem
#print axioms AspisRefine.Pinned.pair1050_mem
#check @AspisRefine.Pinned.pair1051_mem
#print axioms AspisRefine.Pinned.pair1051_mem
#check @AspisRefine.Pinned.pair1052_mem
#print axioms AspisRefine.Pinned.pair1052_mem
#check @AspisRefine.Pinned.pair1053_mem
#print axioms AspisRefine.Pinned.pair1053_mem
#check @AspisRefine.Pinned.pair1054_mem
#print axioms AspisRefine.Pinned.pair1054_mem
#check @AspisRefine.Pinned.pair1055_mem
#print axioms AspisRefine.Pinned.pair1055_mem
#check @AspisRefine.Pinned.pair1056_mem
#print axioms AspisRefine.Pinned.pair1056_mem
#check @AspisRefine.Pinned.pair1057_mem
#print axioms AspisRefine.Pinned.pair1057_mem
#check @AspisRefine.Pinned.pair1058_mem
#print axioms AspisRefine.Pinned.pair1058_mem
#check @AspisRefine.Pinned.pair1059_mem
#print axioms AspisRefine.Pinned.pair1059_mem
#check @AspisRefine.Pinned.pair1060_mem
#print axioms AspisRefine.Pinned.pair1060_mem
#check @AspisRefine.Pinned.pair1061_mem
#print axioms AspisRefine.Pinned.pair1061_mem
#check @AspisRefine.Pinned.pair1062_mem
#print axioms AspisRefine.Pinned.pair1062_mem
#check @AspisRefine.Pinned.pair1063_mem
#print axioms AspisRefine.Pinned.pair1063_mem
#check @AspisRefine.Pinned.pair1064_mem
#print axioms AspisRefine.Pinned.pair1064_mem
#check @AspisRefine.Pinned.pair1065_mem
#print axioms AspisRefine.Pinned.pair1065_mem
#check @AspisRefine.Pinned.pair1066_mem
#print axioms AspisRefine.Pinned.pair1066_mem
#check @AspisRefine.Pinned.pair1067_mem
#print axioms AspisRefine.Pinned.pair1067_mem
#check @AspisRefine.Pinned.pair1068_mem
#print axioms AspisRefine.Pinned.pair1068_mem
#check @AspisRefine.Pinned.pair1069_mem
#print axioms AspisRefine.Pinned.pair1069_mem
#check @AspisRefine.Pinned.pair1070_mem
#print axioms AspisRefine.Pinned.pair1070_mem
#check @AspisRefine.Pinned.pair1071_mem
#print axioms AspisRefine.Pinned.pair1071_mem
#check @AspisRefine.Pinned.pair1072_mem
#print axioms AspisRefine.Pinned.pair1072_mem
#check @AspisRefine.Pinned.pair1073_mem
#print axioms AspisRefine.Pinned.pair1073_mem
#check @AspisRefine.Pinned.pair1074_mem
#print axioms AspisRefine.Pinned.pair1074_mem
#check @AspisRefine.Pinned.pair1075_mem
#print axioms AspisRefine.Pinned.pair1075_mem
#check @AspisRefine.Pinned.pair1076_mem
#print axioms AspisRefine.Pinned.pair1076_mem
#check @AspisRefine.Pinned.pair1077_mem
#print axioms AspisRefine.Pinned.pair1077_mem
#check @AspisRefine.Pinned.pair1078_mem
#print axioms AspisRefine.Pinned.pair1078_mem
#check @AspisRefine.Pinned.pair1079_mem
#print axioms AspisRefine.Pinned.pair1079_mem
#check @AspisRefine.Pinned.pair1080_mem
#print axioms AspisRefine.Pinned.pair1080_mem
#check @AspisRefine.PinnedProgramAgreement.eval_of_trace_agreement
#print axioms AspisRefine.PinnedProgramAgreement.eval_of_trace_agreement
#check @AspisRefine.PinnedProgramAgreement.eval_of_recorded
#print axioms AspisRefine.PinnedProgramAgreement.eval_of_recorded
#check @AspisRefine.Pinned.segment000_length
#print axioms AspisRefine.Pinned.segment000_length
#check @AspisRefine.Pinned.segment001_length
#print axioms AspisRefine.Pinned.segment001_length
#check @AspisRefine.Pinned.segment002_length
#print axioms AspisRefine.Pinned.segment002_length
#check @AspisRefine.Pinned.segment003_length
#print axioms AspisRefine.Pinned.segment003_length
#check @AspisRefine.Pinned.segment004_length
#print axioms AspisRefine.Pinned.segment004_length
#check @AspisRefine.Pinned.segment005_length
#print axioms AspisRefine.Pinned.segment005_length
#check @AspisRefine.Pinned.segment006_length
#print axioms AspisRefine.Pinned.segment006_length
#check @AspisRefine.Pinned.segment007_length
#print axioms AspisRefine.Pinned.segment007_length
#check @AspisRefine.Pinned.segment008_length
#print axioms AspisRefine.Pinned.segment008_length
#check @AspisRefine.Pinned.segment009_length
#print axioms AspisRefine.Pinned.segment009_length
#check @AspisRefine.Pinned.segment010_length
#print axioms AspisRefine.Pinned.segment010_length
#check @AspisRefine.Pinned.segment011_length
#print axioms AspisRefine.Pinned.segment011_length
#check @AspisRefine.Pinned.segment012_length
#print axioms AspisRefine.Pinned.segment012_length
#check @AspisRefine.Pinned.segment013_length
#print axioms AspisRefine.Pinned.segment013_length
#check @AspisRefine.Pinned.segment014_length
#print axioms AspisRefine.Pinned.segment014_length
#check @AspisRefine.Pinned.segment015_length
#print axioms AspisRefine.Pinned.segment015_length
#check @AspisRefine.Pinned.segment016_length
#print axioms AspisRefine.Pinned.segment016_length
#check @AspisRefine.Pinned.segment017_length
#print axioms AspisRefine.Pinned.segment017_length
#check @AspisRefine.Pinned.segment018_length
#print axioms AspisRefine.Pinned.segment018_length
#check @AspisRefine.Pinned.segment019_length
#print axioms AspisRefine.Pinned.segment019_length
#check @AspisRefine.Pinned.segment020_length
#print axioms AspisRefine.Pinned.segment020_length
#check @AspisRefine.Pinned.segment021_length
#print axioms AspisRefine.Pinned.segment021_length
#check @AspisRefine.Pinned.segment022_length
#print axioms AspisRefine.Pinned.segment022_length
#check @AspisRefine.Pinned.segment023_length
#print axioms AspisRefine.Pinned.segment023_length
#check @AspisRefine.Pinned.segment024_length
#print axioms AspisRefine.Pinned.segment024_length
#check @AspisRefine.Pinned.segment025_length
#print axioms AspisRefine.Pinned.segment025_length
#check @AspisRefine.Pinned.segment026_length
#print axioms AspisRefine.Pinned.segment026_length
#check @AspisRefine.Pinned.segment027_length
#print axioms AspisRefine.Pinned.segment027_length
#check @AspisRefine.Pinned.segment028_length
#print axioms AspisRefine.Pinned.segment028_length
#check @AspisRefine.Pinned.segment029_length
#print axioms AspisRefine.Pinned.segment029_length
#check @AspisRefine.Pinned.segment030_length
#print axioms AspisRefine.Pinned.segment030_length
#check @AspisRefine.Pinned.segment031_length
#print axioms AspisRefine.Pinned.segment031_length
#check @AspisRefine.Pinned.segment032_length
#print axioms AspisRefine.Pinned.segment032_length
#check @AspisRefine.Pinned.segment033_length
#print axioms AspisRefine.Pinned.segment033_length
#check @AspisRefine.Pinned.segment034_length
#print axioms AspisRefine.Pinned.segment034_length
#check @AspisRefine.Pinned.segment035_length
#print axioms AspisRefine.Pinned.segment035_length
#check @AspisRefine.Pinned.segment036_length
#print axioms AspisRefine.Pinned.segment036_length
#check @AspisRefine.Pinned.segment037_length
#print axioms AspisRefine.Pinned.segment037_length
#check @AspisRefine.Pinned.segment038_length
#print axioms AspisRefine.Pinned.segment038_length
#check @AspisRefine.Pinned.segment039_length
#print axioms AspisRefine.Pinned.segment039_length
#check @AspisRefine.Pinned.segment040_length
#print axioms AspisRefine.Pinned.segment040_length
#check @AspisRefine.Pinned.segment041_length
#print axioms AspisRefine.Pinned.segment041_length
#check @AspisRefine.Pinned.segment042_length
#print axioms AspisRefine.Pinned.segment042_length
#check @AspisRefine.Pinned.segment043_length
#print axioms AspisRefine.Pinned.segment043_length
#check @AspisRefine.Pinned.segment044_length
#print axioms AspisRefine.Pinned.segment044_length
#check @AspisRefine.Pinned.segment045_length
#print axioms AspisRefine.Pinned.segment045_length
#check @AspisRefine.Pinned.segment046_length
#print axioms AspisRefine.Pinned.segment046_length
#check @AspisRefine.Pinned.segment047_length
#print axioms AspisRefine.Pinned.segment047_length
#check @AspisRefine.Pinned.segment048_length
#print axioms AspisRefine.Pinned.segment048_length
#check @AspisRefine.Pinned.segment049_length
#print axioms AspisRefine.Pinned.segment049_length
#check @AspisRefine.Pinned.segment050_length
#print axioms AspisRefine.Pinned.segment050_length
#check @AspisRefine.Pinned.segment051_length
#print axioms AspisRefine.Pinned.segment051_length
#check @AspisRefine.Pinned.segment052_length
#print axioms AspisRefine.Pinned.segment052_length
#check @AspisRefine.Pinned.segment053_length
#print axioms AspisRefine.Pinned.segment053_length
#check @AspisRefine.Pinned.segment054_length
#print axioms AspisRefine.Pinned.segment054_length
#check @AspisRefine.Pinned.segment055_length
#print axioms AspisRefine.Pinned.segment055_length
#check @AspisRefine.Pinned.segment056_length
#print axioms AspisRefine.Pinned.segment056_length
#check @AspisRefine.Pinned.segment057_length
#print axioms AspisRefine.Pinned.segment057_length
#check @AspisRefine.Pinned.segment058_length
#print axioms AspisRefine.Pinned.segment058_length
#check @AspisRefine.Pinned.segment059_length
#print axioms AspisRefine.Pinned.segment059_length
#check @AspisRefine.Pinned.segment060_length
#print axioms AspisRefine.Pinned.segment060_length
#check @AspisRefine.Pinned.segment061_length
#print axioms AspisRefine.Pinned.segment061_length
#check @AspisRefine.Pinned.segment062_length
#print axioms AspisRefine.Pinned.segment062_length
#check @AspisRefine.Pinned.segment063_length
#print axioms AspisRefine.Pinned.segment063_length
#check @AspisRefine.Pinned.segment064_length
#print axioms AspisRefine.Pinned.segment064_length
#check @AspisRefine.Pinned.segment065_length
#print axioms AspisRefine.Pinned.segment065_length
#check @AspisRefine.Pinned.segment066_length
#print axioms AspisRefine.Pinned.segment066_length
#check @AspisRefine.Pinned.segment067_length
#print axioms AspisRefine.Pinned.segment067_length
#check @AspisRefine.Pinned.segment068_length
#print axioms AspisRefine.Pinned.segment068_length
#check @AspisRefine.Pinned.segment069_length
#print axioms AspisRefine.Pinned.segment069_length
#check @AspisRefine.Pinned.segment070_length
#print axioms AspisRefine.Pinned.segment070_length
#check @AspisRefine.Pinned.segment071_length
#print axioms AspisRefine.Pinned.segment071_length
#check @AspisRefine.Pinned.segment072_length
#print axioms AspisRefine.Pinned.segment072_length
#check @AspisRefine.Pinned.segment073_length
#print axioms AspisRefine.Pinned.segment073_length
#check @AspisRefine.Pinned.segment074_length
#print axioms AspisRefine.Pinned.segment074_length
#check @AspisRefine.Pinned.segment075_length
#print axioms AspisRefine.Pinned.segment075_length
#check @AspisRefine.Pinned.segment076_length
#print axioms AspisRefine.Pinned.segment076_length
#check @AspisRefine.Pinned.segment077_length
#print axioms AspisRefine.Pinned.segment077_length
#check @AspisRefine.Pinned.segment078_length
#print axioms AspisRefine.Pinned.segment078_length
#check @AspisRefine.Pinned.proofBytes_length
#print axioms AspisRefine.Pinned.proofBytes_length
#check @AspisRefine.Pinned.split16
#print axioms AspisRefine.Pinned.split16
#check @AspisRefine.Pinned.before16_length
#print axioms AspisRefine.Pinned.before16_length
#check @AspisRefine.Pinned.split18375
#print axioms AspisRefine.Pinned.split18375
#check @AspisRefine.Pinned.before18375_length
#print axioms AspisRefine.Pinned.before18375_length
#check @AspisRefine.Pinned.split18983
#print axioms AspisRefine.Pinned.split18983
#check @AspisRefine.Pinned.before18983_length
#print axioms AspisRefine.Pinned.before18983_length
#check @AspisRefine.Pinned.split28359
#print axioms AspisRefine.Pinned.split28359
#check @AspisRefine.Pinned.before28359_length
#print axioms AspisRefine.Pinned.before28359_length
#check @AspisRefine.Pinned.split29063
#print axioms AspisRefine.Pinned.split29063
#check @AspisRefine.Pinned.before29063_length
#print axioms AspisRefine.Pinned.before29063_length
#check @AspisRefine.Pinned.split29767
#print axioms AspisRefine.Pinned.split29767
#check @AspisRefine.Pinned.before29767_length
#print axioms AspisRefine.Pinned.before29767_length
#check @AspisRefine.Pinned.split30471
#print axioms AspisRefine.Pinned.split30471
#check @AspisRefine.Pinned.before30471_length
#print axioms AspisRefine.Pinned.before30471_length
#check @AspisRefine.Pinned.split31175
#print axioms AspisRefine.Pinned.split31175
#check @AspisRefine.Pinned.before31175_length
#print axioms AspisRefine.Pinned.before31175_length
#check @AspisRefine.Pinned.split31879
#print axioms AspisRefine.Pinned.split31879
#check @AspisRefine.Pinned.before31879_length
#print axioms AspisRefine.Pinned.before31879_length
#check @AspisRefine.Pinned.split32583
#print axioms AspisRefine.Pinned.split32583
#check @AspisRefine.Pinned.before32583_length
#print axioms AspisRefine.Pinned.before32583_length
#check @AspisRefine.Pinned.split33287
#print axioms AspisRefine.Pinned.split33287
#check @AspisRefine.Pinned.before33287_length
#print axioms AspisRefine.Pinned.before33287_length
#check @AspisRefine.Pinned.split33991
#print axioms AspisRefine.Pinned.split33991
#check @AspisRefine.Pinned.before33991_length
#print axioms AspisRefine.Pinned.before33991_length
#check @AspisRefine.Pinned.split34695
#print axioms AspisRefine.Pinned.split34695
#check @AspisRefine.Pinned.before34695_length
#print axioms AspisRefine.Pinned.before34695_length
#check @AspisRefine.Pinned.split35335
#print axioms AspisRefine.Pinned.split35335
#check @AspisRefine.Pinned.before35335_length
#print axioms AspisRefine.Pinned.before35335_length
#check @AspisRefine.Pinned.split36007
#print axioms AspisRefine.Pinned.split36007
#check @AspisRefine.Pinned.before36007_length
#print axioms AspisRefine.Pinned.before36007_length
#check @AspisRefine.Pinned.split36615
#print axioms AspisRefine.Pinned.split36615
#check @AspisRefine.Pinned.before36615_length
#print axioms AspisRefine.Pinned.before36615_length
#check @AspisRefine.Pinned.split37191
#print axioms AspisRefine.Pinned.split37191
#check @AspisRefine.Pinned.before37191_length
#print axioms AspisRefine.Pinned.before37191_length
#check @AspisRefine.Pinned.publicBytes_length
#print axioms AspisRefine.Pinned.publicBytes_length
#check @AspisRefine.Pinned.root_bytes
#print axioms AspisRefine.Pinned.root_bytes
#check @AspisRefine.PinnedCertificates.ask_result
#print axioms AspisRefine.PinnedCertificates.ask_result
#check @AspisRefine.PinnedCertificates.slice_middle
#print axioms AspisRefine.PinnedCertificates.slice_middle
#check @AspisRefine.PinnedCertificates.slice_of_split
#print axioms AspisRefine.PinnedCertificates.slice_of_split
#check @AspisRefine.PinnedCertificates.slice_slice
#print axioms AspisRefine.PinnedCertificates.slice_slice
#check @AspisRefine.PinnedCertificates.ascend_step
#print axioms AspisRefine.PinnedCertificates.ascend_step
#check @AspisRefine.PinnedCertificates.initial_trace
#print axioms AspisRefine.PinnedCertificates.initial_trace
