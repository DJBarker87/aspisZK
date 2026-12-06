import AspisGeometryCircle

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

theorem geometry_power_0 : circleCM (g ^ (1 : Int)) = (⟨2,1268011823⟩ : CM31Exact) := by
  simpa only [zpow_one] using circleCM_generator

theorem geometry_power_1 : circleCM (g ^ (2 : Int)) = (⟨7,777079998⟩ : CM31Exact) := by
  change circleCM (g ^ ((1 : Int) + 1)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_0 geometry_power_0
  decide

theorem geometry_power_2 : circleCM (g ^ (4 : Int)) = (⟨97,141701737⟩ : CM31Exact) := by
  change circleCM (g ^ ((2 : Int) + 2)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_1 geometry_power_1
  decide

theorem geometry_power_3 : circleCM (g ^ (8 : Int)) = (⟨18817,1720333214⟩ : CM31Exact) := by
  change circleCM (g ^ ((4 : Int) + 4)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_2 geometry_power_2
  decide

theorem geometry_power_4 : circleCM (g ^ (16 : Int)) = (⟨708158977,683185920⟩ : CM31Exact) := by
  change circleCM (g ^ ((8 : Int) + 8)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_3 geometry_power_3
  decide

theorem geometry_power_5 : circleCM (g ^ (32 : Int)) = (⟨334835419,1444967316⟩ : CM31Exact) := by
  change circleCM (g ^ ((16 : Int) + 16)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_4 geometry_power_4
  decide

theorem geometry_power_6 : circleCM (g ^ (64 : Int)) = (⟨2042371533,1362265296⟩ : CM31Exact) := by
  change circleCM (g ^ ((32 : Int) + 32)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_5 geometry_power_5
  decide

theorem geometry_power_7 : circleCM (g ^ (128 : Int)) = (⟨212706801,1223819887⟩ : CM31Exact) := by
  change circleCM (g ^ ((64 : Int) + 64)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_6 geometry_power_6
  decide

theorem geometry_power_8 : circleCM (g ^ (256 : Int)) = (⟨421007138,256177860⟩ : CM31Exact) := by
  change circleCM (g ^ ((128 : Int) + 128)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_7 geometry_power_7
  decide

theorem geometry_power_9 : circleCM (g ^ (512 : Int)) = (⟨6346213,905523693⟩ : CM31Exact) := by
  change circleCM (g ^ ((256 : Int) + 256)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_8 geometry_power_8
  decide

theorem geometry_power_10 : circleCM (g ^ (1024 : Int)) = (⟨1022251061,788094511⟩ : CM31Exact) := by
  change circleCM (g ^ ((512 : Int) + 512)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_9 geometry_power_9
  decide

theorem geometry_power_11 : circleCM (g ^ (2048 : Int)) = (⟨1633461177,574296567⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 1024)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_10 geometry_power_10
  decide

theorem geometry_power_12 : circleCM (g ^ (4096 : Int)) = (⟨595037635,2111542451⟩ : CM31Exact) := by
  change circleCM (g ^ ((2048 : Int) + 2048)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_11 geometry_power_11
  decide

theorem geometry_power_13 : circleCM (g ^ (8192 : Int)) = (⟨1799120754,343598868⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 4096)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_12 geometry_power_12
  decide

theorem geometry_power_14 : circleCM (g ^ (16384 : Int)) = (⟨438833264,1327019128⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 8192)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_13 geometry_power_13
  decide

theorem geometry_power_15 : circleCM (g ^ (32768 : Int)) = (⟨1389168750,838891026⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 16384)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_14 geometry_power_14
  decide

theorem geometry_power_16 : circleCM (g ^ (65536 : Int)) = (⟨1543902459,1632329423⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_15 geometry_power_15
  decide

theorem geometry_power_17 : circleCM (g ^ (131072 : Int)) = (⟨1330239767,1446369578⟩ : CM31Exact) := by
  change circleCM (g ^ ((65536 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_16 geometry_power_16
  decide

theorem geometry_power_18 : circleCM (g ^ (262144 : Int)) = (⟨1420207432,2023238517⟩ : CM31Exact) := by
  change circleCM (g ^ ((131072 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_17 geometry_power_17
  decide

theorem geometry_power_19 : circleCM (g ^ (524288 : Int)) = (⟨2015554631,1088093947⟩ : CM31Exact) := by
  change circleCM (g ^ ((262144 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_18 geometry_power_18
  decide

theorem geometry_power_20 : circleCM (g ^ (1048576 : Int)) = (⟨996212859,1140996376⟩ : CM31Exact) := by
  change circleCM (g ^ ((524288 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_19 geometry_power_19
  decide

theorem geometry_power_21 : circleCM (g ^ (2097152 : Int)) = (⟨1434706457,1835793811⟩ : CM31Exact) := by
  change circleCM (g ^ ((1048576 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_20 geometry_power_20
  decide

theorem geometry_power_22 : circleCM (g ^ (4194304 : Int)) = (⟨13610297,1064696601⟩ : CM31Exact) := by
  change circleCM (g ^ ((2097152 : Int) + 2097152)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_21 geometry_power_21
  decide

theorem geometry_power_23 : circleCM (g ^ (8388608 : Int)) = (⟨785043271,1260750973⟩ : CM31Exact) := by
  change circleCM (g ^ ((4194304 : Int) + 4194304)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_22 geometry_power_22
  decide

theorem geometry_power_24 : circleCM (g ^ (16777216 : Int)) = (⟨838195206,1774253895⟩ : CM31Exact) := by
  change circleCM (g ^ ((8388608 : Int) + 8388608)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_23 geometry_power_23
  decide

theorem geometry_power_25 : circleCM (g ^ (33554432 : Int)) = (⟨579625837,1690787918⟩ : CM31Exact) := by
  change circleCM (g ^ ((16777216 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_24 geometry_power_24
  decide

theorem geometry_power_26 : circleCM (g ^ (67108864 : Int)) = (⟨1179735656,1241207368⟩ : CM31Exact) := by
  change circleCM (g ^ ((33554432 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_25 geometry_power_25
  decide

theorem geometry_power_27 : circleCM (g ^ (134217728 : Int)) = (⟨590768354,978592373⟩ : CM31Exact) := by
  change circleCM (g ^ ((67108864 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_26 geometry_power_26
  decide

theorem geometry_power_28 : circleCM (g ^ (268435456 : Int)) = (⟨32768,2147450879⟩ : CM31Exact) := by
  change circleCM (g ^ ((134217728 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_27 geometry_power_27
  decide

theorem geometry_power_29 : circleCM (g ^ (536870912 : Int)) = (⟨0,2147483646⟩ : CM31Exact) := by
  change circleCM (g ^ ((268435456 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_28 geometry_power_28
  decide

theorem geometry_power_30 : circleCM (g ^ (1073741824 : Int)) = (⟨2147483646,0⟩ : CM31Exact) := by
  change circleCM (g ^ ((536870912 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_power_29 geometry_power_29
  decide

#print axioms geometry_power_0
#print axioms geometry_power_1
#print axioms geometry_power_2
#print axioms geometry_power_3
#print axioms geometry_power_4
#print axioms geometry_power_5
#print axioms geometry_power_6
#print axioms geometry_power_7
#print axioms geometry_power_8
#print axioms geometry_power_9
#print axioms geometry_power_10
#print axioms geometry_power_11
#print axioms geometry_power_12
#print axioms geometry_power_13
#print axioms geometry_power_14
#print axioms geometry_power_15
#print axioms geometry_power_16
#print axioms geometry_power_17
#print axioms geometry_power_18
#print axioms geometry_power_19
#print axioms geometry_power_20
#print axioms geometry_power_21
#print axioms geometry_power_22
#print axioms geometry_power_23
#print axioms geometry_power_24
#print axioms geometry_power_25
#print axioms geometry_power_26
#print axioms geometry_power_27
#print axioms geometry_power_28
#print axioms geometry_power_29
#print axioms geometry_power_30
end AspisRefine
