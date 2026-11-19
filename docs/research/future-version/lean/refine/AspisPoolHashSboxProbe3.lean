import AspisPoolHashLoopRewrite3
/-! One external S-box loop is composed from sixteen named scalar-body certificates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
abbrev probe_constants3 := (Array.make (index3 16 (by decide)) [modWord3 1988864850,modWord3 1893772157,modWord3 1025928330,modWord3 1839472709,modWord3 1611656994,modWord3 1104858731,modWord3 1694088660,modWord3 1564660990,modWord3 1991332205,modWord3 1875486487,modWord3 1890340790,modWord3 1658614,modWord3 582370530,modWord3 528029397,modWord3 1196956642,modWord3 655401251])
abbrev probe_progress_0_3 := (Array.make (index3 16 (by decide)) [modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_1_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_2_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_3_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_4_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_5_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_6_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 1140404240,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_7_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 44441611,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_8_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 1095962629,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_9_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1095962629,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_10_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 1140404240,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_11_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 44441611,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_12_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 1640914777,modWord3 44441611,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_13_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 1640914777,modWord3 1008203663,modWord3 44441611,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_14_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 1640914777,modWord3 1008203663,modWord3 528313886,modWord3 133324833,modWord3 88883222])
abbrev probe_progress_15_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 1640914777,modWord3 1008203663,modWord3 528313886,modWord3 409763953,modWord3 88883222])
abbrev probe_progress_16_3 := (Array.make (index3 16 (by decide)) [modWord3 736660429,modWord3 1074178728,modWord3 1451789699,modWord3 939883807,modWord3 692585440,modWord3 1640685314,modWord3 899947175,modWord3 1969658055,modWord3 275460380,modWord3 1544665175,modWord3 2095855039,modWord3 1640914777,modWord3 1008203663,modWord3 528313886,modWord3 409763953,modWord3 1635569433])
theorem sbox_probe_body_0_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ probe_progress_0_3 =
      .ok (.cont (⟨(index3 1 (by decide)),(index3 16 (by decide))⟩,probe_progress_1_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_0_3 (index3 0 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_0_3
theorem sbox_probe_body_1_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 1 (by decide)),(index3 16 (by decide))⟩ probe_progress_1_3 =
      .ok (.cont (⟨(index3 2 (by decide)),(index3 16 (by decide))⟩,probe_progress_2_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_1_3 (index3 1 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_1_3
theorem sbox_probe_body_2_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 2 (by decide)),(index3 16 (by decide))⟩ probe_progress_2_3 =
      .ok (.cont (⟨(index3 3 (by decide)),(index3 16 (by decide))⟩,probe_progress_3_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_2_3 (index3 2 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_2_3
theorem sbox_probe_body_3_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 3 (by decide)),(index3 16 (by decide))⟩ probe_progress_3_3 =
      .ok (.cont (⟨(index3 4 (by decide)),(index3 16 (by decide))⟩,probe_progress_4_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_3_3 (index3 3 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_3_3
theorem sbox_probe_body_4_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 4 (by decide)),(index3 16 (by decide))⟩ probe_progress_4_3 =
      .ok (.cont (⟨(index3 5 (by decide)),(index3 16 (by decide))⟩,probe_progress_5_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_4_3 (index3 4 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_4_3
theorem sbox_probe_body_5_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 5 (by decide)),(index3 16 (by decide))⟩ probe_progress_5_3 =
      .ok (.cont (⟨(index3 6 (by decide)),(index3 16 (by decide))⟩,probe_progress_6_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_5_3 (index3 5 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_5_3
theorem sbox_probe_body_6_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 6 (by decide)),(index3 16 (by decide))⟩ probe_progress_6_3 =
      .ok (.cont (⟨(index3 7 (by decide)),(index3 16 (by decide))⟩,probe_progress_7_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_6_3 (index3 6 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_6_3
theorem sbox_probe_body_7_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 7 (by decide)),(index3 16 (by decide))⟩ probe_progress_7_3 =
      .ok (.cont (⟨(index3 8 (by decide)),(index3 16 (by decide))⟩,probe_progress_8_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_7_3 (index3 7 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_7_3
theorem sbox_probe_body_8_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 8 (by decide)),(index3 16 (by decide))⟩ probe_progress_8_3 =
      .ok (.cont (⟨(index3 9 (by decide)),(index3 16 (by decide))⟩,probe_progress_9_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_8_3 (index3 8 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_8_3
theorem sbox_probe_body_9_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 9 (by decide)),(index3 16 (by decide))⟩ probe_progress_9_3 =
      .ok (.cont (⟨(index3 10 (by decide)),(index3 16 (by decide))⟩,probe_progress_10_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_9_3 (index3 9 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_9_3
theorem sbox_probe_body_10_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 10 (by decide)),(index3 16 (by decide))⟩ probe_progress_10_3 =
      .ok (.cont (⟨(index3 11 (by decide)),(index3 16 (by decide))⟩,probe_progress_11_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_10_3 (index3 10 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_10_3
theorem sbox_probe_body_11_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 11 (by decide)),(index3 16 (by decide))⟩ probe_progress_11_3 =
      .ok (.cont (⟨(index3 12 (by decide)),(index3 16 (by decide))⟩,probe_progress_12_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_11_3 (index3 11 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_11_3
theorem sbox_probe_body_12_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 12 (by decide)),(index3 16 (by decide))⟩ probe_progress_12_3 =
      .ok (.cont (⟨(index3 13 (by decide)),(index3 16 (by decide))⟩,probe_progress_13_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_12_3 (index3 12 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_12_3
theorem sbox_probe_body_13_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 13 (by decide)),(index3 16 (by decide))⟩ probe_progress_13_3 =
      .ok (.cont (⟨(index3 14 (by decide)),(index3 16 (by decide))⟩,probe_progress_14_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_13_3 (index3 13 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_13_3
theorem sbox_probe_body_14_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 14 (by decide)),(index3 16 (by decide))⟩ probe_progress_14_3 =
      .ok (.cont (⟨(index3 15 (by decide)),(index3 16 (by decide))⟩,probe_progress_15_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_14_3 (index3 14 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_14_3
theorem sbox_probe_body_15_3 :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body probe_constants3 ⟨(index3 15 (by decide)),(index3 16 (by decide))⟩ probe_progress_15_3 =
      .ok (.cont (⟨(index3 16 (by decide)),(index3 16 (by decide))⟩,probe_progress_16_3)) := by
  convert sbox_body3 probe_constants3 probe_progress_15_3 (index3 15 (by decide)) (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms sbox_probe_body_15_3
theorem sbox_loop_probe3 : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
    ⟨(index3 0 (by decide)),(index3 16 (by decide))⟩ probe_progress_0_3 probe_constants3 = .ok probe_progress_16_3 := by
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_0_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_1_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_2_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_3_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_4_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_5_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_6_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_7_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_8_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_9_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_10_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_11_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_12_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_13_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_14_3]
  rw [sbox_continue3 _ _ _ _ _ sbox_probe_body_15_3]
  exact sbox_finished3 _ _
#print axioms sbox_loop_probe3
end AspisRefine.PoolHash3
end
