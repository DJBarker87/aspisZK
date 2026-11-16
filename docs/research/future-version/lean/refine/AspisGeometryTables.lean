import AspisGeometryTableA7
import AspisGeometryTableB7

-- Structural comparison of a 512-cons literal table; field cells use certificates.
set_option maxRecDepth 4096
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase AspisCircleGroupOrder AspisV5FriBitReverse

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_0 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      ([]) ++ geometryABlock0 ++ (geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_0 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[0 + j.val]? =
      some (geometryABlock0[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_0]
  exact geometry_block_lookup ([]) geometryABlock0 (geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_1 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0) ++ geometryABlock1 ++ (geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_1 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[64 + j.val]? =
      some (geometryABlock1[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_1]
  exact geometry_block_lookup (geometryABlock0) geometryABlock1 (geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_2 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1) ++ geometryABlock2 ++ (geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_2 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[128 + j.val]? =
      some (geometryABlock2[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_2]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1) geometryABlock2 (geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_3 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2) ++ geometryABlock3 ++ (geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_3 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[192 + j.val]? =
      some (geometryABlock3[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_3]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2) geometryABlock3 (geometryABlock4 ++ geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_4 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3) ++ geometryABlock4 ++ (geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_4 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[256 + j.val]? =
      some (geometryABlock4[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_4]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3) geometryABlock4 (geometryABlock5 ++ geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_5 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4) ++ geometryABlock5 ++ (geometryABlock6 ++ geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_5 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[320 + j.val]? =
      some (geometryABlock5[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_5]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4) geometryABlock5 (geometryABlock6 ++ geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_6 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5) ++ geometryABlock6 ++ (geometryABlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_6 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[384 + j.val]? =
      some (geometryABlock6[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_6]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5) geometryABlock6 (geometryABlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_A_shape_7 :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val =
      (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6) ++ geometryABlock7 ++ ([]) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_A geometryABlock0 geometryABlock1 geometryABlock2 geometryABlock3 geometryABlock4 geometryABlock5 geometryABlock6 geometryABlock7
  rfl

theorem geometry_A_lookup_7 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_A.val[448 + j.val]? =
      some (geometryABlock7[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_A_shape_7]
  exact geometry_block_lookup (geometryABlock0 ++ geometryABlock1 ++ geometryABlock2 ++ geometryABlock3 ++ geometryABlock4 ++ geometryABlock5 ++ geometryABlock6) geometryABlock7 ([]) j.val j.isLt

theorem geometry_table_A_refines (i : Usize) (hi : i.val < 512) :
    ∃ raw, Array.index_usize aspis_r1_cost_probe.fast_domain.TABLE_A i = Result.ok raw ∧
      CanonCM31 (geometryRawCM raw) ∧
      absCM31 (geometryRawCM raw) = circleCM (g ^ (1024 + 2097152 * (reverseBits 9 i.val : Int))) := by
  let j : Fin 64 := ⟨i.val % 64, by omega⟩
  have hb : i.val / 64 < 8 := by omega
  interval_cases hq : i.val / 64
  · have he : i.val = 0 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock0[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_0]
    · rw [he]
      exact geometryABlock0_certificate j
  · have he : i.val = 64 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock1[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_1]
    · rw [he]
      exact geometryABlock1_certificate j
  · have he : i.val = 128 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock2[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_2]
    · rw [he]
      exact geometryABlock2_certificate j
  · have he : i.val = 192 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock3[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_3]
    · rw [he]
      exact geometryABlock3_certificate j
  · have he : i.val = 256 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock4[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_4]
    · rw [he]
      exact geometryABlock4_certificate j
  · have he : i.val = 320 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock5[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_5]
    · rw [he]
      exact geometryABlock5_certificate j
  · have he : i.val = 384 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock6[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_6]
    · rw [he]
      exact geometryABlock6_certificate j
  · have he : i.val = 448 + j.val := by dsimp [j]; omega
    refine ⟨geometryABlock7[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_A_lookup_7]
    · rw [he]
      exact geometryABlock7_certificate j

#print axioms geometry_table_A_refines
#print axioms geometry_A_shape_0
#print axioms geometry_A_lookup_0
#print axioms geometry_A_shape_1
#print axioms geometry_A_lookup_1
#print axioms geometry_A_shape_2
#print axioms geometry_A_lookup_2
#print axioms geometry_A_shape_3
#print axioms geometry_A_lookup_3
#print axioms geometry_A_shape_4
#print axioms geometry_A_lookup_4
#print axioms geometry_A_shape_5
#print axioms geometry_A_lookup_5
#print axioms geometry_A_shape_6
#print axioms geometry_A_lookup_6
#print axioms geometry_A_shape_7
#print axioms geometry_A_lookup_7
/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_0 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      ([]) ++ geometryBBlock0 ++ (geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_0 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[0 + j.val]? =
      some (geometryBBlock0[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_0]
  exact geometry_block_lookup ([]) geometryBBlock0 (geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_1 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0) ++ geometryBBlock1 ++ (geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_1 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[64 + j.val]? =
      some (geometryBBlock1[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_1]
  exact geometry_block_lookup (geometryBBlock0) geometryBBlock1 (geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_2 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1) ++ geometryBBlock2 ++ (geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_2 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[128 + j.val]? =
      some (geometryBBlock2[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_2]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1) geometryBBlock2 (geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_3 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2) ++ geometryBBlock3 ++ (geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_3 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[192 + j.val]? =
      some (geometryBBlock3[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_3]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2) geometryBBlock3 (geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_4 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3) ++ geometryBBlock4 ++ (geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_4 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[256 + j.val]? =
      some (geometryBBlock4[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_4]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3) geometryBBlock4 (geometryBBlock5 ++ geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_5 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4) ++ geometryBBlock5 ++ (geometryBBlock6 ++ geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_5 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[320 + j.val]? =
      some (geometryBBlock5[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_5]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4) geometryBBlock5 (geometryBBlock6 ++ geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_6 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5) ++ geometryBBlock6 ++ (geometryBBlock7) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_6 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[384 + j.val]? =
      some (geometryBBlock6[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_6]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5) geometryBBlock6 (geometryBBlock7) j.val j.isLt

/-- Syntactic table layout only: no field/exponentiation reduction. -/
theorem geometry_B_shape_7 :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val =
      (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6) ++ geometryBBlock7 ++ ([]) := by
  unfold aspis_r1_cost_probe.fast_domain.TABLE_B geometryBBlock0 geometryBBlock1 geometryBBlock2 geometryBBlock3 geometryBBlock4 geometryBBlock5 geometryBBlock6 geometryBBlock7
  rfl

theorem geometry_B_lookup_7 (j : Fin 64) :
    aspis_r1_cost_probe.fast_domain.TABLE_B.val[448 + j.val]? =
      some (geometryBBlock7[j.val]' (by change j.val < 64; exact j.isLt)) := by
  rw [geometry_B_shape_7]
  exact geometry_block_lookup (geometryBBlock0 ++ geometryBBlock1 ++ geometryBBlock2 ++ geometryBBlock3 ++ geometryBBlock4 ++ geometryBBlock5 ++ geometryBBlock6) geometryBBlock7 ([]) j.val j.isLt

theorem geometry_table_B_refines (i : Usize) (hi : i.val < 512) :
    ∃ raw, Array.index_usize aspis_r1_cost_probe.fast_domain.TABLE_B i = Result.ok raw ∧
      CanonCM31 (geometryRawCM raw) ∧
      absCM31 (geometryRawCM raw) = circleCM (g ^ (0 + 4096 * (reverseBits 9 i.val : Int))) := by
  let j : Fin 64 := ⟨i.val % 64, by omega⟩
  have hb : i.val / 64 < 8 := by omega
  interval_cases hq : i.val / 64
  · have he : i.val = 0 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock0[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_0]
    · rw [he]
      exact geometryBBlock0_certificate j
  · have he : i.val = 64 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock1[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_1]
    · rw [he]
      exact geometryBBlock1_certificate j
  · have he : i.val = 128 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock2[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_2]
    · rw [he]
      exact geometryBBlock2_certificate j
  · have he : i.val = 192 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock3[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_3]
    · rw [he]
      exact geometryBBlock3_certificate j
  · have he : i.val = 256 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock4[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_4]
    · rw [he]
      exact geometryBBlock4_certificate j
  · have he : i.val = 320 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock5[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_5]
    · rw [he]
      exact geometryBBlock5_certificate j
  · have he : i.val = 384 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock6[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_6]
    · rw [he]
      exact geometryBBlock6_certificate j
  · have he : i.val = 448 + j.val := by dsimp [j]; omega
    refine ⟨geometryBBlock7[j.val], ?_, ?_⟩
    · simp only [Array.index_usize, Array.getElem?_Usize_eq, he, geometry_B_lookup_7]
    · rw [he]
      exact geometryBBlock7_certificate j

#print axioms geometry_table_B_refines
#print axioms geometry_B_shape_0
#print axioms geometry_B_lookup_0
#print axioms geometry_B_shape_1
#print axioms geometry_B_lookup_1
#print axioms geometry_B_shape_2
#print axioms geometry_B_lookup_2
#print axioms geometry_B_shape_3
#print axioms geometry_B_lookup_3
#print axioms geometry_B_shape_4
#print axioms geometry_B_lookup_4
#print axioms geometry_B_shape_5
#print axioms geometry_B_lookup_5
#print axioms geometry_B_shape_6
#print axioms geometry_B_lookup_6
#print axioms geometry_B_shape_7
#print axioms geometry_B_lookup_7
end AspisRefine
