import CompilerRowPoseidonEntry25
import CompilerRowMaskFrame24
import ForestRelFreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The compiler's semantic (merged) c1 bank equals the registry bank view `bankWord9` on EVERY row:
`merge_copy` reads the late bank exactly on rows 544..863, which is `intendedLate`. -/
theorem semantic_cell_eq_bank25 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hs : CompilationStorage c) :
    ∀ i, i < 16 → ∀ r, r < 1024 →
      ((c.semantic_c1.c1[i]!).val[r]!) = bankWord9 c i r := by
  obtain ⟨w, p, sb0, mb0, base, ⟨pt, st, lt, m, limit, hparts, hi, hloop, hcheck, hmerge, hst, hl, hm⟩,
    hbase, hws, hwm⟩ := hs
  intro i hi16 r hr2
  by_cases hr864 : 864 ≤ r
  · exact semantic_cell_eq_bank23 platform c
      ⟨w, p, sb0, mb0, base, ⟨pt, st, lt, m, limit, hparts, hi, hloop, hcheck, hmerge, hst, hl, hm⟩,
        hbase, hws, hwm⟩ i hi16 r hr864 hr2
  · -- Rows before the value auxiliary block are untouched by both emitted partial writers.
    have hb1008 : base = 1008#usize := partial_base_valueS7 platform base hbase
    subst hb1008
    have prot := PartialWriterCellsS7Core.before_aux_protected i r (by omega)
    have rs := PartialWriterCellsS7Core.protected_read platform sb0 _ hws i r prot
    have rm := PartialWriterCellsS7Core.protected_read platform mb0 _ hwm i r prot
    have e1 := columns_read m _ hm i hi16 r hr2
    have e2 := merge_copy_read23 platform st lt m hmerge (i * 1024 + r) (by omega)
    by_cases hin : 544 ≤ r ∧ r < 864
    · have hin' : 544 ≤ (i * 1024 + r) % 1024 ∧ (i * 1024 + r) % 1024 < 864 := by omega
      rw [if_pos hin'] at e2
      have e3 := columns_read lt _ hl i hi16 r hr2
      have hk : intendedLate r = true := by unfold intendedLate; simp; omega
      unfold bankWord9 registryBankKind
      rw [hk]
      simp only [↓reduceIte, bankByKind]
      rw [rm, e1, e2, e3]
    · have hin' : ¬ (544 ≤ (i * 1024 + r) % 1024 ∧ (i * 1024 + r) % 1024 < 864) := by omega
      rw [if_neg hin'] at e2
      have e3 := columns_read st _ hst i hi16 r hr2
      have hk : intendedLate r = false := by unfold intendedLate; simp; omega
      unfold bankWord9 registryBankKind
      rw [hk]
      simp only [Bool.false_eq_true, ↓reduceIte, bankByKind]
      rw [rs, rm, e1, e2, e3]

/-- Cells of the Poseidon blocks that the hiding layout leaves relation-used: local rows 0 to 12. -/
def UsedPoseidonCell25 (i r : Nat) : Prop := i < 16 ∧ r < 912 ∧ r % 16 ≤ 12

open aspis_statement.pool_v1 in
theorem poseidon_not_elig25 (platform : I1.PlatformWord64) (r c : Usize) (hr : r.val < 912)
    (hl : r.val % 16 ≤ 12)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 r c = ok true) : False := by
  replace h := ForestRelFreeS7Core.old_of_new _ _ h
  unfold ForestRelFreeS7Core.oldBody at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have hbt : b = true := by
    unfold pair_forest_hiding.forest_poseidon_row at hb
    have hm := wrap_mul_small platform pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
      pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
      (by simp [pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
        pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS])
    have hv : (Usize.wrapping_mul pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1
        pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 912 := by
      rw [hm]; simp [pair_forest_hiding.POOL_V1_PAIR_FOREST_POSEIDON_BLOCKS_V1,
        pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
    simp only [lift, bind_ok] at hb
    have e := Result.ok_injective hb
    rw [← e]
    simp only [decide_eq_true_eq, UScalar.lt_equiv, hv]
    omega
  subst hbt
  simp only [↓reduceIte] at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  have br : (pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS).val = 16 := by
    simp [pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS]
  have vi := urem_val25 r pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS i (by rw [br]; omega) hi
  rw [br] at vi
  have e := Result.ok_injective h
  simp [UScalar.le_equiv, pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1] at e
  omega

end I2
