import CompilerRowPoseidonStmtHash29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The statement-side parent hash returns on canonical digests, with the lanes of the pure model. -/
theorem tree_parent_ok29 (platform : I1.PlatformWord64) (L R : Array U32 8#usize)
    (hR7 : (R[7]!).val < pM25) :
    ∃ D, format.pool_v1_tree_parent L R = ok D ∧
      ∀ j, j < 8 → (D[j]!).val = (parentL29 (valsOf29 L) (valsOf29 R)).getD j 0 ∧ (D[j]!).val < pM25 := by
  unfold format.pool_v1_tree_parent
  exact compress_ok29 platform L R hR7

theorem array8_eq_of_vals29 (D T : Array U32 8#usize) (h : ∀ j, j < 8 → (D[j]!).val = (T[j]!).val) : D = T := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [D.property, T.property]
  · intro j h1 h2
    have hD8 : D.val.length = 8 := D.property
    have hj : j < 8 := by omega
    have := h j hj
    have e1 : D[j]! = D.val[j] := by
      rw [Array.getElem!_Nat_eq]; exact getElem!_pos D.val j h1
    have e2 : T[j]! = T.val[j] := by
      rw [Array.getElem!_Nat_eq]; exact getElem!_pos T.val j h2
    rw [e1, e2] at this
    exact UScalar.val_eq_imp _ _ this

theorem empty_table_canon29 : ∀ k, k < 20 → ∀ j, j < 8 → ((I3.publicEmptyTable[k]!)[j]!).val < pM25 := by
  unfold I3.publicEmptyTable aspis_statement.pool_v1.pair_forest_semantic_terminal.constants.POOL_V1_PAIR_EMPTY_ROOTS_V1
  decide +kernel

theorem zero_val29 : (aspis_core.field.M31.ZERO).val = 0 := by
  unfold aspis_core.field.M31.ZERO; rfl

theorem zero8_lane29 (j : Nat) (hj : j < 8) :
    ((Array.repeat 8#usize aspis_core.field.M31.ZERO)[j]!).val = 0 := by
  rw [Array.getElem!_Nat_eq, Array.repeat_val]
  have : (List.replicate (8#usize).val aspis_core.field.M31.ZERO)[j]! = aspis_core.field.M31.ZERO := by
    have h8 : (8#usize).val = 8 := rfl
    rw [h8]
    have hj' : j < (List.replicate 8 aspis_core.field.M31.ZERO).length := by simpa using hj
    rw [getElem!_pos (List.replicate 8 aspis_core.field.M31.ZERO) j hj']
    simp only [List.getElem_replicate]
  rw [this, zero_val29]

theorem valsOf_zero29 : valsOf29 (Array.repeat 8#usize aspis_core.field.M31.ZERO) = List.replicate 8 0 := by
  unfold valsOf29
  rw [Array.repeat_val]
  have h8 : (8#usize).val = 8 := rfl
  rw [h8, List.map_replicate, zero_val29]

/-- `EmptyTableSteps28`, discharged from the pure model: the twenty parent evaluations of the empty-root table. -/
theorem empty_table_steps29 (platform : I1.PlatformWord64) : EmptyTableSteps28 := by
  have step : ∀ (L : Array U32 8#usize) (T : Array U32 8#usize), (∀ j, j < 8 → (L[j]!).val < pM25) →
      parentL29 (valsOf29 L) (valsOf29 L) = valsOf29 T →
      format.pool_v1_tree_parent L L = ok T := by
    intro L T hL he
    obtain ⟨D, hD, hv⟩ := tree_parent_ok29 platform L L (hL 7 (by decide))
    have hDT : D = T := by
      apply array8_eq_of_vals29
      intro j hj
      rw [(hv j hj).1, he, ← lane_valsOf29 T j hj]
      rfl
    rw [hD, hDT]
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD, hv⟩ := tree_parent_ok29 platform (Array.repeat 8#usize aspis_core.field.M31.ZERO)
      (Array.repeat 8#usize aspis_core.field.M31.ZERO)
      (by rw [zero8_lane29 7 (by decide)]; decide)
    have hDT : D = I3.publicEmptyTable[0]! := by
      apply array8_eq_of_vals29
      intro j hj
      rw [(hv j hj).1, valsOf_zero29, step0_eval29, ← lane_valsOf29 (I3.publicEmptyTable[0]!) j hj]
      rfl
    rw [hD, hDT]
  · intro k hk
    exact step _ _ (empty_table_canon29 k (by omega)) (empty_steps_eval29 k hk)

theorem pair_empty_roots_literal29 (platform : I1.PlatformWord64) : PairEmptyRootsLiteral28 :=
  empty_literal_of_steps28 platform (empty_table_steps29 platform)

#print axioms empty_table_steps29
#print axioms pair_empty_roots_literal29
end I2
