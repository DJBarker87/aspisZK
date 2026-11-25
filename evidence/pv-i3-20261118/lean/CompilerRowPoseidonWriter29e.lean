import CompilerRowPoseidonWriter29d
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem extLin_modcongr29 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j % pM25 = t j % pM25) (i : Nat) (hi : i < 16) :
    extLin25 s i = extLin25 t i := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  have h8 := h 8 (by omega)
  have h9 := h 9 (by omega)
  have h10 := h 10 (by omega)
  have h11 := h 11 (by omega)
  have h12 := h 12 (by omega)
  have h13 := h 13 (by omega)
  have h14 := h 14 (by omega)
  have h15 := h 15 (by omega)
  simp only [pM25_eq29] at *
  interval_cases i <;>
    simp only [extLin25, extS25, extG25, mat4Nat25, pM25_eq29] <;> norm_num <;> omega

theorem permModel_modcongr29 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j % pM25 = t j % pM25) (j : Nat)
    (hj : j < 16) : permModel29 s j = permModel29 t j := by
  unfold permModel29
  apply iterR_congr29 _ _ _ 18 4 j hj
  intro k hk
  apply iterR_congr29 _ _ _ 4 14 k hk
  intro l hl
  apply iterR_congr29 _ _ _ 0 4 l hl
  intro m hm
  exact extLin_modcongr29 _ _ h m hm

/-- VALUE REFINEMENT of the writer-side node digest: on canonical digests it returns the lanes of the same pure
model the statement-side parent hash computes. -/
theorem node_digest_r_val29 (platform : I1.PlatformWord64) (L R D : Array U32 8#usize)
    (hR7 : (R[7]!).val < pM25)
    (h : aspis_statement.pool_v1.pair_forest_copy_builder.node_digest_r L R = ok D) :
    ∀ j, j < 8 → (D[j]!).val = (parentL29 (valsOf29 L) (valsOf29 R)).getD j 0 ∧ (D[j]!).val < pM25 := by
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.node_digest_r at h
  obtain ⟨pre, hpre, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨ab, hab, h⟩ := I1.bind_returns _ _ _ h
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.block_digest_r at h
  obtain ⟨rounds, hperm, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a1, ha1, h⟩ := I1.bind_returns _ _ _ h
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.perm at hperm
  have pm := perm_rounds_model29 platform pre ab rounds hperm 10 (by omega)
  have r10 : a1 = rounds[10]! := index_read _ _ _ ha1
  have dg := digest8_val29 a1 D h
  have np := node_pre_val29 platform R pre hR7 hpre
  have na := node_absorb_val29 platform L ab hab
  have hS0 : ∀ k, k < 16 → absIn25 (st25 pre) (st25 ab) k % pM25 =
      lane29 (parentIn29 (valsOf29 L) (valsOf29 R)) k % pM25 := by
    intro k hk
    unfold absIn25 st25
    by_cases h8 : k < 8
    · rw [if_pos h8, lane_parentIn_lo29 L R k h8, np.1 k h8, na.1 k h8]
      simp only [Nat.zero_add, Nat.mod_mod]
    · rw [if_neg h8]
      by_cases h15 : k < 15
      · rw [lane_parentIn_mid29 L R k (by omega) h15]
        have e := np.2.1 (k - 8) (by omega)
        rw [show 8 + (k - 8) = k by omega] at e
        rw [e]
      · have hk15 : k = 15 := by omega
        subst hk15
        rw [lane_parentIn_hi29, np.2.2]
  intro j hj
  have hj16 : j < 16 := by omega
  have e1 : (D[j]!).val = iterR29 (extLin25 (absIn25 (st25 pre) (st25 ab))) 0 22 j := by
    rw [dg j hj, r10]
    exact pm j hj16
  have e2 : iterR29 (extLin25 (absIn25 (st25 pre) (st25 ab))) 0 22 j =
      permModel29 (absIn25 (st25 pre) (st25 ab)) j := (permModel_eq_iter29 _ j hj16).symm
  have e3 : permModel29 (absIn25 (st25 pre) (st25 ab)) j =
      permModel29 (lane29 (parentIn29 (valsOf29 L) (valsOf29 R))) j := permModel_modcongr29 _ _ hS0 j hj16
  have e4 : (parentL29 (valsOf29 L) (valsOf29 R)).getD j 0 =
      permModel29 (lane29 (parentIn29 (valsOf29 L) (valsOf29 R))) j := by
    rw [← lane_perm29 _ j hj16]
    unfold parentL29 lane29
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hj]
  have hv : (D[j]!).val = (parentL29 (valsOf29 L) (valsOf29 R)).getD j 0 := by
    rw [e1, e2, e3, e4]
  refine ⟨hv, ?_⟩
  rw [e1]
  exact iterR_lt29 _ _ _ (by omega) j hj16

/-- Writer and statement agree on the same inputs: a successful writer node digest equals the statement-side
parent hash of the same two canonical digests. -/
theorem writer_stmt_agree29 (platform : I1.PlatformWord64) (L R D1 D2 : Array U32 8#usize)
    (hR7 : (R[7]!).val < pM25)
    (h1 : aspis_statement.pool_v1.pair_forest_copy_builder.node_digest_r L R = ok D1)
    (h2 : format.pool_v1_tree_parent L R = ok D2) : D1 = D2 := by
  have v1 := node_digest_r_val29 platform L R D1 hR7 h1
  obtain ⟨D, hD, hv⟩ := tree_parent_ok29 platform L R hR7
  have e : D = D2 := Result.ok_injective (hD.symm.trans h2)
  subst e
  apply array8_eq_of_vals29
  intro j hj
  rw [(v1 j hj).1, (hv j hj).1]

#print axioms node_digest_r_val29
#print axioms writer_stmt_agree29
end I2
