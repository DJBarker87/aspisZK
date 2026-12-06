import CompilerRowCarryBits30
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The statement-side trailing-ones loop of `append_one_core_v1`, against a chain `cu` of carry values: if
`cu (l+1)` is the parent of the original frontier word at level `l` and `cu l` whenever bit `l` of the leaf index is
set, the loop (started at any level with the matching carry and a frontier agreeing with the original from that level
up) stops at the stopping level of the leaf index and returns `cu` of that level as its carry. -/
theorem append_core_loop30 (platform : I1.PlatformWord64) (n : Nat) (leaf_index : U64)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (fr0 : Array (Array aspis_core.field.M31 8#usize) 20#usize) (cu : Nat → Array aspis_core.field.M31 8#usize)
    (hn : leaf_index.val = n)
    (hstep : ∀ l, l < 20 → bit30 n l = 1 → format.pool_v1_tree_parent (fr0[l]!) (cu l) = ok (cu (l + 1)))
    (l0 : Usize) (hl0 : l0.val ≤ 20) (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (carry : Array aspis_core.field.M31 8#usize)
    (hfr : ∀ j, l0.val ≤ j → j < 20 → frontier[j]! = fr0[j]!) (hcar : carry = cu l0.val) :
    ∃ fr' c' l', aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop leaf_index empty frontier carry l0
        = ok (fr', c', l') ∧ Stop30 n l0.val l'.val ∧ c' = cu l'.val := by
  unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop
  refine (fun ⟨y, hy, hpost⟩ => ⟨y.1, y.2.1, y.2.2, hy, hpost⟩) (loop_ok_inv30
    (fun p : Array (Array aspis_core.field.M31 8#usize) 20#usize × Array aspis_core.field.M31 8#usize × Usize =>
      aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body leaf_index empty p.1 p.2.1 p.2.2)
    (fun p => 20 - p.2.2.val)
    (fun p => l0.val ≤ p.2.2.val ∧ p.2.2.val ≤ 20 ∧ (∀ j, p.2.2.val ≤ j → j < 20 → p.1[j]! = fr0[j]!) ∧
      p.2.1 = cu p.2.2.val ∧ ∀ j, l0.val ≤ j → j < p.2.2.val → bit30 n j = 1)
    (fun z => Stop30 n l0.val z.2.2.val ∧ z.2.1 = cu z.2.2.val) (frontier, carry, l0)
    ⟨le_refl _, hl0, hfr, hcar, fun j h1 h2 => by dsimp only at h2; omega⟩ ?_)
  rintro ⟨fr, ca, lv⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  unfold aspis_statement.pool_v1.incremental_merkle.append_one_core_v1_loop.body
  simp only [POOL_DEPTH_val30]
  by_cases hlt : lv < 20#usize
  · have hl20 : lv.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hcast := usize_cast_u32_30 platform lv (by omega)
    have hbv : (U64.wrapping_shr leaf_index (UScalar.cast .U32 lv) &&& 1#u64).val = bit30 n lv.val := by
      rw [u64_bit_val30 _ _ (by rw [hcast]; omega), hcast, hn]
    by_cases hb1 : bit30 n lv.val = 1
    · have e1 : (U64.wrapping_shr leaf_index (UScalar.cast .U32 lv) &&& 1#u64) = 1#u64 :=
        UScalar.eq_of_val_eq (by rw [hbv, hb1]; rfl)
      simp only [e1, ↓reduceIte]
      rw [idx_ok29 fr lv (by simpa using hl20), bind_ok]
      have hfl : fr[lv.val]! = fr0[lv.val]! := h3 lv.val (le_refl _) hl20
      rw [hfl, h4, hstep lv.val hl20 hb1, bind_ok]
      rw [idx_ok29 empty lv (by simp; omega), bind_ok]
      obtain ⟨b, hb⟩ := upd_ex29 fr lv (empty[lv.val]!) (by simpa using hl20)
      rw [hb, bind_ok]
      have hs1 := usize_succ30 platform lv (by omega)
      refine ⟨_, rfl, ?_⟩
      show (l0.val ≤ (Usize.wrapping_add lv 1#usize).val ∧ (Usize.wrapping_add lv 1#usize).val ≤ 20 ∧
        (∀ j, (Usize.wrapping_add lv 1#usize).val ≤ j → j < 20 → b[j]! = fr0[j]!) ∧
        cu (lv.val + 1) = cu (Usize.wrapping_add lv 1#usize).val ∧
        ∀ j, l0.val ≤ j → j < (Usize.wrapping_add lv 1#usize).val → bit30 n j = 1) ∧
        20 - (Usize.wrapping_add lv 1#usize).val < 20 - lv.val
      rw [hs1]
      refine ⟨⟨by omega, by omega, fun j hj1 hj2 => ?_, rfl, fun j hj1 hj2 => ?_⟩, by omega⟩
      · rw [upd_val25 fr b lv _ hb j, if_neg (by omega)]
        exact h3 j (by omega) hj2
      · by_cases hjl : j = lv.val
        · subst hjl; exact hb1
        · exact h5 j hj1 (by omega)
    · have e0 : ¬ ((U64.wrapping_shr leaf_index (UScalar.cast .U32 lv) &&& 1#u64) = 1#u64) := by
        intro e
        have := congrArg UScalar.val e
        rw [hbv] at this
        exact hb1 this
      simp only [e0, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      show Stop30 n l0.val lv.val ∧ ca = cu lv.val
      exact ⟨stop_cons30 n l0.val lv.val h1 h2 h5 hl20 hb1, h4⟩
  · have hl20 : ¬ lv.val < 20 := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    show Stop30 n l0.val lv.val ∧ ca = cu lv.val
    exact ⟨⟨h1, h2, h5, Or.inl (by omega)⟩, h4⟩

#print axioms append_core_loop30
end I2
