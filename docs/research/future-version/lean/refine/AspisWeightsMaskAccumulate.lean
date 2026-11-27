import AspisWeightsMaskSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
attribute [local irreducible] absQM31 CanonQM31
noncomputable section

/-- One group adds to exactly its selected mask columns, with the cursor suffix explicit. -/
theorem weights_mask_bit_loop_refines
    (groups : Array aspis_core.field.QM31 12#usize)
    (hg : ∀ g, CanonQM31 (arrayAt groups g)) (g : Usize) (hgb : g.val < 12)
    (n : Nat) (i : Usize) (hi : i.val+n = 16)
    (m : Array aspis_core.field.QM31 16#usize) (hm : ∀ s, CanonQM31 (arrayAt m s)) :
    ∃ out, weights.Weights.inactive_tensor_loop0_loop0
        {start := i, «end» := 16#usize} groups m g = .ok out ∧
      (∀ s, CanonQM31 (arrayAt out s)) ∧
      ∀ s : Fin 16, absQM31 (arrayAt out s) = absQM31 (arrayAt m s) +
        if i.val ≤ s.val ∧ (AspisWeightsInactive.masks ⟨g.val,hgb⟩).testBit s.val = true
        then absQM31 (arrayAt groups ⟨g.val,hgb⟩) else 0 := by
  induction n generalizing i m with
  | zero =>
    refine ⟨m,?_,hm,?_⟩
    · have hn := usize_range_next_ge i 16#usize (by scalar_tac)
      unfold weights.Weights.inactive_tensor_loop0_loop0
      rw [loop]
      simp [weights.Weights.inactive_tensor_loop0_loop0.body,hn,uncurry]
    · intro s
      have h : ¬ i.val ≤ s.val := by have := s.isLt; omega
      simp [h]
  | succ n ih =>
    have hil : i.val < 16 := by omega
    have hn := weights_range_next i 16#usize (by scalar_tac) (by scalar_tac)
    have hin := pairing_count_increment i (by omega)
    have ht := weights_mask_test (⟨g.val,hgb⟩ : Fin 12) i hil
    simp only [weightsMaskTest] at ht
    by_cases hb : (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit i.val = true
    · obtain ⟨v,hv,cv,ev⟩ := qm31_add_refines (arrayAt m ⟨i.val,hil⟩)
        (arrayAt groups (⟨g.val,hgb⟩ : Fin 12)) (hm _) (hg _)
      let m1 := Aeneas.Std.Array.set m i v
      have cm1 : ∀ s, CanonQM31 (arrayAt m1 s) := by
        intro s
        dsimp [m1]
        rw [arrayAt_set]
        split
        · exact cv
        · exact hm s
      obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) m1 cm1
      refine ⟨out,?_,cout,?_⟩
      · have body : weights.Weights.inactive_tensor_loop0_loop0.body groups g
            {start := i, «end» := 16#usize} m =
            .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 16#usize},m1)) := by
          simp only [weights.Weights.inactive_tensor_loop0_loop0.body,hn,bind_ok,uncurry,
            array_index_at weights.S2_INACTIVE_MASKS g hgb,bind_lift,ht,hb,ite_true,
            array_index_at m i hil,array_index_at groups g hgb,hv,weights_array_update m i hil v]
          rfl
        unfold weights.Weights.inactive_tensor_loop0_loop0 at hout ⊢
        rw [loop]
        simpa only [body,bind_ok] using hout
      · intro s
        rw [eout,hin]
        dsimp [m1]
        rw [arrayAt_set]
        by_cases hsi : s.val = i.val
        · have hsidx : s = (⟨i.val,hil⟩ : Fin 16) := Fin.ext hsi
          subst s
          simp only [Fin.val_mk,ite_true,ev]
          simp [show ¬ i.val+1 ≤ i.val from by omega,hb]
        · have hcond : (i.val+1 ≤ s.val ∧ (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit s.val = true) ↔
              (i.val ≤ s.val ∧ (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit s.val = true) := by
            constructor <;> rintro ⟨hs,htest⟩ <;> exact ⟨by omega,htest⟩
          simp only [hsi,ite_false,hcond]
    · obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) m hm
      refine ⟨out,?_,cout,?_⟩
      · have body : weights.Weights.inactive_tensor_loop0_loop0.body groups g
            {start := i, «end» := 16#usize} m =
            .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 16#usize},m)) := by
          simp only [weights.Weights.inactive_tensor_loop0_loop0.body,hn,bind_ok,uncurry,
            array_index_at weights.S2_INACTIVE_MASKS g hgb,bind_lift,ht,hb,Bool.false_eq_true,ite_false]
        unfold weights.Weights.inactive_tensor_loop0_loop0 at hout ⊢
        rw [loop]
        simpa only [body,bind_ok] using hout
      · intro s
        rw [eout,hin]
        by_cases hsi : s.val = i.val
        · have hb' : (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit s.val ≠ true := by simpa only [hsi] using hb
          simp [hb']
        · have hcond : (i.val+1 ≤ s.val ∧ (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit s.val = true) ↔
              (i.val ≤ s.val ∧ (AspisWeightsInactive.masks (⟨g.val,hgb⟩ : Fin 12)).testBit s.val = true) := by
            constructor <;> rintro ⟨hs,htest⟩ <;> exact ⟨by omega,htest⟩
          simp only [hcond]

#print axioms weights_mask_bit_loop_refines
end
end AspisRefine
