import AspisSemanticMaskBasis
import AspisSemanticMaskExponents
import AspisSemanticFrontierBytes
import AspisM31InverseRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding
abbrev MaskCoefficients := Array aspis_core.field.QM31 27#usize

/-- Bounded array writes expose a pointwise functional update. -/
theorem mask_coefficient_update (a : MaskCoefficients) (i : Usize)
    (x : aspis_core.field.QM31) (hi : i.val < 27) :
    ∃ b, Array.update a i x = .ok b ∧
      ∀ j, arrayAt b j = if j.val = i.val then x else arrayAt a j := by
  have hl : i.val < a.val.length := by have := a.property; scalar_tac
  refine ⟨a.set i x, ?_, ?_⟩
  · simp [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, Aeneas.Std.Array.set]
  · intro j
    simp [arrayAt, List.getElem_set, eq_comm]

/-- Low two bits are the basis column modulo four, for either word width. -/
theorem mask_basis_index (i : Usize) : (i &&& 3#usize).val = i.val % 4 := by
  rw [UScalar.val_and]
  change i.val &&& 3 = i.val % 4
  exact Nat.and_two_pow_sub_one_eq_mod i.val 2

/-- One actual c1 scatter step, including its exact overwrite and progress. -/
theorem mask_scatter_c1_step (a : Array aspis_core.field.QM31 16#usize)
    (coeff : MaskCoefficients) (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 16)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ t b, t.val = s.val+1 ∧
      state_only_selected_mask_value_loop0.body a {start:=s, «end»:=e} coeff =
        .ok (.cont ({start:=t, «end»:=e}, b)) ∧
      (∀ j, absQM31 (arrayAt b j) =
        if j.val = (R0P.Mask.factorExponent ⟨s.val,by omega⟩).val then
          exactMaskBasis ⟨s.val%4, Nat.mod_lt _ (by decide)⟩ *
            absQM31 (arrayAt a ⟨s.val,by scalar_tac⟩)
        else absQM31 (arrayAt coeff j)) ∧
      ((∀ j, CanonQM31 (arrayAt coeff j)) →
        ∀ j, CanonQM31 (arrayAt b j)) := by
  obtain ⟨t,ht,hnext⟩ := usize_range_next_lt s e hs
  have hb : (s &&& 3#usize).val < 4 := by rw [mask_basis_index]; omega
  obtain ⟨q,hq,cq,eq⟩ := mask_mul_tower_basis_refines
    (arrayAt a ⟨s.val,by scalar_tac⟩) (s &&& 3#usize) (ha _) hb
  obtain ⟨v,hv,ev⟩ := factor_exponents_refines s (by omega)
  let k := core.convert.num.FromUsizeU8.from v
  have hk : k.val = v.val := by simp [k]
  have hk27 : k.val < 27 := by rw [hk,ev]; exact (R0P.Mask.factorExponent _).isLt
  obtain ⟨b,hb',eb⟩ := mask_coefficient_update coeff k q hk27
  dsimp only [k] at hb'
  refine ⟨t,b,ht,?_,?_,?_⟩
  · simp only [state_only_selected_mask_value_loop0.body,hnext,bind_ok,Aeneas.Std.uncurry,
      array_index_at a s (by scalar_tac), Aeneas.Std.lift, hq, hv, hb']
  · intro j
    simp only [eb, hk, ev]
    split_ifs
    · simpa only [mask_basis_index] using eq
    · rfl
  · intro hc j
    rw [eb]
    split_ifs <;> first | exact cq | exact hc j

/-- One actual mask-only scatter step, including its exact overwrite and progress. -/
theorem mask_scatter_only_step (a : Array aspis_core.field.QM31 10#usize)
    (coeff : MaskCoefficients) (s e : Usize) (hs : s.val < e.val) (he : e.val ≤ 10)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ t b, t.val = s.val+1 ∧
      state_only_selected_mask_value_loop1.body a {start:=s, «end»:=e} coeff =
        .ok (.cont ({start:=t, «end»:=e}, b)) ∧
      (∀ j, absQM31 (arrayAt b j) =
        if j.val = (R0P.Mask.maskOnlyFactorExponent ⟨s.val,by omega⟩).val then
          exactMaskBasis ⟨s.val%4, Nat.mod_lt _ (by decide)⟩ *
            absQM31 (arrayAt a ⟨s.val,by scalar_tac⟩)
        else absQM31 (arrayAt coeff j)) ∧
      ((∀ j, CanonQM31 (arrayAt coeff j)) →
        ∀ j, CanonQM31 (arrayAt b j)) := by
  obtain ⟨t,ht,hnext⟩ := usize_range_next_lt s e hs
  have hb : (s &&& 3#usize).val < 4 := by rw [mask_basis_index]; omega
  obtain ⟨q,hq,cq,eq⟩ := mask_mul_tower_basis_refines
    (arrayAt a ⟨s.val,by scalar_tac⟩) (s &&& 3#usize) (ha _) hb
  obtain ⟨v,hv,ev⟩ := mask_only_exponents_refines s (by omega)
  let k := core.convert.num.FromUsizeU8.from v
  have hk : k.val = v.val := by simp [k]
  have hk27 : k.val < 27 := by rw [hk,ev]; exact (R0P.Mask.maskOnlyFactorExponent _).isLt
  obtain ⟨b,hb',eb⟩ := mask_coefficient_update coeff k q hk27
  dsimp only [k] at hb'
  refine ⟨t,b,ht,?_,?_,?_⟩
  · simp only [state_only_selected_mask_value_loop1.body,hnext,bind_ok,Aeneas.Std.uncurry,
      array_index_at a s (by scalar_tac), Aeneas.Std.lift, hq, hv, hb']
  · intro j
    simp only [eb, hk, ev]
    split_ifs
    · simpa only [mask_basis_index] using eq
    · rfl
  · intro hc j
    rw [eb]
    split_ifs <;> first | exact cq | exact hc j

#print axioms mask_coefficient_update
#print axioms mask_basis_index
#print axioms mask_scatter_c1_step
#print axioms mask_scatter_only_step
end AspisRefine.Semantic
