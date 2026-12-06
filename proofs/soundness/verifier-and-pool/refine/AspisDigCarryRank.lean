import AspisDigCarry

set_option autoImplicit false
namespace AspisRefine.SamplerCarry
open Aeneas Aeneas.Std AspisX1
open SamplerDivision

def Canon (a : Words) : Prop := ∀ j : Fin 8, (SamplerDecode.limb a j).val < P

theorem carry_canon (n i : Nat) (h : i+n ≤ 8) (a : Words) (c : U32) (ha : Canon a) :
    Canon (carry n i a c).1 := by
  induction n generalizing i a c with
  | zero => exact ha
  | succ n ih =>
    have hi : i < a.val.length := by have := a.property; change a.val.length=8 at this; omega
    simp only [carry, List.getElem?_eq_getElem hi, Option.getD_some]
    apply ih (i+1) (by omega)
    intro j
    simp only [SamplerDecode.limb, Array.from_val]
    by_cases hj : j.val=i
    · subst i
      rw [List.getElem_set_self]
      exact digit_bound _ _
    · rw [List.getElem_set_ne (Ne.symm hj)]
      exact ha j

theorem value_ofFn {n : Nat} (w : Fin n → U32) :
    value (List.ofFn w) = ∑ j : Fin n, (w j).val * P^j.val := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [List.ofFn_succ, value, ih, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, pow_zero, Nat.mul_one, pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem list_of_limbs (a : Words) : List.ofFn (SamplerDecode.limb a) = a.val := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_ofFn, SamplerDecode.limb]

/-- The positional rank is exactly the library equivalence used by the model. -/
theorem rank_equiv (a : Words) (ha : Canon a) :
    (finFunctionFinEquiv (fun j : Fin 8 => (⟨(SamplerDecode.limb a j).val,ha j⟩ : Fin P))).val =
      rank a := by
  rw [finFunctionFinEquiv_apply]
  change _ = value a.val
  rw [←list_of_limbs a, value_ofFn]

theorem rank_bound (a : Words) (ha : Canon a) : rank a < P^8 := by
  have h := (finFunctionFinEquiv (fun j : Fin 8 =>
    (⟨(SamplerDecode.limb a j).val,ha j⟩ : Fin P))).isLt
  exact (rank_equiv a ha) ▸ h

/-- The complete pinned small-add operation, with its wrapped flag. -/
theorem add_total (a : Words) (c : U32) :
    aspis_r1_cost_probe.sampler.add_small_base_p a c =
      .ok ((carry 8 0 a c).2 != 0#u32, (carry 8 0 a c).1) := by
  rw [aspis_r1_cost_probe.sampler.add_small_base_p, loop_carry 8 0#usize (by simp)]
  simp only [bind_ok]
  rfl

theorem add_rank (a : Words) (c : U32) :
    rank (carry 8 0 a c).1 + (carry 8 0 a c).2.val * P^8 = rank a+c.val := by
  simpa only [pow_zero, Nat.mul_one] using carry_equation 8 0 (by omega) a c

theorem decode8_rank (a : Words) (ha : Canon a) :
    absE ⟨SamplerDecode.canonQ (SamplerDecode.lowQ a), SamplerDecode.canonQ (SamplerDecode.highQ a)⟩ =
      R0C.ModuloField.fieldRank ⟨rank a,rank_bound a ha⟩ := by
  have he : (⟨rank a, rank_bound a ha⟩ : Fin (P^8)) =
      finFunctionFinEquiv (fun j : Fin 8 => (⟨(SamplerDecode.limb a j).val,ha j⟩ : Fin P)) :=
    Fin.ext (rank_equiv a ha).symm
  rw [he]
  change _ = R0C.ModuloField.digitsField
    (finFunctionFinEquiv.symm (finFunctionFinEquiv
      (fun j : Fin 8 => (⟨(SamplerDecode.limb a j).val,ha j⟩ : Fin P))))
  rw [Equiv.symm_apply_apply, R0C.ModuloField.digitsField_apply]
  exact SamplerDecode.decode8_abs a

theorem rank_of_decode (a : Words) (ha : Canon a) (x : Fin (P^8))
    (he : absE ⟨SamplerDecode.canonQ (SamplerDecode.lowQ a),
      SamplerDecode.canonQ (SamplerDecode.highQ a)⟩ = R0C.ModuloField.fieldRank x) :
    rank a = x.val := by
  have hh := (decode8_rank a ha).symm.trans he
  exact congrArg Fin.val (R0C.ModuloField.fieldRank.injective hh)

theorem digits8_canon (s : AspisV8R19.SourceDuplexStep.State) : Canon (SamplerValues.digits8 (bytesOf s)) := by
  intro j
  rw [SamplerValues.digit8]
  exact Nat.mod_lt _ (by decide)

theorem digits8_rank (s : AspisV8R19.SourceDuplexStep.State) :
    rank (SamplerValues.digits8 (bytesOf s)) = (R0C.ModuloField.blockRank s).val % P^8 := by
  have ht : aspis_r1_cost_probe.sampler.ordinary_sample (bytesOf s) =
      .ok ⟨SamplerDecode.canonQ (SamplerDecode.lowQ (SamplerValues.digits8 (bytesOf s))),
        SamplerDecode.canonQ (SamplerDecode.highQ (SamplerValues.digits8 (bytesOf s)))⟩ := by
    simp only [aspis_r1_cost_probe.sampler.ordinary_sample,
      SamplerValues.low_digits_total, bind_ok, SamplerDecode.decode8_total]
    rfl
  have hm := SamplerValues.ordinary_sample_model s
  rw [ht] at hm
  simp only [bind_tc_eq, bind_ok, Result.ok.injEq] at hm
  unfold R0C.ModuloField.ordinary at hm
  exact rank_of_decode (SamplerValues.digits8 (bytesOf s)) (digits8_canon s)
    (R0C.ModuloCounting.reduce (by decide) (R0C.ModuloField.blockRank s)) hm

/-- Quotient/remainder meaning of the emitted carry, for canonical digits. -/
theorem add_division (a : Words) (c : U32) (ha : Canon a) :
    rank (carry 8 0 a c).1 = (rank a+c.val)%P^8 ∧
    (carry 8 0 a c).2.val = (rank a+c.val)/P^8 := by
  have hb := rank_bound _ (carry_canon 8 0 (by omega) a c ha)
  have he := add_rank a c
  norm_num only [P, Nat.reducePow] at hb he ⊢
  omega

#print axioms rank_of_decode
#print axioms add_division
#print axioms carry_canon
#print axioms value_ofFn
#print axioms list_of_limbs
#print axioms rank_equiv
#print axioms rank_bound
#print axioms add_total
#print axioms add_rank
#print axioms decode8_rank
#print axioms digits8_canon
#print axioms digits8_rank
end AspisRefine.SamplerCarry
