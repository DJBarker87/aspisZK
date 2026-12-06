import I3CompleteCompositionModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selectorTree_boolean {F : Type*} [Field F] (k : Nat) :
    ∀ (p : Nat → F) (r0 r : Nat), r0<2^k → r<2^k →
      (∀ i, i<k → p i=if (r0/2^(k-1-i))%2=0 then 0 else 1) →
      selectorTree p k r=if r=r0 then 1 else 0 := by
  induction k with
  | zero =>
    intro p r0 r h0 h1 _
    simp only [pow_zero] at h0 h1
    have e0 : r0=0 := by omega
    have e1 : r=0 := by omega
    simp [selectorTree,e0,e1]
  | succ k ih =>
    intro p r0 r h0 h1 hp
    have hn : (2:Nat)^(k+1)=2*2^k := by rw [pow_succ]; omega
    have hsub : selectorTree p k (r/2)=if r/2=r0/2 then 1 else 0 := by
      apply ih p (r0/2) (r/2) (by omega) (by omega)
      intro i hi
      have := hp i (by omega)
      rw [this]
      have e : k-1-i+1=k+1-1-i := by omega
      rw [Nat.div_div_eq_div_mul,← pow_succ',e]
    have hlast := hp k (by omega)
    simp only [Nat.sub_self,Nat.zero_sub,pow_zero,Nat.div_one,show k+1-1-k=0 by omega] at hlast
    simp only [selectorTree,hsub,hlast]
    by_cases hr : r=r0
    · subst hr
      by_cases hb : r%2=0 <;> simp [hb]
    · by_cases h2 : r/2=r0/2
      · have : r%2≠r0%2 := by omega
        by_cases hb : r%2=0
        · have hb0 : ¬ r0%2=0 := by omega
          simp [hr,h2,hb,hb0]
        · have hb0 : r0%2=0 := by omega
          simp [hr,h2,hb,hb0]
      · simp [hr,h2]

theorem usize_shr4_val (row : Usize) : (Usize.wrapping_shr row 4#u32).val=row.val/16 := by
  have hb : (4#u32).val % System.Platform.numBits=4 := by
    have := System.Platform.le_numBits
    have h4 : (4#u32).val=4 := rfl
    rw [h4]; exact Nat.mod_eq_of_lt (by omega)
  have hbv : (Usize.wrapping_shr row 4#u32).bv=row.bv.ushiftRight 4 := by
    show (UScalar.wrapping_shr row 4#u32).bv=_
    unfold UScalar.wrapping_shr
    simp only [UScalarTy.numBits,hb]
  show (Usize.wrapping_shr row 4#u32).bv.toNat=row.bv.toNat/16
  rw [hbv]
  show (row.bv >>> 4).toNat=row.bv.toNat/16
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem usize_and15_val (row : Usize) : (row &&& 15#usize).val=row.val%16 := by
  rw [UScalar.val_and]
  have : (15#usize).val=2^4-1 := by simp
  rw [this,Nat.and_two_pow_sub_one_eq_mod]

theorem bit_high22 (r0 i : Nat) (hi : i<6) : r0/16/2^(6-1-i)%2=r0/2^(9-i)%2 := by
  interval_cases i <;> norm_num <;> omega

theorem bit_low22 (r0 j : Nat) (hj : j<4) : r0%16/2^(4-1-j)%2=r0/2^(9-(6+j))%2 := by
  interval_cases j <;> norm_num <;> omega

/-- The emitted row selector at a Boolean point is the indicator of that row. -/
theorem rowSelector_boolean (point : Nat → Polynomial QM31Exact) (x : QM31Exact) (r0 : Nat) (hr0 : r0<1024)
    (hp : ∀ i, i<10 → (point i).eval x=if (r0/2^(9-i))%2=0 then 0 else 1) (row : Usize) :
    (rowSelectorPolynomial (pointHighPolynomial point) (pointLowPolynomial point) row).eval x=
      if row.val=r0 then 1 else 0 := by
  unfold rowSelectorPolynomial
  rw [Polynomial.eval_mul]
  simp only [pointHighPolynomial,pointLowPolynomial,selectorTree_eval,usize_shr4_val,usize_and15_val]
  have hh : selectorTree (fun i => (point i).eval x) 6 (row.val/16)=if row.val/16=r0/16 then 1 else 0 := by
    by_cases hlt : row.val/16<2^6
    · apply selectorTree_boolean 6 _ (r0/16) _ (by omega) hlt
      intro i hi
      rw [hp i (by omega),bit_high22 r0 i hi]
    · rw [selectorTree_zero_outside _ _ _ (by omega)]
      have : ¬ row.val/16=r0/16 := by omega
      simp [this]
  have hl : selectorTree (fun j => (point (6+j)).eval x) 4 (row.val%16)=if row.val%16=r0%16 then 1 else 0 := by
    apply selectorTree_boolean 4 _ (r0%16) _ (by omega) (by omega)
    intro i hi
    rw [hp (6+i) (by omega),bit_low22 r0 i hi]
  rw [hh,hl]
  by_cases h : row.val=r0
  · simp [h]
  · by_cases h1 : row.val/16=r0/16
    · have : ¬ row.val%16=r0%16 := by omega
      simp [h,h1,this]
    · simp [h,h1]

#print axioms selectorTree_boolean
#print axioms usize_shr4_val
#print axioms usize_and15_val
#print axioms rowSelector_boolean
end I3
