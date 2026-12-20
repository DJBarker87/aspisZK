import SamplerRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def digits (t : Quintic) :=
  (limb t 0).val + p * ((limb t 1).val + p * ((limb t 2).val + p * ((limb t 3).val + p * ((limb t 4).val))))

theorem expand_number (x : WideWords) :
    ∃ u, number x = binomial0 x + 2147483647 * (binomial1 x + 2147483647 * (binomial2 x + 2147483647 * (binomial3 x + 2147483647 * (binomial4 x)))) +
      2147483647^5 * u := by
  refine ⟨32 * x.w5.val + 137438953792 * x.w6.val + 590295811733095188352 * x.w7.val,?_⟩
  unfold number binomial0 binomial1 binomial2 binomial3 binomial4
  omega

def sampleWords (x : WideWords) :=
  let a := row0 x
  let b := row1 x (carry a)
  let c := row2 x (carry b)
  let d := row3 x (carry c)
  let e := row4 x (carry d)
  five (digit a) (digit b) (digit c) (digit d) (digit e)

theorem digit_bound (t : Quintic) (h : CanonF t) : digits t < p^5 := by
  unfold digits
  unfold CanonF CanonM31 at h
  simp only [p,Nat.reducePow,Nat.reduceSub] at h ⊢
  omega

theorem digits_five (a b c d e : U32) :
    digits (five a b c d e) = a.val + 2147483647 * (b.val + 2147483647 *
      (c.val + 2147483647 * (d.val + 2147483647 * e.val))) := rfl

theorem sample_mod (x : WideWords) (h : SmallWords x) :
    CanonF (sampleWords x) ∧ digits (sampleWords x) = number x % p^5 := by
  obtain ⟨b0,b1,b2,b3,b4⟩ := binomial_bounds x h
  obtain ⟨z,e⟩ := expand_number x
  let a0 := row0 x
  have r0 : a0.val = binomial0 x := row0_val x h
  obtain ⟨c0,k0,d0⟩ := carry_digit a0 (by rw [r0]; omega)
  let a1 := row1 x (carry a0)
  have r1 : a1.val = (carry a0).val + binomial1 x := row1_val x h _ k0
  obtain ⟨c1,k1,d1⟩ := carry_digit a1 (by rw [r1]; omega)
  let a2 := row2 x (carry a1)
  have r2 : a2.val = (carry a1).val + binomial2 x := row2_val x h _ k1
  obtain ⟨c2,k2,d2⟩ := carry_digit a2 (by rw [r2]; omega)
  let a3 := row3 x (carry a2)
  have r3 : a3.val = (carry a2).val + binomial3 x := row3_val x h _ k2
  obtain ⟨c3,k3,d3⟩ := carry_digit a3 (by rw [r3]; omega)
  let a4 := row4 x (carry a3)
  have r4 : a4.val = (carry a3).val + binomial4 x := row4_val x h _ k3
  obtain ⟨c4,k4,d4⟩ := carry_digit a4 (by rw [r4]; omega)
  have can : CanonF (sampleWords x) := ⟨c0,c1,c2,c3,c4⟩
  refine ⟨can,?_⟩
  have total : number x = digits (sampleWords x) + p^5*(z+(carry a4).val) := by
    change number x = digits (five (digit a0) (digit a1) (digit a2) (digit a3) (digit a4)) + _
    rw [digits_five]
    simp only [p,Nat.reducePow,Nat.reduceSub]
    omega
  rw [total,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit_bound _ can)]

#print axioms expand_number
#print axioms digit_bound
#print axioms digits_five
#print axioms sample_mod
end
end V2.Refine
