import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

/-! Integer conservation for the two fee-bearing terminal equations.
This lemma does not assert that any verifier enforces those equations. -/
set_option autoImplicit false
namespace AspisR1.RelayerFeeConservation

abbrev valueLimit : Nat := 2^30
abbrev modulus : Nat := 2^31 - 1

/-- Each side of either conservation equation has a unique representative.
The intermediate subtotal must have its own 30-bit range proof. -/
theorem integer_conservation
    (input first change fee subtotal : Nat)
    (hi : input < valueLimit) (ho : first < valueLimit)
    (hc : change < valueLimit) (hf : fee < valueLimit)
    (hp : subtotal < valueLimit)
    (hfirst : input % modulus = (first + subtotal) % modulus)
    (hsecond : subtotal % modulus = (change + fee) % modulus) :
    input = first + change + fee := by
  have hip : input < modulus := by
    dsimp [valueLimit, modulus] at *
    omega
  have hpp : subtotal < modulus := by
    dsimp [valueLimit, modulus] at *
    omega
  have hop : first + subtotal < modulus := by
    dsimp [valueLimit, modulus] at *
    omega
  have hcf : change + fee < modulus := by
    dsimp [valueLimit, modulus] at *
    omega
  rw [Nat.mod_eq_of_lt hip, Nat.mod_eq_of_lt hop] at hfirst
  rw [Nat.mod_eq_of_lt hpp, Nat.mod_eq_of_lt hcf] at hsecond
  omega

/-- The same fact for the base field of characteristic `2^31 - 1`. -/
theorem field_conservation
    (input first change fee subtotal : Nat)
    (hi : input < valueLimit) (ho : first < valueLimit)
    (hc : change < valueLimit) (hf : fee < valueLimit)
    (hp : subtotal < valueLimit)
    (hfirst : (input : ZMod modulus) = (first : ZMod modulus) + subtotal)
    (hsecond : (subtotal : ZMod modulus) = (change : ZMod modulus) + fee) :
    input = first + change + fee := by
  apply integer_conservation input first change fee subtotal hi ho hc hf hp
  · have h := congrArg ZMod.val hfirst
    simpa only [← Nat.cast_add, ZMod.val_natCast] using h
  · have h := congrArg ZMod.val hsecond
    simpa only [← Nat.cast_add, ZMod.val_natCast] using h

#check integer_conservation
#check field_conservation
#print axioms integer_conservation
#print axioms field_conservation
end AspisR1.RelayerFeeConservation
