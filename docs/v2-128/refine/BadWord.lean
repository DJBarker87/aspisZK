import Decode
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def clear31 (x : U32) := x.val.testBit 31 = false

def flag (x : U32) := x ||| core.num.U32.wrapping_add x 1#u32

theorem clear_or (x y : U32) : clear31 (x ||| y) ↔ clear31 x ∧ clear31 y := by
  simp [clear31,UScalar.val_or]

theorem clear_bound (x : U32) : clear31 x ↔ x.val < 2147483648 := by
  have h := U32.le_max x
  simp only [clear31,Nat.testBit_eq_decide_div_mod_eq,Nat.reducePow,decide_eq_false_iff_not]
  omega

theorem clear_flag (x : U32) : clear31 (flag x) ↔ CanonM31 x := by
  rw [flag,clear_or,clear_bound,clear_bound]
  change x.val < 2147483648 ∧ (U32.wrapping_add x 1#u32).val < 2147483648 ↔ x.val < 2147483647
  rw [U32.wrapping_add_val_eq,UScalar.size_def]
  change x.val < 2147483648 ∧ (x.val + 1) % 4294967296 < 2147483648 ↔ _
  omega

theorem clear_mask (x : U32) :
    (x &&& 2147483648#u32) = 0#u32 ↔ clear31 x := by
  have eq (u : U32) : u = 0#u32 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩
  rw [eq,UScalar.val_and]
  change x.val &&& (2^31) = 0 ↔ _
  constructor
  · intro h
    have t := congrArg (fun n => Nat.testBit n 31) h
    simp only [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true,Nat.zero_testBit] at t
    exact t
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = 31
    · subst i; simp [show x.val.testBit 31 = false from h]
    · rw [Nat.testBit_and,Nat.testBit_two_pow_of_ne (Ne.symm hi)]; simp

def flagF (x : Quintic) := flag (limb x 0) ||| flag (limb x 1) ||| flag (limb x 2) |||
    flag (limb x 3) ||| flag (limb x 4)

theorem clear_five (x : Quintic) : clear31 (flagF x) ↔ CanonF x := by
  simp only [flagF,clear_or,clear_flag,and_assoc,CanonF]

#print axioms clear_or
#print axioms clear_bound
#print axioms clear_flag
#print axioms clear_mask
#print axioms clear_five
end
end V2.Refine
