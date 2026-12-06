import CompilerRowPoseidonAlg25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem extLin_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (n : Nat → Nat) (i : Nat) (hi : i < 16) :
    ((I2.extLin25 n i : Nat) : F) = poseidonExternal (fun j => (n j : F)) i := by
  unfold I2.extLin25 I2.extS25 I2.extG25 poseidonExternal poseidonMix I2.pM25
  simp only [Nat.cast_add, natcast_mod25 hp, mat4_cast25 hp]
  rw [mg_touched25 _ 4 i (by omega), mg_touched25 _ 4 (i % 4) (by omega),
    mg_touched25 _ 4 (4 + i % 4) (by omega), mg_touched25 _ 4 (8 + i % 4) (by omega),
    mg_touched25 _ 4 (12 + i % 4) (by omega)]
  ring

theorem tail_cast25 {F : Type*} [CommRing F] (t : Nat → Nat) (n : Nat) :
    ∑ k ∈ Finset.range n, ((t (k + 1) : Nat) : F) = ((I2.sumFrom25 t n : Nat) : F) := by
  induction n with
  | zero => simp [I2.sumFrom25]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e : I2.sumFrom25 t (n + 1) = I2.sumFrom25 t n + t (n + 1) := rfl
    rw [e]
    push_cast
    rfl

theorem intLin_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (t sh : Nat → Nat) (i : Nat) (hi : i < 16)
    (ht0 : t 0 < 2147483647)
    (hsh : ∀ k, k < 15 →
      (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val = sh k) :
    ((I2.intLin25 t sh i : Nat) : F) = internalLinear (fun j => (t j : F)) i := by
  unfold I2.intLin25 I2.intFull25 I2.intPart25 internalLinear I2.pM25
  have tl : internalTail (fun j => (t j : F)) = ((I2.sumFrom25 t 15 : Nat) : F) := tail_cast25 t 15
  rw [tl]
  have hp' : ((2147483647 : Nat) : F) = 0 := by exact_mod_cast hp
  by_cases h0 : i = 0
  · subst h0
    simp only [if_pos]
    have hle : t 0 ≤ I2.sumFrom25 t 15 % 2147483647 + 2147483647 := by omega
    simp only [Nat.cast_add, Nat.cast_sub hle, natcast_mod25 hp]
    rw [hp']
    ring
  · simp only [if_neg h0]
    rw [hsh (i - 1) (by omega)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, natcast_mod25 hp]
    push_cast
    ring

end I3
