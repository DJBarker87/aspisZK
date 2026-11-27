import CompilerRowPoseidonAlg2_25
import I3LinearsReadback
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

#print AspisV8R15.ExactTowerBase.M31Exact
#synth CharP M31Exact 2147483647

theorem fullRound_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (s c : Nat → Nat) (i : Nat) (hi : i < 16) :
    ((I2.fullRound25 s c i : Nat) : F) = poseidonExternal (fun j => ((s j : F) + (c j : F)) ^ 5) i := by
  unfold I2.fullRound25
  rw [extLin_cast25 hp _ i hi]
  congr 1
  funext j
  unfold I2.sboxIn25
  rw [pow5_cast25 hp]
  unfold I2.pM25
  rw [natcast_mod25 hp]
  push_cast
  rfl

theorem intRound_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (s : Nat → Nat) (c0 : Nat) (sh : Nat → Nat)
    (i : Nat) (hi : i < 16)
    (hsh : ∀ k, k < 15 →
      (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val = sh k) :
    ((I2.intRound25 s c0 sh i : Nat) : F) =
      internalLinear (fun j => if j = 0 then ((s 0 : F) + (c0 : F)) ^ 5 else (s j : F)) i := by
  unfold I2.intRound25
  rw [intLin_cast25 hp _ sh i hi (by simp only [if_pos]; exact I2.pow5Nat_lt25 _) hsh]
  congr 1
  funext j
  by_cases h0 : j = 0
  · simp only [h0, if_true]
    rw [pow5_cast25 hp]
    unfold I2.pM25
    rw [natcast_mod25 hp]
    push_cast
    rfl
  · simp only [if_neg h0]

end I3
