import CompilerRowPoseidonTables25
import I3ProjectedPoseidonModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The characteristic hypothesis under which the writer's Nat residues are field elements. -/
def CharP25 (F : Type*) [CommRing F] : Prop := (2147483647 : F) = 0

theorem natcast_mod25 {F : Type*} [CommRing F] (hp : CharP25 F) (a : Nat) :
    ((a % 2147483647 : Nat) : F) = (a : F) := by
  have h := Nat.mod_add_div a 2147483647
  conv_rhs => rw [← h]
  push_cast
  unfold CharP25 at hp
  rw [hp]
  simp

theorem pow5_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (x : Nat) :
    ((I2.pow5Nat25 x : Nat) : F) = (x : F) ^ 5 := by
  rw [I2.pow5Nat_eq25]
  unfold I2.pM25
  rw [natcast_mod25 hp]
  push_cast
  rfl

theorem mat4_cast25 {F : Type*} [CommRing F] (hp : CharP25 F) (k a b c d : Nat) :
    ((I2.mat4Nat25 k a b c d : Nat) : F) = externalMatrixRow k (a : F) (b : F) (c : F) (d : F) := by
  rcases k with _ | _ | _ | k
  · unfold I2.mat4Nat25 externalMatrixRow I2.pM25
    simp only
    rw [natcast_mod25 hp]; push_cast; ring
  · unfold I2.mat4Nat25 externalMatrixRow I2.pM25
    simp only
    rw [natcast_mod25 hp]; push_cast; ring
  · unfold I2.mat4Nat25 externalMatrixRow I2.pM25
    simp only
    rw [natcast_mod25 hp]; push_cast; ring
  · unfold I2.mat4Nat25 externalMatrixRow I2.pM25
    simp only
    rw [natcast_mod25 hp]; push_cast; ring

/-- Groups beyond the first n are untouched by the first n group matrices. -/
theorem mg_untouched25 {F : Type*} [CommRing F] (p : Nat → F) (n m : Nat) (h : n ≤ m / 4) :
    matrixGroups p n m = p m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold matrixGroups matrixGroup
    rw [if_neg (by omega)]
    exact ih (by omega)

theorem mg_touched25 {F : Type*} [CommRing F] (p : Nat → F) (n m : Nat) (h : m / 4 < n) :
    matrixGroups p n m = externalMatrixRow (m % 4) (p (4 * (m / 4))) (p (4 * (m / 4) + 1))
      (p (4 * (m / 4) + 2)) (p (4 * (m / 4) + 3)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold matrixGroups matrixGroup
    by_cases he : m / 4 = n
    · rw [if_pos he]
      rw [mg_untouched25 p n (4 * n) (by omega), mg_untouched25 p n (4 * n + 1) (by omega),
        mg_untouched25 p n (4 * n + 2) (by omega), mg_untouched25 p n (4 * n + 3) (by omega)]
      rw [he]
    · rw [if_neg he]
      exact ih (by omega)

end I3
