import CompilerRowPoseidonPacked25
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem fr_eval25 (S C : Nat → Polynomial QM31Exact) (s c : Nat → Nat) (x : QM31Exact)
    (hS : ∀ i, i < 16 → (S i).eval x = (s i : QM31Exact))
    (hC : ∀ i, i < 16 → (C i).eval x = (c i : QM31Exact)) (j : Nat) (hj : j < 16) :
    (fullRoundPolynomial S C j).eval x = ((I2.fullRound25 s c j : Nat) : QM31Exact) := by
  rw [fullRoundPolynomial_eval25, fullRound_cast25 charp25_qm31 s c j hj]
  exact poseidonExternal_congr25 _ _ (fun i hi => by rw [hS i hi, hC i hi]) j hj

theorem ex_eval25 (A : Nat → Polynomial QM31Exact) (a : Nat → Nat) (x : QM31Exact)
    (hA : ∀ i, i < 16 → (A i).eval x = (a i : QM31Exact)) (k : Nat) (hk : k < 16) :
    (poseidonExternal A k).eval x = ((I2.extLin25 a k : Nat) : QM31Exact) := by
  rw [poseidonExternal_eval, extLin_cast25 charp25_qm31 a k hk]
  exact poseidonExternal_congr25 _ _ (fun i hi => hA i hi) k hk

theorem pk_eval25 (S C : Nat → Polynomial QM31Exact) (s c : Nat → Nat) (x : QM31Exact)
    (hS : ∀ i, i < 16 → (S i).eval x = (s i : QM31Exact))
    (hC : ∀ i, i < 16 → (C i).eval x = (c i : QM31Exact)) (g : Nat) (hg : g < 4) :
    (fullRoundPackedPolynomial S C g).eval x =
      towerPack4 ((I2.fullRound25 s c (4 * g) : Nat) : QM31Exact)
        ((I2.fullRound25 s c (4 * g + 1) : Nat) : QM31Exact)
        ((I2.fullRound25 s c (4 * g + 2) : Nat) : QM31Exact)
        ((I2.fullRound25 s c (4 * g + 3) : Nat) : QM31Exact) := by
  unfold fullRoundPackedPolynomial
  rw [packedExternal_eval25 _ g hg x]
  have key : ∀ r, r < 4 → poseidonExternal (fun i => (((S i + C i) ^ 5 : Polynomial QM31Exact)).eval x) (4 * g + r) =
      ((I2.fullRound25 s c (4 * g + r) : Nat) : QM31Exact) := by
    intro r hr
    rw [fullRound_cast25 charp25_qm31 s c _ (by omega)]
    exact poseidonExternal_congr25 _ _
      (fun i hi => by simp only [Polynomial.eval_pow, Polynomial.eval_add, hS i hi, hC i hi]) _ (by omega)
  have k0 := key 0 (by omega)
  simp only [Nat.add_zero] at k0
  rw [k0, key 1 (by omega), key 2 (by omega), key 3 (by omega)]

theorem internalLinear_congr25 {F : Type*} [CommRing F] (p q : Nat → F) (h : ∀ i, i < 16 → p i = q i)
    (i : Nat) (hi : i < 16) : internalLinear p i = internalLinear q i := by
  unfold internalLinear internalTail
  have hs : ∑ k ∈ Finset.range 15, p (k + 1) = ∑ k ∈ Finset.range 15, q (k + 1) :=
    Finset.sum_congr rfl (fun k hk => h (k + 1) (by have := Finset.mem_range.mp hk; omega))
  rw [hs, h 0 (by omega), h i hi]

theorem ir_eval25 (P : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (s : Nat → Nat) (c0 : Nat)
    (sh : Nat → Nat) (x : QM31Exact)
    (hsh : ∀ k, k < 15 →
      (aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[k]!).val = sh k)
    (hP : ∀ i, i < 16 → (P i).eval x = (s i : QM31Exact)) (hc : c.eval x = (c0 : QM31Exact))
    (i : Nat) (hi : i < 16) :
    (internalRoundPolynomial P c i).eval x = ((I2.intRound25 s c0 sh i : Nat) : QM31Exact) := by
  rw [internalRoundPolynomial_eval25, intRound_cast25 charp25_qm31 s c0 sh i hi hsh]
  apply internalLinear_congr25 _ _ _ i hi
  intro j hj
  by_cases h0 : j = 0
  · simp only [h0, if_true]
    rw [hP 0 (by omega), hc]
  · simp only [if_neg h0]
    exact hP j hj

end I3
