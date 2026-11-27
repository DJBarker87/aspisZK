import CompilerRowPoseidonCast25
import I3PoseidonExternalPolynomial
import I3PackedLocalPolynomial
import I3ProjectedModelJoin
import I3InterpolatedFullModel
import I3InternalConstantsModel
import I3LeadingPairModel
noncomputable section
namespace I3
open Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
open Aeneas Aeneas.Std ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem charp25_qm31 : CharP25 QM31Exact := by
  unfold CharP25
  have h : ((2147483647 : ℕ) : M31Exact) = 0 := CharP.cast_eq_zero M31Exact 2147483647
  have h2 : ((2147483647 : ℕ) : QM31Exact) = baseToQ ((2147483647 : ℕ) : M31Exact) :=
    (map_natCast baseToQ _).symm
  rw [h, map_zero] at h2
  simpa using h2

theorem fullRoundPolynomial_eval25 (st cs : Nat → Polynomial QM31Exact) (j : Nat) (x : QM31Exact) :
    (fullRoundPolynomial st cs j).eval x =
      poseidonExternal (fun i => ((st i).eval x + (cs i).eval x) ^ 5) j := by
  unfold fullRoundPolynomial
  rw [poseidonExternal_eval]
  congr 1
  funext i
  simp only [Polynomial.eval_pow, Polynomial.eval_add]

theorem internalLinear_eval25 (P : Nat → Polynomial QM31Exact) (i : Nat) (x : QM31Exact) :
    (internalLinear P i).eval x = internalLinear (fun j => (P j).eval x) i := by
  have hs : ∀ n, (∑ k ∈ Finset.range n, P (k + 1)).eval x = ∑ k ∈ Finset.range n, (P (k + 1)).eval x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.eval_add, ih]
  unfold internalLinear internalTail
  split_ifs <;>
  simp [Polynomial.eval_sub, Polynomial.eval_add, hs 15, Polynomial.eval_mul,
    Polynomial.eval_natCast]

theorem internalRoundPolynomial_eval25 (p : Nat → Polynomial QM31Exact) (c : Polynomial QM31Exact) (i : Nat)
    (x : QM31Exact) :
    (internalRoundPolynomial p c i).eval x =
      internalLinear (fun j => if j = 0 then ((p 0).eval x + c.eval x) ^ 5 else (p j).eval x) i := by
  unfold internalRoundPolynomial
  rw [internalLinear_eval25]
  congr 1
  funext j
  unfold internalPowerPolynomial
  split_ifs <;> simp only [Polynomial.eval_pow, Polynomial.eval_add]

theorem poseidonExternal_congr25 {F : Type*} [CommRing F] (p q : Nat → F) (h : ∀ i, i < 16 → p i = q i)
    (j : Nat) (hj : j < 16) : poseidonExternal p j = poseidonExternal q j := by
  unfold poseidonExternal poseidonMix
  rw [mg_touched25 _ 4 j (by omega), mg_touched25 _ 4 (j % 4) (by omega),
    mg_touched25 _ 4 (4 + j % 4) (by omega), mg_touched25 _ 4 (8 + j % 4) (by omega),
    mg_touched25 _ 4 (12 + j % 4) (by omega)]
  rw [mg_touched25 _ 4 j (by omega), mg_touched25 _ 4 (j % 4) (by omega),
    mg_touched25 _ 4 (4 + j % 4) (by omega), mg_touched25 _ 4 (8 + j % 4) (by omega),
    mg_touched25 _ 4 (12 + j % 4) (by omega)]
  simp (disch := omega) only [h]

end I3
