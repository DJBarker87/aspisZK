import F2MorningPreparedFibres
import AbstractCutBound
import AspisHonestWalletHonest

/-! Finite observations of the source note-salt loop under an explicitly
supplied fresh candidate law. Exhaustion retains the no-result outcome. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open scoped BigOperators
open Classical
open HonestCall ManySpend.FiniteLaw
open PTOP.T1AssemblyPivot (indicator)
open AspisRR.RealHidden (mass_nonneg)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisRefine.HonestWallet (acceptedAt)

def firstSaltPrefix {S : Type} (candidate : Law S) (accepted : S → Prop) :
    Nat → Law (Option S)
  | 0 => point none
  | n + 1 => bind candidate (fun s => if accepted s then point (some s)
      else firstSaltPrefix candidate accepted n)

private theorem firstSaltPrefix_step {S : Type} (candidate : Law S)
    (accepted : S → Prop) (n : Nat) (s : S) :
    (firstSaltPrefix candidate accepted (n + 1)).mass (fun r => r = some s) =
      candidate.mass (fun t => accepted t ∧ t = s) +
        candidate.mass (fun t => ¬ accepted t) *
          (firstSaltPrefix candidate accepted n).mass (fun r => r = some s) := by
  classical
  let test := fun t : Option S => indicator (t = some s)
  let suffix := expectation (firstSaltPrefix candidate accepted n) test
  simp only [mass_expectation, firstSaltPrefix, expectation_bind]
  have ht (t : S) :
      expectation (if accepted t then point (some t) else firstSaltPrefix candidate accepted n)
        test =
      indicator (accepted t ∧ t = s) + suffix * indicator (¬ accepted t) := by
    by_cases h : accepted t
    · simp only [h, ite_true, expectation_point, test, Option.some.injEq, indicator,
        true_and, not_true_eq_false, ite_false, mul_zero, add_zero]
    · simp only [h, ite_false, false_and, not_false_eq_true, indicator, ite_true, mul_one, zero_add, suffix]
  change expectation candidate (fun t =>
    expectation (if accepted t then point (some t) else firstSaltPrefix candidate accepted n) test) = _
  rw [show (fun t => expectation
      (if accepted t then point (some t) else firstSaltPrefix candidate accepted n) test) =
      (fun t => indicator (accepted t ∧ t = s) + suffix * indicator (¬ accepted t)) from funext ht,
    expectation_add, expectation_smul]
  exact congrArg (_ + ·) (mul_comm _ _)

theorem firstSaltPrefix_point_mass {S : Type} (candidate : Law S)
    (accepted : S → Prop) (n : Nat) (s : S) :
    let reject := candidate.mass (fun t => ¬ accepted t)
    (firstSaltPrefix candidate accepted n).mass (fun r => r = some s) =
      candidate.mass (fun t => accepted t ∧ t = s) * ∑ j ∈ Finset.range n, reject ^ j := by
  intro reject
  induction n with
  | zero => simp [firstSaltPrefix, mass_expectation, expectation_point, indicator]
  | succ n ih =>
    rw [firstSaltPrefix_step, ih, Finset.sum_range_succ']
    change _ + reject * _ = _
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    ring

theorem noteSaltPrefix_point_mass (candidate : Law Key) (nk : Key)
    (value asset : M31Exact) (n : Nat) (salt : Key) :
    let accepted := fun s => acceptedAt (R0P.ownerKey nk) value asset (fun _ => s) 0
    (firstSaltPrefix candidate accepted n).mass (fun r => r = some salt) =
      candidate.mass (fun s => accepted s ∧ s = salt) *
        ∑ j ∈ Finset.range n, (candidate.mass (fun s => ¬ accepted s)) ^ j :=
  firstSaltPrefix_point_mass _ _ _ _

/-- Two different note generations can both accept the same first salt.
Their sentinel checks are separate, and there is no cross-note rejection. -/
theorem noteSaltPrefix_both_positive (candidate : Law Key) (nk₁ nk₂ : Key)
    (v₁ v₂ asset : M31Exact) (salt : Key)
    (h₁ : R0P.noteCommitment (R0P.ownerKey nk₁) v₁ asset salt 7 ≠ 0)
    (h₂ : R0P.noteCommitment (R0P.ownerKey nk₂) v₂ asset salt 7 ≠ 0)
    (hSalt : 0 < candidate.mass (fun s => s = salt)) (n₁ n₂ : Nat) :
    0 < (firstSaltPrefix candidate
        (fun s => R0P.noteCommitment (R0P.ownerKey nk₁) v₁ asset s 7 ≠ 0) (n₁ + 1)).mass
          (fun r => r = some salt) ∧
    0 < (firstSaltPrefix candidate
        (fun s => R0P.noteCommitment (R0P.ownerKey nk₂) v₂ asset s 7 ≠ 0) (n₂ + 1)).mass
          (fun r => r = some salt) := by
  have hp (accept : Key → Prop) (n : Nat) (h : accept salt) :
      0 < (firstSaltPrefix candidate accept (n + 1)).mass (fun r => r = some salt) := by
    rw [firstSaltPrefix_step]
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    have hm : candidate.mass (fun t => accept t ∧ t = salt) = candidate.mass (fun t => t = salt) := by
      apply HonestCall.Rev2.mass_congr_support
      intro t _
      exact ⟨And.right, fun ht => ⟨ht.symm ▸ h, ht⟩⟩
    exact hm.symm ▸ hSalt
  exact ⟨hp _ n₁ h₁, hp _ n₂ h₂⟩

#print axioms firstSaltPrefix_point_mass
#print axioms noteSaltPrefix_point_mass
#print axioms noteSaltPrefix_both_positive
end AspisE2E.F2Morning
