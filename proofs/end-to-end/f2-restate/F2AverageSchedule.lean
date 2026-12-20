import F2AverageCompatibility
import F2AverageFill

/-! A finite adaptive outer law. The second field records the first
trigger privately. The remaining schedule and all visible outcomes
can depend on the whole path, including aborts and unused randomness. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical HonestCall ManySpend.FiniteLaw ManySpend.PublicSampler
open M31AcceptFiber (Word)
open AspisRR.RealHidden (mass_nonneg)
open PTOP.T1AssemblyPivot (indicator)
attribute [local irreducible] Finset.univ

abbrev Record (I : Type) := I × Option Tuple
def marked {I : Type} (a : Record I) : Prop := a.2.isSome = true
def tupleOf {I : Type} (a : Record I) : Tuple := a.2.getD ⟨0,0,0⟩

abbrev Fills (fuel : Nat) := Fin fuel → Option Word

def fired (k : Nat) (a : Tuple) {fuel : Nat} (ok : Fills fuel → Prop) (t : Fills fuel) :=
  (∃ r, saltPrefix a.commit k (List.ofFn t) r) ∧ ok t

/-- The slot spends one of the remaining loop opportunities. After
the first trigger we keep the tagged tuple through any continuation.
A mixture may choose later parameters using earlier observations. -/
inductive Generated {I : Type} (k : Nat) : Nat → Law (Record I) → Prop
  | done (m : Nat) (out : Law I) :
      Generated k m (push out (fun i => (i,none)))
  | mix {A : Type} (m : Nat) (L : Law A) (next : A → Law (Record I))
      (h : ∀ a, Generated k m (next a)) : Generated k m (bind L next)
  | slot (m fuel : Nat) (a : Tuple) (ok : Fills fuel → Prop)
      (after : Fills fuel → Law I) (next : Fills fuel → Law (Record I))
      (h : ∀ t, ¬ fired k a ok t → Generated k m (next t)) :
      Generated k (m+1) (bind (tapeLaw referenceFill fuel) (fun t =>
        if fired k a ok t then push (after t) (fun i => (i,some a)) else next t))

def chance (n : Nat) (a : Tuple) :=
  (uniformLaw (Batch n)).mass (distinctCollision a.commit)

def balance {I : Type} (n : Nat) (a : Record I) :=
  if marked a then 3/8 - chance n (tupleOf a) else 0

private theorem one_slot (k n fuel : Nat) (hk : k = 4096) (hn : n = 2^110)
    (a : Tuple) (ok : Fills fuel → Prop) :
    (3/8 - chance n a) * (tapeLaw referenceFill fuel).mass (fired k a ok) ≤
      3/8 * (1/2^240 : ℚ) := by
  by_cases h : 0 ≤ 3/8 - chance n a
  · apply (mul_le_mul_of_nonneg_left (available_prefix_le fuel k a.commit ok) h).trans
    have e := trigger_tail a.commit k n hk hn
    unfold chance
    unfold batchHit at e
    linarith only [e]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
      (mass_nonneg _ _)).trans (by norm_num)

theorem adaptive_balance {I : Type} {k m : Nat} {Phi : Law (Record I)}
    (g : Generated k m Phi) (n : Nat) (hk : k = 4096) (hn : n = 2^110) :
    expectation Phi (balance n) ≤ m * (3/8 * (1/2^240 : ℚ)) := by
  induction g with
  | done m out =>
    rw [expectation_push]
    simp [balance,marked,expectation_const]
    positivity
  | mix m L next h ih =>
    rw [expectation_bind]
    exact expectation_le_const _ _ _ ih
  | slot m fuel a ok after next h ih =>
    let q : ℚ := 3/8 * (1/2^240)
    let B := fun t => (3/8 - chance n a) * indicator (fired k a ok t)
    rw [expectation_bind]
    apply le_trans (b := expectation (tapeLaw referenceFill fuel) (fun t => m*q + B t))
    · apply expectation_mono
      intro t
      by_cases ht : fired k a ok t
      · rw [ite_eq_left ht,expectation_push]
        have e (i : I) : balance n (i,some a) = 3/8 - chance n a := by simp [balance,marked,tupleOf]
        simp only [e,expectation_const,B,indicator,ite_eq_left ht,mul_one]
        exact le_add_of_nonneg_left (by unfold q; positivity)
      · simp only [B,indicator,ite_eq_right ht,mul_zero,add_zero]
        exact ih t ht
    · unfold B
      rw [expectation_add,expectation_const,expectation_smul,← mass_expectation,Nat.cast_succ]
      unfold q
      linarith only [one_slot k n fuel hk hn a ok]

theorem adaptive_residual {I : Type} {k m : Nat} {Phi : Law (Record I)}
    (g : Generated k m Phi) (n : Nat) (hk : k = 4096) (hn : n = 2^110)
    (hm : m ≤ 2^21) :
    expectation Phi (balance n) ≤ 3/8 * (1/2^219 : ℚ) :=
  (adaptive_balance g n hk hn).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hm : (m:ℚ) ≤ 2^21)
      (by norm_num : (0:ℚ) ≤ 3/8 * (1/2^240))).trans (by norm_num))

#print axioms adaptive_balance
#print axioms adaptive_residual
end AspisE2E.F2Average
