import SpecBound

/-! Audit probes, not a joint satisfier of `spec_shape_bound`.
These declarations must not be cited as establishing its non-vacuity.
The missing obligation is a passing concrete field geometry and its source maps,
followed by the whole Tree/call/carrier conjunction for that same geometry. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.SpecToy
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1Assembly PTOP.CallLaw
open PTOP.SpecAttempt PTOP.EarlyRows
attribute [local instance] Classical.propDecidable Classical.decEq

theorem public_cardinality {F E Ch : Type*} [Field F] [Field E]
    {n m nq : ℕ} (c : Public F E Ch n m nq) : 16 * m = 2 ^ n := by
  have h := Fintype.card_congr c.order
  have h' : 4 * (4 * m) = 2 ^ n := by simpa using h
  omega

theorem public_dimension_min {F E Ch : Type*} [Field F] [Field E]
    {n m nq : ℕ} (c : Public F E Ch n m nq) : 4 ≤ n := by
  have h := public_cardinality c
  by_contra hn
  have hn' : n ≤ 3 := by omega
  interval_cases n <;> norm_num at h <;> omega

theorem passing_field_min {F E A B Ch : Type*} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F]
    {n m nq : ℕ} (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (c : Public F E Ch n m nq) (hp : specPass aSource bSource c) :
    28 ≤ Fintype.card F := by
  rcases hp.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hn⟩
  simpa using Fintype.card_le_of_injective c.nodes hn

theorem empty_success_fibres_balanced {X A : Type*} (a b : A) :
    Nat.card {_x : X // (none : Option A) = some a} =
      Nat.card {_x : X // (none : Option A) = some b} := by
  simp

def bitFamily (w : Bool) (_ : Unit) : Tree Unit Bool Bool 0 := .done w

/-- A common public marginal within eps of both witness bits costs eps >= 1/2. -/
theorem bit_requires_large_error
    (pub : (↥(∅ : Finset Unit) → Bool) → Bool → ℚ) (eps : ℚ)
    (h : T1Approx ∅ bitFamily (fun _ => True) pub eps) : 1 ≤ 2 * eps := by
  let sigma : ↥(∅ : Finset Unit) → Bool := fun _ => false
  have ht := h true trivial sigma (fun b => b = true)
  have hf := h false trivial sigma (fun b => b = true)
  rw [push_event, mass_uniform_average] at ht hf
  simp only [bitFamily, fresh, ite_true, Bool.false_eq_true, ite_false,
    average_const] at ht hf
  have htu := (abs_le.mp ht).2
  have hfl := (abs_le.mp hf).1
  linarith

def witnessStop (w : Bool) (_ : Unit) : Prop := w = true

theorem all_stop_mass : mass (push (uniform (X := Unit)) id) (witnessStop true) = 1 := by
  rw [push_event]
  simp [mass, uniform, witnessStop]

theorem stop_bound_requires_one (eps : ℚ)
    (h : ∀ w, mass (push (uniform (X := Unit)) id) (witnessStop w) ≤ eps) :
    1 ≤ eps := by
  simpa only [all_stop_mass] using h true

theorem retry_attack_outputs (t : Fin 8 → Unit) :
    call (fun _ : Unit => false) (fun b => b = true) 8 t = some (0, false) ∧
    call (fun _ : Unit => true) (fun b => b = true) 8 t = none := by
  constructor <;> simp [call]

def unsalted (w : Bool) : Tree Bool Bool Bool 1 :=
  .ask .renew w (fun b => .done b)

def unsaltedObserver : TwoPhase Bool Bool Bool Bool 1 1 where
  before := .ask .base false (fun b => .done b)
  after := fun pi previous => .skip (.done (decide (pi = previous)))

theorem unsalted_pre_mass :
    mass weight (PreAny (∅ : Finset Bool) (fun _ : Unit => unsalted false)
      unsaltedObserver) = 1 := by
  have he (x : Space Bool Bool Unit 1) :
      PreAny ∅ (fun _ : Unit => unsalted false) unsaltedObserver x := by
    refine ⟨false, ?_, ?_⟩
    · simp [freshRun, unsalted, fresh]
    · simp [firstSet, firstCache, unsaltedObserver, eager]
  rw [weight_uniform]
  simp [mass, uniform, he]

/-- Identical published answers at the two witness addresses force empty det.
Trying to program both possible addresses violates exact executed-read coverage. -/
theorem unsalted_det_empty (mark : Bool → Bool → Prop) (det : Bool → Bool → Option Bool)
    (h : ∀ w, B1 ∅ (unsalted w) mark det) : ∀ pi a, det pi a = none := by
  intro pi a
  let sigma : ↥(∅ : Finset Bool) → Bool := fun _ => false
  let u : Fin 1 → Bool := fun _ => pi
  cases a with
  | false =>
    cases hd : det pi false with
    | none => rfl
    | some b =>
      have hc := ((h true).coverage sigma u false b).mp (by
        simpa [unsalted, fresh, u] using hd)
      simpa [unsalted, fresh] using hc.2
  | true =>
    cases hd : det pi true with
    | none => rfl
    | some b =>
      have hc := ((h false).coverage sigma u true b).mp (by
        simpa [unsalted, fresh, u] using hd)
      simpa [unsalted, fresh] using hc.2

/-- This is the exact worst-allocation RHS, not a new security instantiation. -/
theorem numeric_rhs_identity (q : ℕ) :
    (327022704349516 : ℚ) / ((2 : ℚ)^256 - 1) +
      (0 : ℚ) * 25574312 / ((2 : ℚ)^256 - 1) +
      (q : ℚ) * 25574312 * 9 / ((2 : ℚ)^256 - 1) +
      8 * (1088 * PTOP.SpecBound.aQ) = PTOP.SpecBound.numericBudget q := by
  unfold PTOP.SpecBound.numericBudget
  ring

#print axioms public_cardinality
#print axioms public_dimension_min
#print axioms passing_field_min
#print axioms empty_success_fibres_balanced
#print axioms bit_requires_large_error
#print axioms all_stop_mass
#print axioms stop_bound_requires_one
#print axioms retry_attack_outputs
#print axioms unsalted_pre_mass
#print axioms unsalted_det_empty
#print axioms numeric_rhs_identity
end PTOP.SpecToy
