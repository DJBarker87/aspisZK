import T1AssemblyPivot

/-! One bounded prove call. Indices are zero based internally: `i` displays
attempt `i.val + 1`. Refusal and failure values never enter the publication. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.CallLawPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

abbrev Publication (O : Type*) (K : ℕ) := Option (Fin K × O)
def K : ℕ := 8

section Generic
variable {O X : Type*} [Fintype O] [Fintype X] [Nonempty X]

def rho (w : O → ℚ) (refuse : O → Prop) : ℚ := mass w refuse

/-- Explicit geometric law, with no witness parameter. -/
def callLaw (w : O → ℚ) (refuse : O → Prop) (n : ℕ) : Publication O n → ℚ
  | none => rho w refuse ^ n
  | some (i,o) => if refuse o then 0 else rho w refuse ^ i.val * w o

/-- A refused attempt pivot contributes no value; only the successful index is visible. -/
def call (f : X → O) (refuse : O → Prop) :
    (n : ℕ) → (Fin n → X) → Publication O n
  | 0, _ => none
  | n+1, t => if refuse (f (t 0)) then
      (call f refuse n (Fin.tail t)).map (fun z => (z.1.succ,z.2))
    else some (0, f (t 0))

lemma average_add {Y : Type*} [Fintype Y] (f g : Y → ℚ) :
    average (fun y => f y + g y) = average f + average g := by
  simp [average, Finset.sum_add_distrib, add_div]
lemma average_mul {Y : Type*} [Fintype Y] (a : ℚ) (f : Y → ℚ) :
    average (fun y => a * f y) = a * average f := by
  simp [average, ← Finset.mul_sum]; ring

lemma average_mul_right {Y : Type*} [Fintype Y] (f : Y → ℚ) (a : ℚ) :
    average (fun y => f y * a) = average f * a := by
  simp only [average, ← Finset.sum_mul]
  ring

lemma mass_atom {Y : Type*} [Fintype Y] (w : Y → ℚ) (z : Y) :
    mass w (fun x => x = z) = w z := by
  unfold mass
  calc
    _ = if z = z then w z else 0 := Finset.sum_eq_single z
      (fun b _ hb => if_neg hb)
      (fun hz => False.elim (hz (Finset.mem_univ z)))
    _ = _ := if_pos rfl

lemma accepted_mass (w : O → ℚ) (r : O → Prop) (ht : ∑ o, w o = 1) :
    (∑ o, if r o then 0 else w o) = 1 - rho w r := by
  have h : (∑ o, if r o then 0 else w o) + rho w r = 1 := by
    rw [rho, mass, ← Finset.sum_add_distrib, ← ht]
    apply Finset.sum_congr rfl
    intro o _; split_ifs <;> simp
  linarith

theorem callLaw_probability (w : O → ℚ) (r : O → Prop)
    (hn : ∀ o, 0 ≤ w o) (ht : ∑ o, w o = 1) (n : ℕ) :
    (∀ z, 0 ≤ callLaw w r n z) ∧ (∑ z, callLaw w r n z = 1) := by
  have hr : 0 ≤ rho w r := mass_nonneg w hn r
  refine ⟨?_, ?_⟩
  · intro z; cases z with
    | none => exact pow_nonneg hr _
    | some z => exact ite_nonneg (le_refl 0) (mul_nonneg (pow_nonneg hr _) (hn z.2))
  · have geom (n : ℕ) : rho w r ^ n +
        (∑ i : Fin n, rho w r ^ i.val * (1 - rho w r)) = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, pow_succ]
        simp_rw [show ∀ i : Fin n, rho w r ^ i.val * rho w r * (1 - rho w r) =
          rho w r * (rho w r ^ i.val * (1 - rho w r)) by intro i; ring]
        rw [← Finset.mul_sum]
        nlinarith [ih]
    rw [Fintype.sum_option]
    simp only [callLaw, Fintype.sum_prod_type]
    have hh (i : Fin n) : (∑ o, if r o then (0:ℚ) else rho w r ^ i.val * w o) =
        rho w r ^ i.val * (1 - rho w r) := by
      rw [← accepted_mass w r ht, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _; split_ifs <;> simp
    simp_rw [hh]
    exact geom n

/-- Exact finite-product calculation; the per-attempt pivot equality is discharged
by `attempt_public_law` in the specification instance below. -/
theorem call_product (f : X → O) (r : O → Prop) (n : ℕ) :
    push uniform (call f r n) = callLaw (push uniform f) r n := by
  induction n with
  | zero =>
    funext z; cases z with
    | none => simp [push, mass_uniform_average, call, callLaw, average_const]
    | some z => exact Fin.elim0 z.1
  | succ n ih =>
    funext z
    rw [push, mass_uniform_average, average_tape_succ]
    cases z with
    | none =>
      have htail : average (fun t : Fin n → X =>
          if call f r n t = none then (1:ℚ) else 0) = rho (push uniform f) r ^ n := by
        have hi := congrFun ih none
        simp only [push, mass_uniform_average, callLaw] at hi
        convert hi using 1
        apply congrArg average
        funext t
        split_ifs <;> rfl
      simp only [call, Fin.cons_zero, Fin.tail_cons]
      have he (x : X) : average (fun t : Fin n → X =>
          if (if r (f x) then (call f r n t).map (fun z => (z.1.succ,z.2))
            else some (0,f x)) = none then (1:ℚ) else 0) =
          (if r (f x) then 1 else 0) * rho (push uniform f) r ^ n := by
        by_cases hx : r (f x) <;> simp [hx, htail, average_const]
      simp_rw [he]
      rw [show average (fun x : X => (if r (f x) then (1:ℚ) else 0) *
          rho (push uniform f) r ^ n) =
          average (fun x : X => if r (f x) then (1:ℚ) else 0) * rho (push uniform f) r ^ n by
            exact average_mul_right _ _]
      rw [← mass_uniform_average, ← push_event]
      simp [callLaw, rho, pow_succ, mul_comm]
    | some z =>
      rcases z with ⟨i,o⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [call, Fin.cons_zero, Fin.tail_cons]
        have he (x : X) : average (fun t : Fin n → X =>
            if (if r (f x) then (call f r n t).map (fun z => (z.1.succ,z.2))
              else some (0,f x)) = some (0,o) then (1:ℚ) else 0) =
            if r o then 0 else if f x = o then 1 else 0 := by
          by_cases hx : r (f x)
          · have hn : f x ≠ o ∨ r o := by
              by_cases h : f x = o
              · exact Or.inr (h ▸ hx)
              · exact Or.inl h
            rcases hn with hn | hn <;>
              simp [hx, hn, Option.map_eq_some_iff, Fin.succ_ne_zero, average_const]
          · by_cases ho : f x = o <;> simp_all [average_const]
        simp_rw [he]
        by_cases ho : r o <;> simp [ho, callLaw, push, mass_uniform_average, average_const]
      · have htail : average (fun t : Fin n → X =>
            if call f r n t = some (j,o) then (1:ℚ) else 0) =
            callLaw (push uniform f) r n (some (j,o)) := by
          have hi := congrFun ih (some (j,o))
          simp only [push, mass_uniform_average] at hi
          convert hi using 1
          apply congrArg average
          funext t
          split_ifs <;> rfl
        simp only [call, Fin.cons_zero, Fin.tail_cons]
        have he (x : X) : average (fun t : Fin n → X =>
            if (if r (f x) then (call f r n t).map (fun z => (z.1.succ,z.2))
              else some (0,f x)) = some (j.succ,o) then (1:ℚ) else 0) =
            (if r (f x) then 1 else 0) * callLaw (push uniform f) r n (some (j,o)) := by
          by_cases hx : r (f x)
          · simpa [hx, Option.map_eq_some_iff, Prod.ext_iff] using htail
          · simp [hx, Ne.symm (Fin.succ_ne_zero _), average_const]
        simp_rw [he]
        rw [show average (fun x : X => (if r (f x) then (1:ℚ) else 0) *
            callLaw (push uniform f) r n (some (j,o))) =
            average (fun x : X => if r (f x) then (1:ℚ) else 0) *
              callLaw (push uniform f) r n (some (j,o)) by
                exact average_mul_right _ _]
        rw [← mass_uniform_average, ← push_event]
        by_cases ho : r o <;> simp [callLaw, ho, rho, pow_succ]; ring

lemma call_congr_off (f g : X → O) (r : O → Prop) (bad : X → Prop)
    (off : ∀ x, ¬bad x → f x = g x) (n : ℕ) (t : Fin n → X)
    (h : ¬ ∃ i, bad (t i)) : call f r n t = call g r n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ¬bad (t 0) := fun hx => h ⟨0,hx⟩
    have ht : ¬ ∃ i, bad (Fin.tail t i) := fun ⟨i,hi⟩ => h ⟨i.succ,hi⟩
    simp only [call, off _ h0]
    rw [ih (Fin.tail t) ht]

lemma coordinate_mass (bad : X → Prop) (n : ℕ) (i : Fin n) :
    mass uniform (fun t : Fin n → X => bad (t i)) = mass uniform bad := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [mass_uniform_average, average_tape_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, average_const]
      exact (mass_uniform_average bad).symm
    · simp only [Fin.cons_succ]
      rw [← mass_uniform_average, ih, average_const]

/-- Coupling on the original independent tapes; no success conditioning. -/
theorem call_coupling (f g : X → O) (r : O → Prop) (bad : X → Prop)
    (off : ∀ x, ¬bad x → f x = g x) (eps : ℚ)
    (bound : mass uniform bad ≤ eps) (n : ℕ) :
    Near (push uniform (call f r n)) (callLaw (push uniform g) r n) (n * eps) := by
  rw [← call_product g r n]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => ∃ i, bad (t i))
  · exact call_congr_off f g r bad off n
  · calc
      _ ≤ ∑ i : Fin n, mass uniform (fun t : Fin n → X => bad (t i)) :=
        mass_exists_le uniform uniform_nonneg _
      _ ≤ ∑ _i : Fin n, eps := Finset.sum_le_sum (fun i _ => by rw [coordinate_mass]; exact bound)
      _ = n * eps := by simp
end Generic
section Specification
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq)

variable (cOf : TC → C) (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)
local notation "r" => (fun o : O => o = failed ∨ o = refused)
local notation "w" => attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
local notation "base" => attempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
local notation "stopped" => stoppedAttempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
variable
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})

include degree aBalanced bBalanced

/-- The geometric public call law pivot specializes directly to the public attempt pivot law. -/
theorem call_public_baseline (T : Columns F n)
    (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    push uniform (call (base T) r fuel) = callLaw w r fuel := by
  rw [call_product, attempt_public_law pivot aSource bSource terminal issued cOf aOf bOf
    publishOut failed refused degree aBalanced bBalanced T valid]

/-- The union of K private-stop cells costs at most K times the original
challenge mass. Refused attempts have no publication component. -/
theorem call_near_public (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ eps)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    Near (push uniform (call (stopped stop T) r fuel)) (callLaw w r fuel) (fuel * eps) := by
  rw [← attempt_public_law pivot aSource bSource terminal issued cOf aOf bOf
    publishOut failed refused degree aBalanced bBalanced T valid]
  apply call_coupling _ _ r (fun t => stop T (cOf t.1))
  · intro t ht; simp [stoppedAttempt, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop T (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop T (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average, ← push_event]
    exact stopBound T valid

/-- Zero private-stop mass gives the exact call law, including exhaustion. -/
theorem call_public_law (stop : Columns F n → C → Prop)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ 0)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    push uniform (call (stopped stop T) r fuel) = callLaw w r fuel := by
  have h := call_near_public pivot aSource bSource terminal issued cOf aOf bOf publishOut
    failed refused degree aBalanced bBalanced stop 0 stopBound T valid fuel
  funext z
  have hz := h (fun x => x = z)
  rw [mass_atom, mass_atom] at hz
  have hz0 : |push uniform (call (stopped stop T) r fuel) z - callLaw w r fuel z| ≤ 0 := by
    simpa only [mul_zero] using hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz0)
theorem specification_callLaw_probability (T : Columns F n)
    (valid : specValid pivot aSource bSource terminal issued T) (fuel : ℕ) :
    (∀ z, 0 ≤ callLaw w r fuel z) ∧ (∑ z, callLaw w r fuel z = 1) := by
  have hp := attemptLaw_probability pivot aSource bSource terminal issued cOf aOf bOf
    publishOut failed refused degree aBalanced bBalanced T valid
  exact callLaw_probability w r hp.1 hp.2 fuel
end Specification
theorem call_T1Approx
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (attemptLaw pivot aSource bSource terminal (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  intro T ht sigma e
  have h := call_near_public pivot aSource bSource terminal (issued sigma) (cOf sigma)
    (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
    (degree sigma) (aBalanced sigma) (bBalanced sigma) (stop sigma) eps (stopBound sigma)
    T (validSpec T ht sigma) K e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : Fin K → AttemptTape TC TA TB TR =>
        e (call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
            (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : Fin K → AttemptTape TC TA TB TR => if e
        (call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K t) then 1 else 0)
  rw [transport]
  exact h

theorem call_privacy_chain
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (S : Finset Addr) (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, specValid pivot aSource bSource terminal (issued sigma) T)
    (eps : ℚ)
    (stopBound : ∀ sigma T, specValid pivot aSource bSource terminal (issued sigma) T →
      mass (push uniform (cOf sigma)) (stop sigma T) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (attemptLaw pivot aSource bSource terminal (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family T) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family T) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family T) det (d z.1) z.2) + K * eps := by
  dsimp only
  apply privacy_chain_approx S family valid _ mark det (K * eps) _ b1 ow how total
  exact call_T1Approx S pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
    stop family valid split factor degree aBalanced bBalanced validSpec eps stopBound

/-- Numeric remark for K=8, eps=1088*a_Q, p=2^31-1.
Here ceil(2^256/p^4) = 5444517880876220229045745149051146347265; the rational below is 8704*a_Q. -/
theorem call_error_numeric :
    (92556803974895743893777667533869487903505 : ℚ) / 226156424291633194186662080095093570025917938800079226639565593765455331328 < 1 / (2 : ℚ)^110 := by
  norm_num

set_option pp.deepTerms true
set_option pp.maxSteps 100000
#check @callLaw
#check @call_public_law
#check @call_near_public
#check @call_T1Approx
#check @call_privacy_chain
#print axioms call_error_numeric
#print axioms specification_callLaw_probability
#print axioms callLaw_probability
#print axioms call_product
#print axioms call_coupling
#print axioms call_public_baseline
#print axioms call_public_law
#print axioms call_near_public
#print axioms call_T1Approx
#print axioms call_privacy_chain
end PTOP.CallLawPivot
