import SpecAttemptPivot
import PrivacyGame5

/-! T1 assembly for one proof. Authored mathematics; no concrete program or
source attachment. All randomness is a finite independent product. -/
noncomputable section
open Classical
open scoped BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
namespace PTOP.T1AssemblyPivot
open PTOP.SpecAttemptPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.SpecAttempt (Public)
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq

section Field
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq)

/-- Arbitrary challenge weights. The support pivot and all weights are witness-free. -/
def publicLaw (wc : C → ℚ)
    (o : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i : C, wc i * if specPass pivot aSource bSource (issued i) then
    (∑ y ∈ support pivot terminal (issued i), if publish pivot issued i y = o then (1:ℚ) else 0) /
      (support pivot terminal (issued i)).card
    else if none = o then 1 else 0

theorem publicLaw_none (wc : C → ℚ) :
    publicLaw pivot aSource bSource terminal issued wc none =
      ∑ i, if specPass pivot aSource bSource (issued i) then 0 else wc i := by
  unfold publicLaw
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : specPass pivot aSource bSource (issued i) <;> simp [hp, publish]

set_option maxHeartbeats 800000 in
theorem spec_public_sampler_weighted
    (wc : C → ℚ)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = wc i *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) :
    law pivot aSource bSource terminal issued joint T = publicLaw pivot aSource bSource terminal issued wc := by
  funext o
  unfold law publicLaw
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [productLaw T valid]
  by_cases hp : specPass pivot aSource bSource (issued i)
  · simp only [obs, hp, ↓reduceIte]
    have hu := uniform_support (value pivot aSource bSource terminal (issued i) T)
      (support pivot terminal (issued i))
      ((Triangular.coset (sM pivot bSource (issued i)).ker 0).card *
        (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
      (fun y => by
        convert spec_count pivot aSource bSource terminal (issued i) (degree i) T (valid i) hp y using 1
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · by_cases hy : y ∈ support pivot terminal (issued i) <;> simp only [hy, ↓reduceIte])
      (fun y => if publish pivot issued i y = o then 1 else 0)
    rw [Fintype.card_prod, Nat.cast_mul] at hu
    rw [← hu]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp <;> ring
  · simp only [obs, hp, ↓reduceIte]
    have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ho : (none : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
    · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · simp [ho]

theorem spec_field_privacy_weighted
    (wc : C → ℚ) (_nonneg : ∀ c, 0 ≤ wc c) (_total : ∑ c, wc c = 1)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, specValid pivot aSource bSource terminal issued T →
      ∀ i p, joint T i p = wc i * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T T' : Columns F n)
    (valid : specValid pivot aSource bSource terminal issued T)
    (valid' : specValid pivot aSource bSource terminal issued T') :
    law pivot aSource bSource terminal issued joint T = law pivot aSource bSource terminal issued joint T' := by
  exact (spec_public_sampler_weighted pivot aSource bSource terminal issued wc degree joint
    productLaw T valid).trans
    (spec_public_sampler_weighted pivot aSource bSource terminal issued wc degree joint productLaw T' valid').symm
end Field

section FiniteLaws
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def push (w : X → ℚ) (f : X → Y) (y : Y) : ℚ := mass w (fun x => f x = y)
def expect (w : X → ℚ) (g : X → ℚ) : ℚ := ∑ x, w x * g x

/-- Max-event total-variation bound; for probability laws this is TV ≤ eps. -/
def Near (w v : X → ℚ) (eps : ℚ) : Prop :=
  ∀ e : X → Prop, |mass w e - mass v e| ≤ eps

theorem push_event (w : X → ℚ) (f : X → Y) (e : Y → Prop) :
    mass (push w f) e = mass w (fun x => e (f x)) := by
  symm
  exact mass_map w f e

theorem expect_map (w : X → ℚ) (f : X → Y) (g : Y → ℚ) :
    expect w (fun x => g (f x)) = expect (push w f) g := by
  unfold expect push mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem expect_uniform (g : X → ℚ) : expect uniform g = average g := by
  simp only [expect, uniform, average, div_eq_mul_inv, ← Finset.mul_sum]
  ring

theorem push_total [Nonempty X] (f : X → Y) : ∑ y, push uniform f y = 1 := by
  have h := expect_map uniform f (fun _ => 1)
  rw [expect_uniform, average_const] at h
  simpa [expect] using h.symm

theorem push_nonneg (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (f : X → Y) :
    ∀ y, 0 ≤ push w f y := fun y => mass_nonneg w hw _

theorem uniform_nonneg : ∀ x : X, (0:ℚ) ≤ uniform x :=
  fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem mean_map (f : X → Y) (g : Y → ℚ) :
    average (fun x => g (f x)) = ∑ y, push uniform f y * g y := by
  rw [← expect_uniform, expect_map]; rfl

theorem push_atom (f : X → Y) (y : Y) :
    push uniform f y = (Nat.card {x // f x = y} : ℚ) / Fintype.card X := by
  simp [push, mass, uniform, ← Finset.sum_filter, Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_mul_inv]

/-- Equinumerous success fibres allow exhaustion, including success mass zero.
MaskSampler.rejection_equal supplies exactly `balanced` for its `out` map;
rejection_failure identifies its witness-free exhaustion fibre. -/
theorem sampler_mean {A : Type*} [Fintype A] [Nonempty A] [Nonempty X]
    (f : X → Option A)
    (balanced : ∀ a b, Nat.card {x // f x = some a} =
      Nat.card {x // f x = some b}) (z : ℚ) (g : A → ℚ) :
    average (fun x => (f x).elim z g) =
      push uniform f none * z + (1 - push uniform f none) * average g := by
  let a₀ : A := Classical.choice inferInstance
  have hc (a : A) : push uniform f (some a) = push uniform f (some a₀) := by
    simpa only [push_atom] using congrArg (fun k : ℕ => (k:ℚ) / Fintype.card X) (balanced a a₀)
  have ht := push_total f
  simp only [Fintype.sum_option, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  rw [mean_map f (fun o => o.elim z g)]
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, hc]
  rw [← Finset.mul_sum]
  have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average
  field_simp
  nlinarith [congrArg (fun q : ℚ => q * ∑ a, g a) ht]

/-- Coupling bound charged on the original sample space. -/
theorem near_coupling (w : X → ℚ) (hw : ∀ x, 0 ≤ w x)
    (f g : X → Y) (bad : X → Prop) (off : ∀ x, ¬bad x → f x = g x)
    (eps : ℚ) (bound : mass w bad ≤ eps) : Near (push w f) (push w g) eps := by
  intro e
  rw [push_event, push_event]
  exact (common_bound w hw _ _ bad (fun x hx => by rw [off x hx])).trans bound
end FiniteLaws

/-- Convert the sampler's standalone equivalence to the Mathlib interface. -/
def samplerEquiv {X Y : Type} (e : MaskSampler.Equiv X Y) : _root_.Equiv X Y where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv

theorem rejection_balanced {A R : Type} {k : ℕ} (a b : A) :
    Nat.card {t : MaskSampler.Tape A R k // MaskSampler.out t = some a} =
      Nat.card {t : MaskSampler.Tape A R k // MaskSampler.out t = some b} := by
  exact Nat.card_congr (samplerEquiv (MaskSampler.rejection_equal a b))

theorem exhaustion_count {A R : Type} {k : ℕ} :
    Nat.card {t : MaskSampler.Tape A R k // MaskSampler.out t = none} =
      Nat.card (Fin k → R) := by
  exact Nat.card_congr (samplerEquiv MaskSampler.rejection_failure)

def indicator (p : Prop) : ℚ := if p then 1 else 0

section Attempt
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq)

local instance fieldOutputFinite : Fintype (Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance
/-- An expectation version of the weighted field law. -/
theorem field_expect (wc : C → ℚ)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T)
    (g : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    (∑ c, wc c * average (fun p : A × B => g (obs pivot aSource bSource terminal issued T c p.1 p.2))) =
      expect (publicLaw pivot aSource bSource terminal issued wc) g := by
  let joint : Columns F n → C → A × B → ℚ := fun _ c _ =>
    wc c * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ))
  rw [← spec_public_sampler_weighted pivot aSource bSource terminal issued wc degree joint
    (fun _ _ _ _ => rfl) T valid]
  unfold expect law
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [average, Fintype.card_prod, Nat.cast_mul, joint]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul]
  simp
  ring

variable (cOf : TC → C) (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)

abbrev AttemptTape (TC TA TB TR : Type*) := TC × (TA × (TB × TR))

/-- Only these four channels are read. Concrete disjoint slot sets and channel
factorisation of the program are separate instantiation obligations. -/
def attempt (T : Columns F n) (t : AttemptTape TC TA TB TR) : O :=
  (aOf t.2.1).elim failed (fun a => (bOf t.2.2.1).elim failed (fun b =>
    (obs pivot aSource bSource terminal issued T (cOf t.1) a b).elim refused
      (fun y => publishOut y t.2.2.2)))

def successMass : ℚ := (1 - push uniform aOf none) * (1 - push uniform bOf none)

/-- Explicit public law: sampler exhaustion plus public field law pivot and the
independent public remainder. No trace/witness argument occurs here. -/
def attemptLaw (o : O) : ℚ :=
  (1 - successMass aOf bOf) * (if failed = o then 1 else 0) +
  successMass aOf bOf * expect
    (publicLaw pivot aSource bSource terminal issued (push uniform cOf))
    (fun x => average (fun r : TR =>
      if x.elim refused (fun y => publishOut y r) = o then 1 else 0))

/-- Exact tape law, with unconditioned failure mass retained. -/
theorem attempt_public_law
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) :
    push uniform (attempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused T) =
      attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused := by
  funext o
  rw [push, mass_uniform_average]
  unfold attemptLaw
  rw [← field_expect pivot aSource bSource terminal issued (push uniform cOf) degree T valid]
  rw [← mean_map cOf]
  change average (fun t : AttemptTape TC TA TB TR => indicator
    (attempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused T t = o)) = _
  simp only [average_prod]
  change average (fun c : TC => average (fun ta : TA => average (fun tb : TB => average
    (fun r : TR => indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
      (obs pivot aSource bSource terminal issued T (cOf c) a b).elim refused
        (fun y => publishOut y r))) = o))))) = _
  have ra (c : TC) :
      average (fun ta : TA => average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obs pivot aSource bSource terminal issued T (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o)))) =
      (1-successMass aOf bOf) * indicator (failed=o) +
      successMass aOf bOf * average (fun p : A × B => average (fun r : TR =>
        indicator ((obs pivot aSource bSource terminal issued T (cOf c) p.1 p.2).elim refused
          (fun y => publishOut y r) = o))) := by
    have moveA : ∀ ta : TA, average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obs pivot aSource bSource terminal issued T (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o))) =
        (aOf ta).elim (indicator (failed=o)) (fun a => average (fun tb : TB =>
          (bOf tb).elim (indicator (failed=o)) (fun b => average (fun r : TR =>
            indicator ((obs pivot aSource bSource terminal issued T (cOf c) a b).elim refused
              (fun y => publishOut y r) = o))))) := by
      intro ta
      cases aOf ta with
      | none => simp only [Option.elim_none, average_const]
      | some a =>
        simp only [Option.elim_some]
        apply congrArg average; funext tb
        cases bOf tb <;> simp only [Option.elim_none, Option.elim_some, average_const]
    simp_rw [moveA]
    rw [sampler_mean aOf aBalanced]
    simp_rw [sampler_mean bOf bBalanced]
    simp only [average_prod]
    unfold average successMass
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hn : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    <;> ring
  simp_rw [ra]
  simp only [average_prod]
  unfold average
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hn : (Fintype.card TC : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold indicator
  field_simp
  <;> ring

/-- Helper poles are an honest witness-dependent stop, mapped to refusal. -/
def stoppedAttempt (stop : Columns F n → C → Prop) (T : Columns F n)
    (t : AttemptTape TC TA TB TR) : O :=
  if (aOf t.2.1).isSome ∧ (bOf t.2.2.1).isSome ∧ stop T (cOf t.1) then refused else
    attempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused T t

/-- The stop costs at most its challenge mass, in max-event TV.
The bound is uniform over valid traces and contains no observer. -/
theorem attempt_near_public
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (stop : Columns F n → C → Prop) (eps : ℚ)
    (stopBound : ∀ T, specValid pivot aSource bSource terminal issued T →
      mass (push uniform cOf) (stop T) ≤ eps)
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) :
    Near (push uniform (stoppedAttempt pivot aSource bSource terminal issued cOf aOf bOf
      publishOut failed refused stop T))
      (attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused) eps := by
  rw [← attempt_public_law pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
    degree aBalanced bBalanced T valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop T (cOf t.1))
  · intro t ht; simp [stoppedAttempt, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop T (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop T (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average, ← push_event]
    exact stopBound T valid
/-- The explicit public attempt pivot law pivot is a probability law pivot on valid inputs. -/
theorem attemptLaw_probability
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T) :
    (∀ o, 0 ≤ attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused o) ∧
      (∑ o, attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused o = 1) := by
  rw [← attempt_public_law pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
    degree aBalanced bBalanced T valid]
  exact ⟨push_nonneg uniform uniform_nonneg _, push_total _⟩

/-- Independent retry composition, including all refused markers and exhaustion.
Set fuel=8. `collapse` is public and must map every retry-triggering error to none.
This is the retryMass model; program attachment of fresh attempts remains separate. -/
theorem retry_public {H : Type*} [Fintype H]
    (collapse : O → Option H)
    (degree : ∀ i, terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (T : Columns F n) (valid : specValid pivot aSource bSource terminal issued T)
    (k fuel : ℕ) (v : EndCertified.RetryView H) :
    EndCertified.retryMass (fun _ T => push
      (push uniform (attempt pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused T)) collapse)
      T k fuel v =
    EndCertified.retryMass (fun _ (_ : Unit) => push
      (attemptLaw pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused) collapse)
      () k fuel v := by
  have he := attempt_public_law pivot aSource bSource terminal issued cOf aOf bOf publishOut failed refused
    degree aBalanced bBalanced T valid
  induction fuel generalizing k v with
  | zero => cases v <;> rfl
  | succ fuel ih =>
    cases v with
    | exhausted => rfl
    | accepted h => simp only [EndCertified.retryMass, he]
    | refused rest => simp only [EndCertified.retryMass, he, ih]

end Attempt

section ApproxGame
variable {A B Pi R : Type*} [Fintype A] [Fintype B] [Nonempty B] [Fintype Pi]

/-- Approximate T1 is conditional on every shared assignment and quantified
before observers. It speaks only about the publication law. -/
def T1Approx {C W : Type*} [Fintype C] {N} (S : Finset A)
    (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (eps : ℚ) : Prop :=
  ∀ w, valid w → ∀ sigma, Near
    (push (uniform (X:=Tape B C N))
      (fun z => (fresh S (family w z.1) (fun _ => none) z.2 sigma).output)) (pub sigma) eps

theorem weighted_abs_bound {X : Type*} [Fintype X]
    (w f : X → ℚ) (nonneg : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (eps : ℚ) (bound : ∀ x, |f x| ≤ eps) : |∑ x, w x * f x| ≤ eps := by
  calc
    _ ≤ ∑ x, |w x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, w x * eps := by
      apply Finset.sum_le_sum; intro x _
      rw [abs_mul, abs_of_nonneg (nonneg x)]
      exact mul_le_mul_of_nonneg_left (bound x) (nonneg x)
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]

/-- B1 already makes det a function of pi. At each fixed H the entire G3
view is therefore postprocessing of pi, with no tape remaining in it. -/
theorem hop34_approx {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (eps : ℚ) (t1 : T1Approx S family valid pub eps)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (w : W) (hw : valid w) (d : TwoPhase A B Pi R Q1 Q2) :
    |mass weight (fun x => G3 S (family w) det d x = true) -
      mass (idealW S pub) (fun x => G4 det d x = true)| ≤ eps := by
  rw [weight, mass_product, mass_kernel, ← Finset.sum_sub_distrib]
  have total : ∑ h : A → B, uniform h = 1 := by
    have he := average_const (X:=A → B) (1:ℚ)
    simpa [average, uniform, div_eq_mul_inv] using he
  simp_rw [← mul_sub]
  apply weighted_abs_bound uniform _ uniform_nonneg total eps
  intro h
  have he := t1 w hw (sharedContext S h) (fun pi => G4 det d (h,pi) = true)
  rw [push_event] at he
  convert he using 2
  congr 1
  apply congrArg (mass uniform)
  funext z
  apply propext
  have hh := removed_programmed S (family w) mark det (b1 w hw) (h,z)
  have ho : G3 S (family w) det d (h,z) =
      G4 det d (h,(fresh S (family w z.1) (fun _ => none) z.2 (sharedContext S h)).output) := by
    exact congrArg (fun oracle => real (d.after (freshRun S (family w) (h,z)).output
      (real d.before h)) oracle) hh
  rw [ho]

theorem privacy_chain_approx_at {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (eps : ℚ) (t1 : T1Approx S family valid pub eps)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (w : W) (hw : valid w) (d : TwoPhase A B Pi R Q1 Q2) :
    |mass weight (fun x => G0 (family w) d x = true) -
      mass (idealW S pub) (fun x => G4 det d x = true)| ≤
      mass weight (Alias S (family w)) + mass weight (PreAny S (family w) d) +
        mass weight (Hit S (family w) det d) + eps := by
  rw [hop01 S (family w) d]
  have h12 := common_bound weight weight_nonneg
    (fun x => G1 S (family w) d x = true) (fun x => G2 S (family w) d x = true)
    (fun x => Alias S (family w) x ∨ PreAny S (family w) d x)
    (fun x hx => by rw [hop12_point S (family w) d x hx])
  have h23 := common_bound weight weight_nonneg
    (fun x => G2 S (family w) d x = true) (fun x => G3 S (family w) det d x = true)
    (Hit S (family w) det d)
    (fun x hx => by rw [hop23_point S (family w) det d x hx])
  have h34 := hop34_approx S family valid pub mark det eps t1 b1 w hw d
  have hbad := mass_union weight weight_nonneg (Alias S (family w)) (PreAny S (family w) d)
  have ht := abs_sub_le
    (mass weight (fun x => G1 S (family w) d x = true))
    (mass weight (fun x => G2 S (family w) d x = true))
    (mass (idealW S pub) (fun x => G4 det d x = true))
  have hu := abs_sub_le
    (mass weight (fun x => G2 S (family w) d x = true))
    (mass weight (fun x => G3 S (family w) det d x = true))
    (mass (idealW S pub) (fun x => G4 det d x = true))
  linarith

/-- Randomized observers have a probability law: positivity alone, as in the
exact chain, would yield eps * sum ow rather than eps. -/
theorem privacy_chain_approx {C W O : Type*} [Fintype C] [Nonempty C] [Fintype O] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (eps : ℚ) (t1 : T1Approx S family valid pub eps)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    ∀ w, valid w → ∀ d : O → TwoPhase A B Pi R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family w) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family w) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family w) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family w) det (d z.1) z.2) + eps := by
  intro w hw d
  simp only [mass_product]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ o, |ow o * mass weight (fun x => G0 (family w) (d o) x = true) -
        ow o * mass (idealW S pub) (fun x => G4 det (d o) x = true)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o, ow o * (mass weight (Alias S (family w)) +
        mass weight (PreAny S (family w) (d o)) + mass weight (Hit S (family w) det (d o)) + eps) := by
      apply Finset.sum_le_sum; intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (how o)]
      exact mul_le_mul_of_nonneg_left
        (privacy_chain_approx_at S family valid pub mark det eps t1 b1 w hw (d o)) (how o)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
end ApproxGame

/-- Zero error recovers the game's exact T1, with its original quantifiers. -/
theorem T1Approx_zero {A B Pi C W : Type*} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype Pi] [Fintype C] {N} (S : Finset A)
    (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (t1 : T1Approx S family valid pub 0) :
    T1 S family valid pub := by
  intro w hw sigma pi
  have he := t1 w hw sigma (fun x => x = pi)
  rw [push_event] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

/-- Assembly interface for an actual fresh Tree. The public split is an
explicit uniform product-tape equivalence, and factorisation is pointwise
program bookkeeping, not a publication-law pivot or observer-view hypothesis.
Parameters may depend on the public shared assignment sigma. -/
theorem assembly_T1Approx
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
    (family : Columns F n → PC → Tree Addr Ans Pi N) (valid : Columns F n → Prop)
    (split : ∀ sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (AttemptTape TC TA TB TR))
    (factor : ∀ T, valid T → ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T (split sigma z))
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
      attemptLaw pivot aSource bSource terminal (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)) eps := by
  intro T ht sigma e
  have h := attempt_near_public pivot aSource bSource terminal (issued sigma) (cOf sigma)
    (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
    (degree sigma) (aBalanced sigma) (bBalanced sigma) (stop sigma) eps (stopBound sigma)
    T (validSpec T ht sigma) e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : AttemptTape TC TA TB TR =>
        e (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
            (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) T (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : AttemptTape TC TA TB TR => if e
        (stoppedAttempt pivot aSource bSource terminal (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) T t) then 1 else 0)
  rw [transport]
  exact h

/-- Small scaling counterexample: a singleton observer coin of weight two
scales a unit distinguishing gap to two. Thus nonnegative weights alone
cannot support pivot the additive-eps statement inherited from the exact chain. -/
theorem observer_weight_counterexample :
    |(∑ _o : Unit, (2:ℚ) * 1) - (∑ _o : Unit, (2:ℚ) * 0)| > (1:ℚ) := by
  norm_num

#check @spec_public_sampler_weighted
#check @attempt_public_law
#check @attempt_near_public
#check @privacy_chain_approx
#check @assembly_T1Approx
#print axioms publicLaw_none
#print axioms spec_public_sampler_weighted
#print axioms spec_field_privacy_weighted
#print axioms rejection_balanced
#print axioms exhaustion_count
#print axioms sampler_mean
#print axioms field_expect
#print axioms attempt_public_law
#print axioms attempt_near_public
#print axioms attemptLaw_probability
#print axioms retry_public
#print axioms hop34_approx
#print axioms privacy_chain_approx
#print axioms T1Approx_zero
#print axioms assembly_T1Approx
#print axioms observer_weight_counterexample
end PTOP.T1AssemblyPivot
