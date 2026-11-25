import T1AssemblyPivot
import TypedSpecPivot
import TypedCallPivot
import ComposeInterface14m
import ComposeStatementP
import MaskValidity3
import MaskValidity3Pivot
/- Pass 36 pivot port of lean/CausalWitness20.lean (sha256 9fa9dec5b49a7a04): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof challenge-indexed witness law, for the one-transaction client.
W is fixed as a FUNCTION before challenge sampling, and has no source argument.
The typed field count is reused pointwise, then averaged anew. Agreement with
T0 and early-challenge causality are source-refinement obligations only: neither
is needed for the mathematical law. The original public simulator is reused.
The new top theorem remains conditional on the existing oracle/game obligations;
it does not construct an arithmetic instance or a client privacy result. -/
noncomputable section
open Classical
open scoped BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace PTOP.CausalWitness20P
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.LateRows hiding Endpoints Full Late Originals RepeatEquations Tail URecord aProject bProject balance_a balance_b baseOriginalBatch basePreparedParts baseSevenPrepared batch_functional batch_functional_lift batched batchedLift chartP circleL coefficient columnDot columnDotLift columnRecord column_complete complete_record earlyP endpoints equation_pack extraCoefficients extractU extract_full extract_inject fibreL fibre_lift foldResidual foldResidual_apply fullE fullL fullM fullN fullOffset fullRecord fullRhs fullU fullVP full_complete full_end_count full_end_support full_split functional_expansion functionals hom_two inactiveP injectLane injectU lateMap liftVec lineBasis_lift opened_compensation original_batch originals own_u_zero preparedParts queryOriginals queryOriginals_repeated rawVector raw_mle repeatV repeat_record restV restrict_inject row28_lift row28_zero seven_prepared slotsMap sourceColumns source_u source_value specified_slots transport_equation
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
attribute [local instance] Classical.propDecidable Classical.decEq


open PTOP.TypedAssemblyPivot PTOP.TypedCallPivot PTOP.CallLawPivot PTOP.SpecBoundPivot
section Field
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

/-- No source argument is available to this extension. No restriction on which
public challenge coordinates it reads is needed by the field law. -/
def obs20 (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (i : C) (a : A) (b : B) :=
  obsT pivot base aSource bSource terminal bTyped issued (W i) (hW i) i a b

def valid20 (W : C → Columns F n) : Prop :=
  ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)

def law20 (wc : C → ℚ) (W : C → Columns F n)
    (hW : ∀ i, W i ∈ typedColumns base)
    (o : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) : ℚ :=
  ∑ i, ∑ p : A × B, if obs20 pivot base aSource bSource terminal bTyped issued W hW i p.1 p.2 = o
    then wc i * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)) else 0

set_option maxHeartbeats 800000 in
theorem field_public_law20
    (wc : C → ℚ)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    law20 pivot base aSource bSource terminal bTyped issued wc W hW =
      publicLawT pivot base aSource bSource terminal bTyped issued wc := by
  funext o
  unfold law20 publicLawT
  apply Finset.sum_congr rfl
  intro i _
  unfold obs20
  by_cases hp : specPassT pivot base aSource bSource (issued i) bTyped
  · simp only [obsT, hp, ↓reduceIte]
    have hu := uniform_support (valueT pivot base aSource bSource terminal (issued i) bTyped (W i) (hW i))
      (supportT pivot base terminal (issued i))
      ((Triangular.coset (sMT pivot base bSource (issued i) bTyped).ker 0).card *
        (Triangular.coset ((sE pivot aSource (issued i)).prod (sL pivot aSource (issued i))).ker 0).card)
      (fun y => by
        convert typed_count pivot base aSource bSource terminal (issued i) bTyped aTyped (degree i hp) (W i) (hW i) (valid i hp) hp y using 1
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · by_cases hy : y ∈ supportT pivot base terminal (issued i) <;> simp only [hy, ↓reduceIte])
      (fun y => if publishT pivot base issued i y = o then 1 else 0)
    rw [Fintype.card_prod, Nat.cast_mul] at hu
    rw [← hu]
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp <;> ring
  · simp only [obsT, hp, ↓reduceIte]
    have ha : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hb : (Fintype.card B:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ho : (none : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o
    · simp only [ho, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      field_simp
    · simp [ho]

/-- Both extensions have exactly the same published field-record law. -/
theorem field_privacy20 (wc : C → ℚ)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (W W' : C → Columns F n)
    (hW : ∀ i, W i ∈ typedColumns base) (hW' : ∀ i, W' i ∈ typedColumns base)
    (h : valid20 pivot base aSource bSource terminal bTyped issued W)
    (h' : valid20 pivot base aSource bSource terminal bTyped issued W') :
    law20 pivot base aSource bSource terminal bTyped issued wc W hW =
      law20 pivot base aSource bSource terminal bTyped issued wc W' hW' :=
  (field_public_law20 pivot base aSource bSource terminal bTyped issued wc aTyped degree W hW h).trans
    (field_public_law20 pivot base aSource bSource terminal bTyped issued wc aTyped degree W' hW' h').symm

theorem law_of_fixed20 (wc : C → ℚ) (T : Columns F n) (hT : T ∈ typedColumns base) :
    law20 pivot base aSource bSource terminal bTyped issued wc (fun _ => T) (fun _ => hT) =
    lawT pivot base aSource bSource terminal bTyped issued
      (fun _ c _ => wc c * (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ))) T hT := rfl

end Field

section Attempt
variable {F E A B Ch C TC TA TB TR O : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR] {n m nq : ℕ}
variable (pivot : Fin n → Bool)
variable (base : Subfield F)
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

local instance fieldOutputFinite20 : Fintype (PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) := by
  unfold SpecAttemptPivot.Output SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance
/-- An expectation version of the weighted field law. -/
theorem field_expect20 (wc : C → ℚ)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (g : PTOP.SpecAttemptPivot.Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C) → ℚ) :
    (∑ c, wc c * average (fun p : A × B => g (obs20 pivot base aSource bSource terminal bTyped issued W hW c p.1 p.2))) =
      expect (publicLawT pivot base aSource bSource terminal bTyped issued wc) g := by
  rw [← field_public_law20 pivot base aSource bSource terminal bTyped issued wc aTyped degree W hW valid]
  unfold expect law20
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  simp only [average, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul, zero_mul]
  simp
  ring

variable (cOf : TC → C) (aOf : TA → Option A) (bOf : TB → Option B)
  (publishOut : C × (URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)



/-- Only these four channels are read. Concrete disjoint slot sets and channel
factorisation of the program are separate instantiation obligations. -/
def attempt20 (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (t : AttemptTape TC TA TB TR) : O :=
  (aOf t.2.1).elim failed (fun a => (bOf t.2.2.1).elim failed (fun b =>
    (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf t.1) a b).elim refused
      (fun y => publishOut y t.2.2.2)))


/-- Exact tape law, with unconditioned failure mass retained. -/
theorem attempt_public_law20
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    push uniform (attempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused W hW) =
      attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused := by
  funext o
  rw [push, mass_uniform_average]
  unfold attemptLawT
  rw [← field_expect20 pivot base aSource bSource terminal bTyped issued (push uniform cOf) aTyped degree W hW valid]
  rw [← mean_map cOf]
  change average (fun t : AttemptTape TC TA TB TR => indicator
    (attempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused W hW t = o)) = _
  simp only [average_prod]
  change average (fun c : TC => average (fun ta : TA => average (fun tb : TB => average
    (fun r : TR => indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
      (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) a b).elim refused
        (fun y => publishOut y r))) = o))))) = _
  have ra (c : TC) :
      average (fun ta : TA => average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o)))) =
      (1-successMass aOf bOf) * indicator (failed=o) +
      successMass aOf bOf * average (fun p : A × B => average (fun r : TR =>
        indicator ((obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) p.1 p.2).elim refused
          (fun y => publishOut y r) = o))) := by
    have moveA : ∀ ta : TA, average (fun tb : TB => average (fun r : TR =>
        indicator ((aOf ta).elim failed (fun a => (bOf tb).elim failed (fun b =>
          (obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) a b).elim refused
            (fun y => publishOut y r))) = o))) =
        (aOf ta).elim (indicator (failed=o)) (fun a => average (fun tb : TB =>
          (bOf tb).elim (indicator (failed=o)) (fun b => average (fun r : TR =>
            indicator ((obs20 pivot base aSource bSource terminal bTyped issued W hW (cOf c) a b).elim refused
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
def stoppedAttempt20 (stop : Columns F n → C → Prop) (W : C → Columns F n)
    (hW : ∀ i, W i ∈ typedColumns base) (t : AttemptTape TC TA TB TR) : O :=
  if (aOf t.2.1).isSome ∧ (bOf t.2.2.1).isSome ∧ stop (W (cOf t.1)) (cOf t.1) then refused else
    attempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused W hW t

/-- The stop costs at most its challenge mass, in max-event TV.
The bound is uniform over valid traces and contains no observer. -/
theorem attempt_near_public20
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (stop : Columns F n → C → Prop) (eps : ℚ)
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (stoppedAttempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf
      publishOut failed refused stop W hW))
      (attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused) eps := by
  rw [← attempt_public_law20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
    aTyped degree aBalanced bBalanced W hW valid]
  apply near_coupling uniform uniform_nonneg _ _ (fun t => stop (W (cOf t.1)) (cOf t.1))
  · intro t ht; simp [stoppedAttempt20, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop (W (cOf t)) (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average]
    simpa only [push_event] using stopBound
/-- The explicit public attempt law is a probability law on valid inputs. -/
theorem attemptLaw_probability20
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
    (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
    (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W) :
    (∀ o, 0 ≤ attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused o) ∧
      (∑ o, attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused o = 1) := by
  rw [← attempt_public_law20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
    aTyped degree aBalanced bBalanced W hW valid]
  exact ⟨push_nonneg uniform uniform_nonneg _, push_total _⟩


theorem of_fixed20 (stop : Columns F n → C → Prop)
    (T : Columns F n) (hT : T ∈ typedColumns base) :
    stoppedAttempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut
      failed refused stop (fun _ => T) (fun _ => hT) =
    stoppedAttemptT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut
      failed refused stop T hT := rfl

variable (aTyped : ∀ a, aSource a ∈ typedColumns base)
  (degree : ∀ i, specPassT pivot base aSource bSource (issued i) bTyped →
      terminalDegree terminal (issued i))
  (aBalanced : ∀ a a', Nat.card {t // aOf t = some a} = Nat.card {t // aOf t = some a'})
  (bBalanced : ∀ b b', Nat.card {t // bOf t = some b} = Nat.card {t // bOf t = some b'})
include aTyped degree aBalanced bBalanced
local notation "r" => (fun o : O => o = failed ∨ o = refused)
local notation "w" => attemptLawT pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
local notation "baseline" => attempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
local notation "stopped" => stoppedAttempt20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut failed refused
/-- The geometric public call law specializes directly to the public attempt law. -/
theorem call_public_baseline20 (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (fuel : ℕ) :
    push uniform (call (baseline W hW) r fuel) = callLaw w r fuel := by
  rw [call_product, attempt_public_law20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced W hW valid]

/-- The union of K private-stop cells costs at most K times the original
challenge mass. Refused attempts have no publication component. -/
theorem call_near_public20 (stop : Columns F n → C → Prop) (eps : ℚ)
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (fuel : ℕ)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (call (stopped stop W hW) r fuel)) (callLaw w r fuel) (fuel * eps) := by
  rw [← attempt_public_law20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced W hW valid]
  apply call_coupling _ _ r (fun t => stop (W (cOf t.1)) (cOf t.1))
  · intro t ht; simp [stoppedAttempt20, ht]
  · rw [mass_uniform_average]
    change average (fun t : AttemptTape TC TA TB TR => indicator (stop (W (cOf t.1)) (cOf t.1))) ≤ eps
    simp only [average_prod, average_const]
    change average (fun t : TC => if stop (W (cOf t)) (cOf t) then (1:ℚ) else 0) ≤ eps
    rw [← mass_uniform_average]
    simpa only [push_event] using stopBound

/-- Zero private-stop mass gives the exact call law, including exhaustion. -/
theorem call_public_law20 (stop : Columns F n → C → Prop)
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base) (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (fuel : ℕ)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ 0) :
    push uniform (call (stopped stop W hW) r fuel) = callLaw w r fuel := by
  have h := call_near_public20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf publishOut
    failed refused aTyped degree aBalanced bBalanced stop 0 W hW valid fuel stopBound
  funext z
  have hz := h (fun x => x = z)
  rw [mass_atom, mass_atom] at hz
  have hz0 : |push uniform (call (stopped stop W hW) r fuel) z - callLaw w r fuel z| ≤ 0 := by
    simpa only [mul_zero] using hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz0)
theorem callLaw_probability20 (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W) (fuel : ℕ) :
    (∀ z, 0 ≤ callLaw w r fuel z) ∧ (∑ z, callLaw w r fuel z = 1) := by
  have hp := attemptLaw_probability20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced W hW valid
  exact callLaw_probability w r hp.1 hp.2 fuel

/-- Eight independent attempt tapes; the public law and numerical loss are unchanged. -/
theorem call_eight20 (stop : Columns F n → C → Prop) (eps : ℚ)
    (W : C → Columns F n) (hW : ∀ i, W i ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (stopBound : mass (push uniform cOf) (fun c => stop (W c) c) ≤ eps) :
    Near (push uniform (call (stopped stop W hW) r 8)) (callLaw w r 8) (8*eps) :=
  call_near_public20 pivot base aSource bSource terminal bTyped issued cOf aOf bOf
    publishOut failed refused aTyped degree aBalanced bBalanced stop eps W hW valid 8 stopBound

end Attempt
theorem call_T1Approx20
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps) :
    T1Approx S family valid (fun sigma =>
      callLaw (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
        (fun o => o = failed sigma ∨ o = refused sigma) K) (K * eps) := by
  intro T ht sigma e
  have h := call_near_public20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
    (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
    aTyped (degree sigma) (aBalanced sigma) (bBalanced sigma) (stop sigma) eps
    (W T sigma) (wTyped T ht sigma) (validSpec T ht sigma) K (stopBound T ht sigma) e
  rw [push_event] at h ⊢
  have transport : mass uniform (fun z : Tape Ans PC N =>
      e (fresh S (family T z.1) (fun _ => none) z.2 sigma).output) =
      mass uniform (fun t : Fin K → AttemptTape TC TA TB TR =>
        e (call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K t)) := by
    rw [mass_uniform_average, mass_uniform_average]
    calc
      _ = average (fun z : Tape Ans PC N => if e
          (call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
            (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
            (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)) then 1 else 0) := by
        apply congrArg average
        funext z
        rw [factor T ht sigma z]
      _ = _ := average_equiv (split sigma) (fun t : Fin K → AttemptTape TC TA TB TR => if e
        (call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K t) then 1 else 0)
  rw [transport]
  exact h

theorem call_privacy_chain20
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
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
  exact call_T1Approx20 pivot S base aSource bSource terminal bTyped aTyped issued cOf aOf bOf publishOut failed refused
    stop family valid W wTyped split factor degree aBalanced bBalanced validSpec eps stopBound


theorem spec_shape_bound20
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → C × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma)
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (stop sigma) (W T sigma) (wTyped T ht sigma)) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma i) bTyped →
      terminalDegree terminal (issued sigma i))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped (issued sigma) (W T sigma))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (push uniform (cOf sigma)) (fun c => stop sigma (W T sigma c) c) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1)
    (site : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a)
    (rest : ∀ T, Fin N → Space Addr Ans PC N → Rest)
    (carrier : ∀ T, Fin N → Space Addr Ans PC N → Car)
    (wr : ∀ T, Fin N → Rest → ℚ)
    (carrier_nonneg : ∀ T i r, 0 ≤ wr T i r)
    (carrier_total : ∀ T i, ∑ r, wr T i r = 1)
    (carrier_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (rest T i x, carrier T i x))
        (fun z : Rest × Car => wr T i z.1 / Fintype.card Car) id)
    (oracle : ∀ T, Fin N → Rest → Addr → Ans)
    (oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x))
    (enc : ∀ T, Fin N → Rest → Car → Addr)
    (carrier_injective : ∀ T i r, Function.Injective (enc T i r))
    (carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x))
    (ell : ∀ T, Fin N → Rest → Car → Leak)
    (publicView : ∀ T, Fin N → Rest → Leak → Publication Pi K × (Addr → Ans))
    (leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x)))
    (M V : ℕ) (positive : 0 < M) (carrier_size : M ≤ Fintype.card Car)
    (leakage_size : Fintype.card Leak ≤ V)
    (slot : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (earlier later : Fin L → Fin N) (ordered : ∀ l, earlier l < later l)
    (alias_coverage : ∀ T, valid T → ∀ x, Alias S (family T) x →
      ∃ l, slot T (earlier l) x = slot T (later l) x)
    (charge : Fin P → Fin L)
    (pair_discharge : ∀ T, valid T → ∀ l,
      (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l)
    (ar : ∀ T, Fin P → Space Addr Ans PC N → ARest)
    (ac : ∀ T, Fin P → Space Addr Ans PC N → ACar)
    (aw : ∀ T, Fin P → ARest → ℚ)
    (alias_nonneg : ∀ T i r, 0 ≤ aw T i r)
    (alias_total : ∀ T i, ∑ r, aw T i r = 1)
    (alias_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (ar T i x, ac T i x))
        (fun z : ARest × ACar => aw T i z.1 / Fintype.card ACar) id)
    (ae : ∀ T, Fin P → ARest → ACar → Addr)
    (aj : ∀ T, Fin P → ARest → Addr)
    (alias_injective : ∀ T i r, Function.Injective (ae T i r))
    (alias_addresses : ∀ T, valid T → ∀ i x,
      slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
      slot T (earlier (charge i)) x = aj T i (ar T i x))
    (alias_size : M ≤ Fintype.card ACar) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot base aSource bSource terminal bTyped (issued sigma) (cOf sigma) (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  dsimp only
  intro T ht d
  have chain := call_privacy_chain20 pivot S base aSource bSource terminal bTyped aTyped issued cOf aOf bOf
    publishOut failed refused stop family valid W wTyped split factor degree aBalanced bBalanced
    validSpec eps stopBound mark det b1 ow how total T ht d
  have ab := alias_bound S (family T) (slot T) earlier later ordered
    (alias_coverage T ht) charge (pair_discharge T ht) (ar T) (ac T) (aw T)
    (alias_nonneg T) (alias_total T) (alias_product T ht) (ae T) (aj T)
    (alias_injective T) (alias_addresses T ht) M positive alias_size
  have pb := pre_any_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T) (site T)
    (read_coverage T ht) (rest T) (carrier T) (wr T) (carrier_nonneg T)
    (carrier_total T) (carrier_product T ht) (oracle T) (oracle_rest T ht)
    (enc T) (carrier_injective T) (carrier_address T ht) M positive carrier_size
  have hidden_cover : ∀ x a, Hidden S det (freshRun S (family T) x).output
      (freshRun S (family T) x).cache a → ∃ i, site T i x = a := by
    intro x a ha
    apply read_coverage T ht x a
    have hh := fresh_cache_read S (family T x.2.1) (fun _ => none) x.2.2
      (sharedContext S x.1) a ha.1 ha.2.1
    exact hh.resolve_left (by simp)
  have hb := fresh_tape_hit_bound (R := R) (Q1 := Q1) (Q2 := Q2) S (family T)
    mark det (b1 T ht) (site T) hidden_cover
    (fun i => rest T i.2) (fun i => carrier T i.2) (fun i => wr T i.2)
    (fun i => carrier_nonneg T i.2) (fun i => carrier_total T i.2)
    (fun i => carrier_product T ht i.2) (fun i => enc T i.2)
    (fun i => carrier_injective T i.2) (fun i x _ => carrier_address T ht i.2 x)
    (fun i => ell T i.2) (fun i => publicView T i.2)
    (fun i => leakage_factor T ht i.2) M V positive carrier_size leakage_size
  have mix {e : OC → Space Addr Ans PC N → Prop} {b : ℚ}
      (h : ∀ o, mass weight (e o) ≤ b) :
      mass (productWeight ow weight) (fun z => e z.1 z.2) ≤ b := by
    rw [mass_product]
    calc
      _ ≤ ∑ o, ow o * b := Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (h o) (how o))
      _ = b := by rw [← Finset.sum_mul, total, one_mul]
  have aa := mix (e := fun _ => Alias S (family T)) (fun _ => ab)
  have pp := mix (e := fun o => PreAny S (family T) (d o)) (fun o => pb (d o))
  have hh := mix (e := fun o => Hit S (family T) det (d o)) (fun o => hb (d o))
  exact chain.trans (by linarith)


theorem raw_shape_bound20
    {F E A B Ch C TC TA TB TR Addr Ans PC Pi Rest Car Leak ARest ACar : Type*}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC] [Fintype Pi]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak]
    [Fintype ARest] [Fintype ACar] [Nonempty ACar] {L P : ℕ}
    {n m nq N : ℕ} (pivot : Fin n → Bool) (S : Finset Addr)
    (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (issued : (↥S → Ans) → C → Public F E Ch n m nq)
    (cOf : (↥S → Ans) → TC → C)
    (aOf : (↥S → Ans) → TA → Option A) (bOf : (↥S → Ans) → TB → Option B)
    (publishOut : (↥S → Ans) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → Ans) → Pi)
    (stop : (↥S → Ans) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree Addr Ans (Publication Pi K) N) (valid : Columns F n → Prop)
    (W : Columns F n → (↥S → Ans) → C → Columns F n)
    (wTyped : ∀ T, valid T → ∀ sigma c, W T sigma c ∈ typedColumns base)
    (split : ∀ _sigma : ↥S → Ans, _root_.Equiv (Tape Ans PC N) (Fin K → AttemptTape TC TA TB TR))
    (factor : ∀ T (ht : valid T), ∀ sigma z,
      (fresh S (family T z.1) (fun _ => none) z.2 sigma).output =
        call (stoppedAttempt20 pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id
          (aOf sigma) (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma)
          (fun T tc => stop sigma T (cOf sigma tc)) (fun tc => W T sigma (cOf sigma tc))
          (fun tc => wTyped T ht sigma (cOf sigma tc))) (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z))
    (degree : ∀ sigma i, specPassT pivot base aSource bSource (issued sigma (cOf sigma i)) bTyped →
      terminalDegree terminal (issued sigma (cOf sigma i)))
    (aBalanced : ∀ sigma a a', Nat.card {t // aOf sigma t = some a} =
      Nat.card {t // aOf sigma t = some a'})
    (bBalanced : ∀ sigma b b', Nat.card {t // bOf sigma t = some b} =
      Nat.card {t // bOf sigma t = some b'})
    (validSpec : ∀ T, valid T → ∀ sigma, valid20 pivot base aSource bSource terminal bTyped
      (fun tc => issued sigma (cOf sigma tc)) (fun tc => W T sigma (cOf sigma tc)))
    (eps : ℚ)
    (stopBound : ∀ T, valid T → ∀ sigma,
      mass (uniform : TC → ℚ) (fun tc => stop sigma (W T sigma (cOf sigma tc)) (cOf sigma tc)) ≤ eps)
    {R OC : Type*} [Fintype OC] [Nonempty PC] {Q1 Q2 : ℕ}
    (mark : Publication Pi K → Addr → Prop)
    (det : Publication Pi K → Addr → Option Ans)
    (b1 : ∀ T, valid T → ∀ c, B1 S (family T c) mark det)
    (ow : OC → ℚ) (how : ∀ o, 0 ≤ ow o) (total : ∑ o, ow o = 1)
    (site : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (read_coverage : ∀ T, valid T → ∀ x a,
      a ∈ (freshRun S (family T) x).reads → ∃ i, site T i x = a)
    (rest : ∀ T, Fin N → Space Addr Ans PC N → Rest)
    (carrier : ∀ T, Fin N → Space Addr Ans PC N → Car)
    (wr : ∀ T, Fin N → Rest → ℚ)
    (carrier_nonneg : ∀ T i r, 0 ≤ wr T i r)
    (carrier_total : ∀ T i, ∑ r, wr T i r = 1)
    (carrier_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (rest T i x, carrier T i x))
        (fun z : Rest × Car => wr T i z.1 / Fintype.card Car) id)
    (oracle : ∀ T, Fin N → Rest → Addr → Ans)
    (oracle_rest : ∀ T, valid T → ∀ i x, x.1 = oracle T i (rest T i x))
    (enc : ∀ T, Fin N → Rest → Car → Addr)
    (carrier_injective : ∀ T i r, Function.Injective (enc T i r))
    (carrier_address : ∀ T, valid T → ∀ i x,
      site T i x = enc T i (rest T i x) (carrier T i x))
    (ell : ∀ T, Fin N → Rest → Car → Leak)
    (publicView : ∀ T, Fin N → Rest → Leak → Publication Pi K × (Addr → Ans))
    (leakage_factor : ∀ T, valid T → ∀ i x,
      Hidden S det (freshRun S (family T) x).output (freshRun S (family T) x).cache (site T i x) →
      ((freshRun S (family T) x).output, x.1) =
        publicView T i (rest T i x) (ell T i (rest T i x) (carrier T i x)))
    (M V : ℕ) (positive : 0 < M) (carrier_size : M ≤ Fintype.card Car)
    (leakage_size : Fintype.card Leak ≤ V)
    (slot : ∀ T, Fin N → Space Addr Ans PC N → Addr)
    (earlier later : Fin L → Fin N) (ordered : ∀ l, earlier l < later l)
    (alias_coverage : ∀ T, valid T → ∀ x, Alias S (family T) x →
      ∃ l, slot T (earlier l) x = slot T (later l) x)
    (charge : Fin P → Fin L)
    (pair_discharge : ∀ T, valid T → ∀ l,
      (∀ x, slot T (earlier l) x ≠ slot T (later l) x) ∨ ∃ i, charge i = l)
    (ar : ∀ T, Fin P → Space Addr Ans PC N → ARest)
    (ac : ∀ T, Fin P → Space Addr Ans PC N → ACar)
    (aw : ∀ T, Fin P → ARest → ℚ)
    (alias_nonneg : ∀ T i r, 0 ≤ aw T i r)
    (alias_total : ∀ T i, ∑ r, aw T i r = 1)
    (alias_product : ∀ T, valid T → ∀ i,
      SameLaw weight (fun x => (ar T i x, ac T i x))
        (fun z : ARest × ACar => aw T i z.1 / Fintype.card ACar) id)
    (ae : ∀ T, Fin P → ARest → ACar → Addr)
    (aj : ∀ T, Fin P → ARest → Addr)
    (alias_injective : ∀ T i r, Function.Injective (ae T i r))
    (alias_addresses : ∀ T, valid T → ∀ i x,
      slot T (later (charge i)) x = ae T i (ar T i x) (ac T i x) ∧
      slot T (earlier (charge i)) x = aj T i (ar T i x))
    (alias_size : M ≤ Fintype.card ACar) :
    let pub := fun sigma => callLaw
      (attemptLawT pivot base aSource bSource terminal bTyped (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma)
        (bOf sigma) (publishOut sigma) (failed sigma) (refused sigma))
      (fun o => o = failed sigma ∨ o = refused sigma) K
    ∀ T, valid T → ∀ d : OC → TwoPhase Addr Ans (Publication Pi K) R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family T) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      (P : ℚ) / M + (Q1 : ℚ) * N / M + (Q2 : ℚ) * N * V / M + K * eps := by
  exact spec_shape_bound20 pivot S base aSource bSource terminal bTyped aTyped
    (fun sigma tc => issued sigma (cOf sigma tc)) (fun _ => id) aOf bOf
    publishOut failed refused (fun sigma T tc => stop sigma T (cOf sigma tc))
    family valid (fun T sigma tc => W T sigma (cOf sigma tc))
    (fun T ht sigma tc => wTyped T ht sigma (cOf sigma tc)) split factor degree aBalanced bBalanced validSpec eps
    (fun T ht sigma => by simpa only [push_event, id_eq] using stopBound T ht sigma) mark det b1 ow how total
    site read_coverage rest carrier wr carrier_nonneg carrier_total carrier_product
    oracle oracle_rest enc carrier_injective carrier_address ell publicView leakage_factor
    M V positive carrier_size leakage_size slot earlier later ordered alias_coverage
    charge pair_discharge ar ac aw alias_nonneg alias_total alias_product ae aj
    alias_injective alias_addresses alias_size
/-! Causal attachment statements. These are obligations, not an instance. The
law above allows all public coordinates; client attachment must use only lambda
and chi, received after C1. Padding and every mask word precede both. -/
structure ChallengeOrder20 (TC Early Late : Type*) where
  split : TC ≃ (Early × Late)

structure Extension20 {F : Type*} [Field F] {n : ℕ}
    (T0 : Columns F n) (Early : Type*) where
  extend : Early → Columns F n
  agrees : ∀ e l, l ≠ 26 → ∀ x, extend e l x = T0 l x

def liftExtension20 {F TC Early Late : Type*} [Field F] {n : ℕ}
    {T0 : Columns F n} (order : ChallengeOrder20 TC Early Late)
    (W : Extension20 T0 Early) (tc : TC) : Columns F n :=
  W.extend (order.split tc).1

theorem no_late20 {F TC Early Late : Type*} [Field F] {n : ℕ}
    {T0 : Columns F n} (order : ChallengeOrder20 TC Early Late)
    (W : Extension20 T0 Early) (e : Early) (l l' : Late) :
    liftExtension20 order W (order.split.symm (e,l)) =
      liftExtension20 order W (order.split.symm (e,l')) := by
  simp only [liftExtension20, Equiv.apply_symm_apply]

/-- A constant extension recovers the old validity domain. -/
theorem valid_of_fixed20 {F E A B Ch C : Type*} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ} (pivot : Fin n → Bool)
    (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → Public F E Ch n m nq) (T : Columns F n)
    (h : specValid pivot aSource bSource terminal issued T) :
    valid20 pivot base aSource bSource terminal bTyped issued (fun _ => T) := fun i _ => h i

/-- The pointwise validity interface needs only its ordinary instantiation at W c. -/
theorem validity_pointwise20 {F E A B Ch C : Type*} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ} (pivot : Fin n → Bool)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (issued : C → Public F E Ch n m nq) (W : C → Columns F n) (c : C)
    (hpivot : pivot ∉ (issued c).inactive)
    (h : MaskValidity3Pivot.MaskNoninterference3At pivot terminal (issued c) bSource (W c))
    (hz : cube n (fun x => terminal (MaskValidity2.view (issued c).shift (W c) x)
      x (issued c).challenge) = 0) :
    boundaryValid pivot aSource bSource terminal (issued c) (W c) :=
  MaskValidity3Pivot.all_masks3 aSource hpivot h
    ((MaskValidity3Pivot.zero_boundary_iff3 aSource h).mpr hz)

/-- Inherit a fixed-trace stop estimate only after proving pointwise stop stability.
An arbitrary fixed-witness estimate alone is not a diagonal estimate. -/
theorem stop_transfer20 {F C : Type*} [Field F] [Fintype C] {n : ℕ}
    (wc : C → ℚ) (stop : Columns F n → C → Prop)
    (T0 : Columns F n) (W : C → Columns F n)
    (stable : ∀ c, stop (W c) c ↔ stop T0 c) :
    mass wc (fun c => stop (W c) c) = mass wc (stop T0) := by
  unfold mass
  apply Finset.sum_congr rfl
  intro c _
  simp only [stable c]

section Consumer
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
/-- STATEMENT BLOCK: changed consumer fields only. Finite transport, program
family attachment, source balance, degree, carriers, coverage and alias fields
remain separate. No factor, source split, or records identity is discharged. -/
structure ComposeObligations20
    {F E A B Ch C TC TA TB TR PC Pi Early Late C0 D0 : Type}
    [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    [Fintype TC] [Fintype TA] [Fintype TB] [Fintype TR]
    [Nonempty TC] [Nonempty TA] [Nonempty TB] [Nonempty TR]
    [Fintype State] [Nonempty State]
    [Fintype PC] [Fintype Pi] {n m nq N : ℕ} (pivot : Fin n → Bool)
    (D : Finset Bytes) (anchor : ↥D) (S : Finset (↥D))
    (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : (↥S → State) → C → Public F E Ch n m nq)
    (cOf : (↥S → State) → TC → C)
    (aOf : (↥S → State) → TA → Option A) (bOf : (↥S → State) → TB → Option B)
    (publishOut : (↥S → State) → TC × (URecord F nq × V F E n m nq) → TR → Pi)
    (failed refused : (↥S → State) → Pi)
    (stop : (↥S → State) → Columns F n → C → Prop)
    (family : Columns F n → PC → Tree (↥D) State (PTOP.CallLawPivot.Publication Pi K) N)
    (inputs : Columns F n → PC → PVSim.Causal.CallInputs7 C0 D0)
    (padding : Columns F n → PC → PVSim.Causal.Padding14m)
    (store : PVSim.Prelude.Store) where
  valid : Columns F n → Prop
  order : ChallengeOrder20 TC Early Late
  earlyOf : C → Early
  /-- Early raw answers may retain rejection bytes; the helper reads only
  their decoded lambda/chi, never later challenges or source masks. -/
  decodeEarly : Early → PVSim.Causal.Q4 × PVSim.Causal.Q4
  early_correct : ∀ sigma tc, earlyOf (cOf sigma tc) = (order.split tc).1
  extension : ∀ T0 : Columns F n, (↥S → State) → Extension20 T0 Early
  helperOnly : ∀ T0 sigma e e', decodeEarly e = decodeEarly e' →
    (extension T0 sigma).extend e = (extension T0 sigma).extend e'
  typed : ∀ T0, valid T0 → ∀ sigma e, (extension T0 sigma).extend e ∈ typedColumns base
  /-- Only passing publics need the all-mask boundary. -/
  validSpec : ∀ T0, valid T0 → ∀ sigma tc,
    specPassT pivot base aSource bSource (issued sigma (cOf sigma tc)) bTyped →
    boundaryValid pivot aSource bSource terminal (issued sigma (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma) tc)
  eps : ℚ
  stopBound : ∀ T0, valid T0 → ∀ sigma,
    mass (uniform : TC → ℚ) (fun tc => stop sigma
      (liftExtension20 order (extension T0 sigma) tc) (cOf sigma tc)) ≤ eps
  split : ∀ sigma : ↥S → State,
    _root_.Equiv (Tape State PC N) (Fin K → AttemptTape TC TA TB TR)
  factor : ∀ T0 (ht : valid T0) sigma z,
    (fresh S (family T0 z.1) (fun _ => none) z.2 sigma).output =
    call (stoppedAttempt20 pivot base aSource bSource terminal bTyped
      (fun tc => issued sigma (cOf sigma tc)) id (aOf sigma) (bOf sigma)
      (publishOut sigma) (failed sigma) (refused sigma)
      (fun T tc => stop sigma T (cOf sigma tc))
      (liftExtension20 order (extension T0 sigma))
      (fun tc => typed T0 ht sigma (order.split tc).1))
      (fun o => o = failed sigma ∨ o = refused sigma) K (split sigma z)
  challengeOf : PVSim.Causal.PublicChallenges7 → C
  early_attachment : ∀ c, decodeEarly (earlyOf (challengeOf c)) = (c.lambda,c.chi)
  pass_instance : ∀ T0 pc sigma c,
    (inputs T0 pc).pass c =
      decide (specPassT pivot base aSource bSource (issued sigma (challengeOf c)) bTyped)
  decodeRecords : PVSim.Causal.Publication → URecord F nq × V F E n m nq
  records_value : ∀ T0 (ht : valid T0) sigma (z : Tape State PC N)
      (i : Fin K) (r : PVSim.Causal.AttemptReceipt7) (p : PVSim.Causal.Publication),
    r ∈ (PTOP.ComposeP.tapeEval S (PTOP.ComposeP.recode D anchor) (fun _ => .renew) id
      (PVSim.Causal.CallResult7.mk store .exhausted []) N
      (PVSim.Causal.honestCallGuarded14m (inputs T0 z.1) (padding T0 z.1) store)
      (fun _ => none) z.2 sigma).output.attempts →
    r.index = i.val → r.result.outcome = .published p →
    ∃ a b, aOf sigma ((split sigma z i).2.1) = some a ∧
      bOf sigma ((split sigma z i).2.2.1) = some b ∧
      let tc := (split sigma z i).1
      let y := valueT pivot base aSource bSource terminal (issued sigma (cOf sigma tc)) bTyped
        (liftExtension20 order (extension T0 sigma) tc)
        (typed T0 ht sigma (order.split tc).1) (a,b)
      decodeRecords p = (y.1.val,y.2)
end Consumer

/-! An affine finite-field probe of the same public-dependent translation
principle as typed_count. It is a toy, not a concrete protocol instance. -/
namespace Toy20
abbrev Small20 := ZMod 3

def active20 : Fin 1 → Bool := fun _ => true

def pre20 (k : Small20) : Columns Small20 1 := fun l _ => if l = 0 then k else 0

def witness20 (k c : Small20) : Columns Small20 1 := fun l x =>
  if l = 26 ∧ x = active20 then c*k else pre20 k l x

theorem agrees20 (k c : Small20) (l : Fin 29) (hl : l ≠ 26) (x : Fin 1 → Bool) :
    witness20 k c l x = pre20 k l x := by simp [witness20, hl]

theorem helper20 (k c : Small20) : witness20 k c 26 active20 = c*k := by
  simp [witness20]

theorem typed20 (k c : Small20) :
    witness20 k c ∈ typedColumns (⊤ : Subfield Small20) := by
  rw [typedColumns_top]; trivial

theorem fixed_helper_obstruction20 : ¬ ∃ T : Columns Small20 1,
    T 26 active20 = witness20 1 0 26 active20 ∧
    T 26 active20 = witness20 1 1 26 active20 := by
  rintro ⟨T, h0, h1⟩
  rw [helper20] at h0 h1
  have h : (0 : Small20) = 1 := by simpa using h0.symm.trans h1
  exact zero_ne_one h

/-- Published challenge and masked active helper, with genuinely independent b. -/
def published20 (k : Small20) (t : Small20 × Small20) : Small20 × Small20 :=
  (t.1, t.2 + witness20 k t.1 26 active20)

def translate20 (k : Small20) : _root_.Equiv (Small20 × Small20) (Small20 × Small20) where
  toFun := published20 k
  invFun t := (t.1, t.2 - witness20 k t.1 26 active20)
  left_inv t := by ext <;> simp [published20]
  right_inv t := by ext <;> simp [published20]

theorem public_law20 (k : Small20) :
    push uniform (published20 k) = (uniform : Small20 × Small20 → ℚ) := by
  funext o
  rw [push, mass_uniform_average]
  change average (fun x : Small20 × Small20 => indicator (translate20 k x=o)) = _
  rw [average_equiv (translate20 k) (fun x : Small20 × Small20 => indicator (x=o))]
  unfold indicator
  rw [← mass_uniform_average, mass_atom]

/-- Zero stop mass gives the generalized bound with zero loss. -/
theorem bound20 (k : Small20) :
    Near (push uniform (published20 k)) (uniform : Small20 × Small20 → ℚ) 0 := by
  rw [public_law20]
  intro e
  simp

/-- Illicit source-dependent extension cancels the mask; k becomes public. -/
def violatorWitness20 (k c b : Small20) : Columns Small20 1 := fun l x =>
  if l = 26 ∧ x = active20 then k-b else witness20 k c l x

def violatorPublished20 (k : Small20) (t : Small20 × Small20) : Small20 × Small20 :=
  (t.1, t.2 + violatorWitness20 k t.1 t.2 26 active20)

theorem violator_value20 (k : Small20) (t : Small20 × Small20) :
    violatorPublished20 k t = (t.1,k) := by
  simp [violatorPublished20, violatorWitness20]

theorem violator_law20 :
    push uniform (violatorPublished20 0) ≠ push uniform (violatorPublished20 1) := by
  intro h
  have he := congrArg (fun w => mass w (fun o => o.2 = 0)) h
  simp only [push_event, violator_value20] at he
  have h0 : mass (uniform : Small20 × Small20 → ℚ) (fun _ => True) = 1 := by
    rw [mass_uniform_average]; simpa only [ite_true] using (average_const (X:=Small20 × Small20) (1:ℚ))
  have h1 : mass (uniform : Small20 × Small20 → ℚ) (fun _ => False) = 0 := by
    rw [mass_uniform_average]; simpa only [ite_false] using (average_const (X:=Small20 × Small20) (0:ℚ))
  simp only [one_ne_zero] at he
  change mass (uniform : Small20 × Small20 → ℚ) (fun _ => True) =
    mass (uniform : Small20 × Small20 → ℚ) (fun _ => False) at he
  rw [h0,h1] at he
  norm_num at he
end Toy20

end PTOP.CausalWitness20P

#print axioms PTOP.CausalWitness20P.obs20
#print axioms PTOP.CausalWitness20P.valid20
#print axioms PTOP.CausalWitness20P.law20
#print axioms PTOP.CausalWitness20P.field_public_law20
#print axioms PTOP.CausalWitness20P.field_privacy20
#print axioms PTOP.CausalWitness20P.law_of_fixed20
#print axioms PTOP.CausalWitness20P.field_expect20
#print axioms PTOP.CausalWitness20P.attempt20
#print axioms PTOP.CausalWitness20P.attempt_public_law20
#print axioms PTOP.CausalWitness20P.stoppedAttempt20
#print axioms PTOP.CausalWitness20P.attempt_near_public20
#print axioms PTOP.CausalWitness20P.attemptLaw_probability20
#print axioms PTOP.CausalWitness20P.of_fixed20
#print axioms PTOP.CausalWitness20P.call_public_baseline20
#print axioms PTOP.CausalWitness20P.call_near_public20
#print axioms PTOP.CausalWitness20P.call_public_law20
#print axioms PTOP.CausalWitness20P.callLaw_probability20
#print axioms PTOP.CausalWitness20P.call_eight20
#print axioms PTOP.CausalWitness20P.call_T1Approx20
#print axioms PTOP.CausalWitness20P.call_privacy_chain20
#print axioms PTOP.CausalWitness20P.spec_shape_bound20
#print axioms PTOP.CausalWitness20P.raw_shape_bound20
#print axioms PTOP.CausalWitness20P.ChallengeOrder20.mk
#print axioms PTOP.CausalWitness20P.Extension20.mk
#print axioms PTOP.CausalWitness20P.liftExtension20
#print axioms PTOP.CausalWitness20P.no_late20
#print axioms PTOP.CausalWitness20P.valid_of_fixed20
#print axioms PTOP.CausalWitness20P.validity_pointwise20
#print axioms PTOP.CausalWitness20P.stop_transfer20
#print axioms PTOP.CausalWitness20P.ComposeObligations20.mk
#print axioms PTOP.CausalWitness20P.Toy20.Small20
#print axioms PTOP.CausalWitness20P.Toy20.active20
#print axioms PTOP.CausalWitness20P.Toy20.pre20
#print axioms PTOP.CausalWitness20P.Toy20.witness20
#print axioms PTOP.CausalWitness20P.Toy20.agrees20
#print axioms PTOP.CausalWitness20P.Toy20.helper20
#print axioms PTOP.CausalWitness20P.Toy20.typed20
#print axioms PTOP.CausalWitness20P.Toy20.fixed_helper_obstruction20
#print axioms PTOP.CausalWitness20P.Toy20.published20
#print axioms PTOP.CausalWitness20P.Toy20.translate20
#print axioms PTOP.CausalWitness20P.Toy20.public_law20
#print axioms PTOP.CausalWitness20P.Toy20.bound20
#print axioms PTOP.CausalWitness20P.Toy20.violatorWitness20
#print axioms PTOP.CausalWitness20P.Toy20.violatorPublished20
#print axioms PTOP.CausalWitness20P.Toy20.violator_value20
#print axioms PTOP.CausalWitness20P.Toy20.violator_law20
