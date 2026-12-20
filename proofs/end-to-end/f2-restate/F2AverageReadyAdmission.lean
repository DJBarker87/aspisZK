import F2AverageReadyLaw
import F2MorningPreparationBoundary

/-! Compare a raw projection before admission, without treating the
conditional schedule law as an unconditional product. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Morning F2Keyed HonestCall ManySpend.FiniteLaw
open ManySpend.RrFinalM2 (tableLawExp)
open PTOP.T1AssemblyPivot (indicator)

variable {I Err : Type} (Phi : HonestCall.Law I) (prep : HonestCall.Law (Except Err I))
    (weight : ℚ) (hReady : ∀ g : I → ℚ, listExpect (preparedWeights prep.weights) g =
      weight * tableLawExp Phi g)

def abortPart (test : Except Err I → Prop) : Except Err I → Prop
  | .error e => test (.error e)
  | .ok _ => False

def readyPart (test : Except Err I → Prop) : Except Err I → Prop
  | .error _ => False
  | .ok i => test (.ok i)

include hReady in
theorem admit_mass (test : Except Err I → Prop) :
    prep.mass test = prep.mass (abortPart test) + weight * Phi.mass (fun i => test (.ok i)) := by
  let inner := fun _ : I => point ()
  have h := preparation_ready_campaign_mass prep Phi inner weight
    (fun i _ => test (.ok i)) hReady
  rw [← sigmaD_mass Phi inner (fun i _ => test (.ok i)),
    sigmaD_tape_mass Phi inner (fun i => test (.ok i))] at h
  have eq : prep.mass (readyPart test) = weight * Phi.mass (fun i => test (.ok i)) := by
    rw [← h]
    have e : (fun w : Σ o : Except Err I, preparedCarrier (fun _ => Unit) o =>
        preparationTest (D := fun _ => Unit) (fun _ => False) (fun i _ => test (.ok i)) w.1 w.2) =
        fun w => readyPart test w.1 := by
      funext w
      rcases w with ⟨e,d⟩
      cases e <;> rfl
    rw [e]
    unfold preparationJointLaw
    exact (sigmaD_tape_mass prep _ (readyPart test)).symm
  rw [← eq,mass_expectation,mass_expectation,mass_expectation,← expectation_add]
  apply congrArg (expectation prep)
  funext out
  cases out with
  | error e => by_cases h : test (.error e) <;> simp [abortPart,readyPart,indicator,h]
  | ok i => by_cases h : test (.ok i) <;> simp [abortPart,readyPart,indicator,h]

variable (fill : HonestCall.Law RawFillCell) (c : Policy) (n : Nat)
    (hist : List Receipt) (raw : Except Err I → Tape n)

include hReady in
theorem admitted_refusal :
    let test := fun out => refused c n hist (raw out)
    weight * Phi.mass (fun i => test (.ok i)) =
      1 - (entropyCampaignLaw fill 2 (controller c) n hist).mass clean +
        delta prep fill c n hist raw - prep.mass (abortPart test) := by
  intro test
  have h := admit_mass Phi prep weight hReady test
  rw [delta,← refused_product]
  change _ = _ + (prep.mass test - _) - _
  unfold refused at *
  linarith only [h]

include hReady in
theorem no_admitted_refusal (hw : 0 < weight)
    (h : ∀ i, Except.ok i ∈ prep.weights.map Prod.fst →
      clean (receipts (controller c) n hist (raw (.ok i)))) :
    Phi.mass (fun i => refused c n hist (raw (.ok i))) = 0 := by
  let test := fun out => refused c n hist (raw out)
  have eq : prep.mass test = prep.mass (abortPart test) := by
    apply HonestCall.Rev2.mass_congr_support
    intro out ho
    cases out with
    | error e => exact Iff.rfl
    | ok i => exact ⟨fun he => he (h i ho),False.elim⟩
  have he := admit_mass Phi prep weight hReady test
  rw [eq] at he
  exact (mul_eq_zero.mp (show weight * Phi.mass (fun i => test (.ok i)) = 0 by
    linarith only [he])).resolve_left hw.ne'

#print axioms admit_mass
#print axioms admitted_refusal
#print axioms no_admitted_refusal
end AspisE2E.F2Average.Native
