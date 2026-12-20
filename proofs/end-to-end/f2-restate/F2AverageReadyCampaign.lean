import F2AverageReadyNative

/-! Stopped campaigns with arbitrary early exits. Only histories before
the first refusal need a conditional lower bound on success. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Morning HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open PTOP.T1AssemblyPivot (indicator)

variable (fill : Law RawFillCell) (C : Control)

def nextOK (p : Program Nat RawFillCell Result) :=
  (tapeLaw fill 2).mass fun raw => success (runEntropyCursor 2 p (List.ofFn raw)).1

theorem clean_cons (r : Receipt) (rs : List Receipt) :
    clean (r :: rs) ↔ success r ∧ clean rs := by simp [clean]

theorem stopped_clean (s : ℚ) (hs : 0 ≤ s) (h1 : s ≤ 1)
    (step : ∀ prev p, clean prev → C prev = some p → s ≤ nextOK fill p)
    (n : Nat) (history : List Receipt) (hh : clean history) :
    s^n ≤ (entropyCampaignLaw fill 2 C n history).mass clean := by
  induction n generalizing history with
  | zero =>
    simp [entropyCampaignLaw,mass_expectation,expectation_point,indicator,clean]
  | succ n ih =>
    cases he : C history with
    | none =>
      simp only [entropyCampaignLaw,he,mass_expectation,expectation_point]
      rw [show indicator (clean []) = 1 by simp [indicator,clean]]
      exact pow_le_one₀ hs h1
    | some p =>
      let first := fun raw : Fin 2 → RawFillCell => (runEntropyCursor 2 p (List.ofFn raw)).1
      let tail := fun raw => entropyCampaignLaw fill 2 C n (first raw :: history)
      rw [entropyCampaignLaw,he]
      change _ ≤ (bind (tapeLaw fill 2) (fun raw => push (tail raw) (first raw :: ·))).mass clean
      rw [pow_succ]
      apply (mul_le_mul_of_nonneg_left (step history p hh he) (pow_nonneg hs n)).trans
      simp only [nextOK,mass_expectation,expectation_bind,expectation_push]
      rw [← expectation_smul]
      apply expectation_mono
      intro raw
      change s^n * indicator (success (first raw)) ≤
        expectation (tail raw) (fun xs => indicator (clean (first raw :: xs)))
      by_cases h : success (first raw)
      · simp only [clean_cons,h,true_and,show indicator True = 1 by
          simp [indicator],mul_one,← mass_expectation]
        exact ih _ ((clean_cons _ _).mpr ⟨h,hh⟩)
      · simp [clean_cons,h,indicator,expectation_const]

theorem complement {X : Type} (L : Law X) (E : X → Prop) :
    L.mass (fun x => ¬ E x) = 1 - L.mass E := by
  rw [eq_sub_iff_add_eq,mass_expectation,mass_expectation,← expectation_add]
  have h : (fun x => indicator (¬ E x) + indicator (E x)) = (fun _ : X => (1:ℚ)) := by
    funext x
    by_cases he : E x <;> simp [indicator,he]
  rw [h,expectation_const]

def receipts (n : Nat) (history : List Receipt) (raw : Tape n) :=
  (runEntropyCampaign 2 C n history (List.ofFn raw)).1

theorem refused_product (n : Nat) (history : List Receipt) :
    (tapeLaw fill (entropyCampaignHorizon 2 n)).mass (fun raw => ¬ clean (receipts C n history raw)) =
      1 - (entropyCampaignLaw fill 2 C n history).mass clean := by
  rw [complement,mass_expectation,mass_expectation]
  exact congrArg (fun x : ℚ => 1 - x) (entropyCampaign_expectation fill 2 C n history
    (fun xs => indicator (clean xs)))

#print axioms clean_cons
#print axioms stopped_clean
#print axioms complement
#print axioms refused_product
end AspisE2E.F2Average.Native
