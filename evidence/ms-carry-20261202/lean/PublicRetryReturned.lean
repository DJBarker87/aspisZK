import PublicRetryOutcomeOrigin
import PublicRetrySampler
noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeTerminal31P
set_option autoImplicit false

/-- Observation retains the successful index, hence its attempt provenance. -/
theorem runRetry_observed_published {S Pi : Type}
    (step : Nat → S → Outcome31 Pi) (tape : Fin PTOP.CallLawPivot.K → S)
    (i : Fin PTOP.CallLawPivot.K) (p : Pi)
    (h : modelOutput31 (runRetry step retry31 PTOP.CallLawPivot.K 0 tape) = .inr (some (i,p))) :
    ∃ seed, step i.val seed = .inr (some p) := by
  cases hr : runRetry step retry31 PTOP.CallLawPivot.K 0 tape with
  | none => simp [hr,modelOutput31] at h
  | some z =>
    obtain ⟨j,o⟩ := z
    cases o with
    | inl tag => simp [hr,modelOutput31] at h
    | inr op =>
      cases op with
      | none => simp [hr,modelOutput31] at h
      | some p' =>
        have eq : (j,p') = (i,p) := by simpa only [hr,modelOutput31,Sum.inr.injEq,Option.some.injEq] using h
        have result := runRetry_returned step retry31 _ 0 tape j (.inr (some p')) hr
        cases eq
        simpa only [Nat.zero_add] using result

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.runRetry_returned

#print axioms ManySpend.PublicSampler.runRetry_observed_published
