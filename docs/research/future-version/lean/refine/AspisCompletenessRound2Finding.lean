import AspisHonestCompletenessStatement

/-! Round 2 obstruction, not the requested completeness restatement.
The existing structured attempt projection has no Compilation/lambda/chi.
Even fixing that projection cannot bound retry failure for an unrestricted
HonestEvents parameter. This counterexample is not the source honest prover. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Complete.Round2Finding
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim.Round23.Provenance

/-- The actual existing projection, without invented pole operands. -/
def audit (r : SRun) : List AspisRR.Repaired.AttemptPublic :=
  PVSim.Round23.attempts r.erase.events

/-- Exactly the retry part of round 1 Failure, using the fixed projection. -/
def RetryFailure (r : SRun) : Prop :=
  audit r = [] ∨ 8 < (audit r).length ∨
    ((audit r).length = 8 ∧ r.result = none)

def emptyRun (coins : Bytes) : SRun := ⟨coins, [], none⟩

/-- A well-typed parameter; no claim that it is the honest source provider. -/
def emptyEvents : HonestEvents := fun _ _ coins => .done (emptyRun coins)

theorem empty_run_failure (coins : Bytes) : RetryFailure (emptyRun coins) :=
  Or.inl rfl

/-- This holds for every normalized coin law, hence also for a uniform one.
Uniform coins alone do not constrain the event-producing program. -/
theorem empty_provider_failure_probability (pub : AspisRR.Public)
    (w : AspisRR.Witness) (H : Bytes → State) (μ : AspisRR.Law Bytes)
    (normalized : AspisRR.IsLaw μ) :
    AspisRR.probability μ (fun coins =>
      RetryFailure (eval H (emptyEvents pub w coins)).2) = 1 := by
  classical
  unfold AspisRR.probability
  have same : μ.map (fun ow =>
      if RetryFailure (eval H (emptyEvents pub w ow.1)).2 then ow.2 else 0) =
      μ.map Prod.snd := by
    apply List.map_congr_left
    intro ow _
    exact ite_eq_left (empty_run_failure ow.1)
  rw [same]
  exact normalized.2

/-- In particular the pole allowance is strictly below this failure mass.
No claim about the true source provider or a retry-tail estimate is made. -/
theorem empty_provider_exceeds_eight_pole_allowances (pub : AspisRR.Public)
    (w : AspisRR.Witness) (H : Bytes → State) (μ : AspisRR.Law Bytes)
    (normalized : AspisRR.IsLaw μ) :
    8 * (1088 * (AspisRR.Fixed.reductionMultiplicity : ℚ) /
      AspisRR.Fixed.rawChallengeCount) <
      AspisRR.probability μ (fun coins =>
        RetryFailure (eval H (emptyEvents pub w coins)).2) := by
  rw [empty_provider_failure_probability pub w H μ normalized]
  norm_num [AspisRR.Fixed.reductionMultiplicity,
    AspisRR.Fixed.rawChallengeCount, AspisRR.Fixed.fieldChallengeCount]

#print axioms empty_run_failure
#print axioms empty_provider_failure_probability
#print axioms empty_provider_exceeds_eight_pole_allowances
end AspisRefine.Complete.Round2Finding
end
