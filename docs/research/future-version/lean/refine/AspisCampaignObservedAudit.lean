import AspisCampaignObservedBound

/-! Round 8. Full-run observations and the verdict-only corollary.
The source inventory in the Round 8 record is a source audit, not an emitted
entrypoint refinement. In particular no VM metering refinement is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Observed
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw

/-- Embed the old interface by discarding the read trace at the continuation. -/
def liftVerdict : AspisCampaign.Strategy → Strategy
  | .done => .done
  | .ask a next => .ask a (fun answer => liftVerdict (next answer))
  | .submit input next => .submit input (fun r => liftVerdict (next r.2))

theorem liftVerdict_eval (D : LiteralByteProtocol.Decoder) (s : AspisCampaign.Strategy)
    (H : Bytes → State) (pre : Log) :
    eval H (run D (liftVerdict s) pre) = eval H (AspisCampaign.run D s pre) := by
  induction s generalizing pre with
  | done => rfl
  | ask a next ih => simpa only [liftVerdict, run, AspisCampaign.run, eval] using ih (H a) _
  | submit input next ih =>
      simp only [liftVerdict, run, AspisCampaign.run, eval_bind,
        OracleProgramRecording.eval_record, eval, ih]

theorem liftVerdict_counts (D : LiteralByteProtocol.Decoder) (s : AspisCampaign.Strategy)
    (H : Bytes → State) : counts D H (liftVerdict s) = AspisCampaign.counts D H s := by
  induction s with
  | done => rfl
  | ask a next ih => simp only [liftVerdict, counts, AspisCampaign.counts, ih]
  | submit input next ih => simp only [liftVerdict, counts, AspisCampaign.counts, ih]

theorem liftVerdict_budget (D : LiteralByteProtocol.Decoder) (s : AspisCampaign.Strategy)
    (Q k : Nat) : Budget D (liftVerdict s) Q k ↔ AspisCampaign.Budget D s Q k := by
  simp only [Budget, AspisCampaign.Budget, liftVerdict_counts]

theorem liftVerdict_probability (D : LiteralByteProtocol.Decoder)
    (s : AspisCampaign.Strategy) (k : Nat) :
    failureProbability D (liftVerdict s) k = AspisCampaign.failureProbability D s k := by
  exact OracleProgramLawExt.lazyMean_eq_of_eval _ _ _ _
    (fun H => congrArg (fun v => campaignFailureMass D k v.2.2) (liftVerdict_eval D s H []))

/-- The old theorem follows from the stronger strategy class, on exactly the
same failure law and budgets. The original Round7.campaign remains unchanged. -/
theorem campaign_verdict_corollary (D : LiteralByteProtocol.Decoder)
    (s : AspisCampaign.Strategy) (Q k : Nat) (budget : AspisCampaign.Budget D s Q k) :
    AspisCampaign.failureProbability D s k ≤ min 1 (Terminal.candidateRhs Q k) ∧
    min 1 (Terminal.candidateRhs Q k) ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 ∧
    AspisCampaign.failureProbability D s k ≤ 1 := by
  rw [← liftVerdict_probability D s k]
  exact failureProbability_100bit D (liftVerdict s) Q k
    ((liftVerdict_budget D s Q k).mpr budget)

/-- Observation composition has no oracle calls and is applied after record
has completed. It changes neither the current verifier's reads nor its verdict. -/
theorem observation_timing {O : Type} (D : LiteralByteProtocol.Decoder)
    (input : Input) (obs : VerifierRun → O) (next : O → Strategy) (pre : Log) :
    run D (submitObserved input obs next) pre =
      bind (OracleProgramRecording.record
        (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)) (fun v =>
      bind (run D (next (obs v)) (pre ++ label .verifier v.1)) (fun rest =>
        .done (rest.1, ⟨pre, input, v.1, v.2⟩ :: rest.2))) := rfl

#check @campaign
#check @campaign_verdict_corollary
#print axioms liftVerdict_eval
#print axioms liftVerdict_counts
#print axioms liftVerdict_budget
#print axioms liftVerdict_probability
#print axioms campaign_verdict_corollary
#print axioms observation_timing
end AspisCampaign.Observed
end
