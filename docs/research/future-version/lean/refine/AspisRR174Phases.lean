import AspisRR174Eligible

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRR.Round174
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.callCode Round168.Fixed.sample
  Round168.Fixed.campaign Round168.campaign Round104.materialize

/-- The sampler, both honest calls and every terminal read are retained.
The tree/semantic/opening split is stated separately, on this same log. -/
def phaseLog (tape : Nat → State) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) : List (Bytes × State) :=
  let call := fun a : Fin 2 =>
    let b := Round156.base a.val
    let σ := Round168.Fixed.saltAt tape H b
    Round163Core.indexedLog σ b H 18 0 ++
      Round173.semanticLog H Round155.fixedPublic (Round163Core.indexedValue σ b H 18 0) ++
      [(Round163Core.indexedAddress σ b 0,H (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1,H (Round163Core.indexedAddress σ b 1))]
  Round168.Fixed.sampleLog tape H 0 ++ call 0 ++
    Round168.Fixed.sampleLog tape H 1 ++ call 1 ++
      (Round168.Fixed.probe,H Round168.Fixed.probe) ::
        (eval H (Round168.Fixed.terminal tape f D H)).1

theorem campaign_phase_log (tape : Nat → State) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (run H (Round168.Fixed.campaign tape f D)).1 = phaseLog tape f D H := by
  rw [(Round168.Fixed.actual tape f D H).1]
  rw [(Round173.campaign_call_phases tape H).1,(Round173.campaign_call_phases tape H).2]
  rfl

/-- Exact logical-cell phase law for every complete-view score. The output
still includes the original hits, visits, histories, submitted bytes and decision. -/
theorem campaign_phase_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (score : View Bytes State Round56.Observation → ℚ) :
    lazyMean (Round104.materialize (Round168.campaign coins f D)) emptyTable score =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          Round171.renewalMean
            (Round172.logicalReads (stagedTable coins salt labels)
              (Round104.materialize (Round168.campaign coins f D)))
            (fun r => score r.2))
        else Round171.renewalMean
          (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable)
            (Round104.materialize (Round168.campaign coins f D)))
          (fun r => score r.2)) := by
  rw [eligible_presampling coins]
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    exact mean_congr (fun labels => Round172.logical_reads_law _ _ _)
  · simp only [if_neg good]
    exact Round172.logical_reads_law _ _ _

/-- The same pre-sampling/logical-cell composition is independent of any
restriction on the program after the honest calls. -/
theorem continuation_phase_law {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        Round171.renewalMean (Round172.logicalReads (stagedTable coins salt labels) p)
          (fun r => score r.2))
      else Round171.renewalMean
        (Round172.logicalReads (Round102.install (Round168.address coins) salt emptyTable) p)
        (fun r => score r.2)) := by
  rw [eligible_presampling coins]
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    exact mean_congr (fun labels => Round172.logical_reads_law _ _ _)
  · simp only [if_neg good]
    exact Round172.logical_reads_law _ _ _

/-- No additional birthday allowance: the noninjective salt branch already
has Collision and contributes zero to chargedTerminal, before normalization. -/
theorem charged_terminal_law (coins : Fin Round168.coinCount)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    Round154.mass (Round168.campaign coins f D)
        (Round170.chargedTerminal D iv Round168.Fixed.Q) =
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then mean (fun labels : Fin B → State =>
          lazyMean (Round104.materialize (Round168.campaign coins f D))
            (stagedTable coins salt labels)
            (fun r => if Round170.chargedTerminal D iv Round168.Fixed.Q r.2 then (1:ℚ) else 0))
        else 0) := by
  unfold Round154.mass
  rw [eligible_presampling coins]
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
  · simp only [if_neg good]
    calc
      _ = lazyMean (Round104.materialize (Round168.campaign coins f D))
          (Round102.install (Round168.address coins) salt emptyTable) (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        rw [Round104.materialize_eval]
        have paid := Round170.campaign_noninjective_salt_paid coins salt H good f D iv
        have absent : ¬ Round170.chargedTerminal D iv Round168.Fixed.Q
            (run (complete (Round102.install (Round168.address coins) salt emptyTable) H)
              (Round168.campaign coins f D)) := fun hit => hit.2 paid
        simp only [if_neg absent]
      _ = 0 := lazyMean_const _ _ _

#print axioms campaign_phase_log
#print axioms campaign_phase_law
#print axioms continuation_phase_law
#print axioms charged_terminal_law
end AspisRR.Round174
end
