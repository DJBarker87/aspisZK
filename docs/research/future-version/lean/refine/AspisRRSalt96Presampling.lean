import AspisRRSalt17Lazy
import AspisRRSalt95Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt96
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17 AspisRR.RoundSalt46
attribute [local instance] Classical.propDecidable

/-- Pre-sampling preserves every observation event on the installed nodeC END trace. -/
theorem installed_event_presampling {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    Round154.mass (RoundSalt74.genI nodeC D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (RoundSalt74.genI nodeC D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) ∧
    ∀ (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) i,
      complete (Round102.install (derivAddress D t) values emptyTable) H
        (derivAddress D t i) = values i := by
  refine ⟨?_, ?_⟩
  · apply Round164.event_log_law
    exact (inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective
  · intro values H i
    exact complete_cached _ H _ _ (Round102.install_at (derivAddress D t)
      ((inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective)
      values emptyTable i)

/-- The missing-event split holds on each oracle completion used in that law. -/
theorem presampled_missing_split {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (missing : RoundSalt94.missingLabel nodeC dec
      (run (complete (Round102.install (derivAddress D t) values emptyTable) H)
        (RoundSalt74.genI nodeC D (tapeOf t) C dec))) :
    let z := run (complete (Round102.install (derivAddress D t) values emptyTable) H)
      (RoundSalt74.genI nodeC D (tapeOf t) C dec)
    Round56.MissingLabelSHA dec z ∨
      ∃ id, Round133.HiddenLabelQuery (RoundSalt95.terminalReads dec z)
        (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id) :=
  RoundSalt95.campaign_missing_split D (tapeOf t) C dec _ missing

#print axioms installed_event_presampling
#print axioms presampled_missing_split
end AspisRR.RoundSalt96
end
