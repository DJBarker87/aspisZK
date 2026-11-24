import AspisRRSalt17Product
import AspisRR164Terminal

/-! Pre-sampling the genR3 END trace at its derivation addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt17
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt15 AspisRR.RoundSalt16
attribute [local instance] Classical.propDecidable

abbrev DerivIndex (n : Nat) := Fin n × (Fin 24 × Fin 262144)

def derivAddress {n : Nat} (D : R3Data) (t : Fin (8 * n) → NZ) :
    Fin (Fintype.card (DerivIndex n)) → Bytes :=
  fun i => derivAll D (tapeOf t) ((Fintype.equivFin (DerivIndex n)).symm i)

/-- For distinct seeds, pre-sampling the derivation addresses preserves every
observation event on the chronological genR3 END experiment. -/
theorem genR3_event_presampling {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    Round154.mass (genR3 D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) := by
  apply Round164.event_log_law
  exact (inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective

#print axioms genR3_event_presampling
end AspisRR.RoundSalt17
end
