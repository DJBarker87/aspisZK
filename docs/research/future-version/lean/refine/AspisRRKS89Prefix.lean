import AspisRRKS89Read
import AspisR33ChargeHitMass

/-! Enriched row starts occur in the projected execution trace. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS89
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33
open CanonicalCutEnrichedTranscript (Words)

theorem enriched_first_in_projected (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (w : Words) (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (canon P)).2.statement (RawCutTranscriptRun.proof w (eval H (canon P)).2.proof) n) = some a) :
    a ∈ (eval H (HitMass.projected D d P)).1.map Prod.fst := by
  obtain ⟨tail, ht⟩ := HitMass.chronological_prefix D d P H
  rw [ht, List.map_append]
  exact List.mem_append_left _ (enriched_first_read D P H w n a hn hf)

#print axioms enriched_first_in_projected
end AspisRR.RoundKS89
end
