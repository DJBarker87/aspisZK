import AspisRR265Rows
import AspisRR263Attach

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round265
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

/-- The charged run is a prefix of the selected complete verifier pass. -/
theorem charged_selected_prefix (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (before V : List (Bytes × State)) (inp : Input)
    (hp : eval H P = (before, inp))
    (hv : (eval H (HitMass.verifier D dV_aspisR33 inp)).1 = V) :
    ∃ tail, before ++ V = (eval H (ChargePrefix.charged D P)).1 ++ tail := by
  obtain ⟨tail, ht⟩ := AspisR33.FinalRun.original_split D (canon P) H
  rw [AspisR33.HitMass.original_eval, canon_eval, hp] at ht
  simp only at ht
  rw [AspisRR.Round224.verifier_canonInput, hv] at ht
  refine ⟨tail, ?_⟩
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval]
  exact ht

#print axioms charged_selected_prefix
end AspisRR.Round265
end
