import AspisRR190Extract
import AspisRRKS14Decision

/-! Canonicalisation transport for a parameterised verifier decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS19
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisR33

theorem original_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    eval H (HitMass.original D d (canon P)) =
      ((eval H (HitMass.original D d P)).1,
        (canonInput (eval H (HitMass.original D d P)).2.1,
          (eval H (HitMass.original D d P)).2.2)) := by
  rw [HitMass.original_eval, HitMass.original_eval, canon_eval]
  dsimp only
  rw [AspisRR.Round190.hitmass_verifier_canon]

theorem same_single_canon (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) :
    R16CanonExtractor.Same (view (eval H (HitMass.original D d P)))
      (view (eval H (HitMass.original D d (canon P)))) := by
  rw [original_canon]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [view, canonInput]
  · intro j
    simp only [view, canonInput]
    exact (R16CanonReduction.erase_proof _ j).symm

#print axioms original_canon
#print axioms same_single_canon
end AspisRR.RoundKS19
end
