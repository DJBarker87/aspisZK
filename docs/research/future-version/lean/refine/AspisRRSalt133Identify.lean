import AspisRRSalt133Combined

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt131

/-- For a complete oracle, the extra END answers collide exactly when the
named salt-output event occurs, under distinct derivation inputs. -/
theorem extended_collision_identification {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) (H : Bytes → State) :
    (¬ Function.Injective (eval H (extendedEnd D C dec t)).2.2) ↔
      SaltOutputCollision D t H := by
  simp only [extendedEnd, eval_bind, eval, readVector_eval]
  constructor
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i,j,eq,ne⟩ := h
    exact ⟨i,j,fun e => ne ((derivation_inputs_distinct D t ht) e),eq⟩
  · rintro ⟨i,j,ne,eq⟩ inj
    exact ne (congrArg (derivAddress D t) (inj eq))

#print axioms extended_collision_identification
end AspisRR.RoundSalt133
end
