import AspisRR263Attach
import AspisRRKS18Collision

/-! Pointwise collision exclusion for the repeated verifier pass. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round263
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

theorem selected_collision_exclusion (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (before V tail : List (Bytes × State)) (inp : Input) (Q : Nat)
    (hp : eval H P = (before, inp))
    (hv : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1 = V)
    (hc : ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111)
      ((before ++ V) ++ tail, ())) :
    ¬ RecordedBinaryExperimentBin.binaryCollision (Q+1111)
      (eval H (AspisR33.FailureBound.expE D P)) := by
  intro hit
  apply hc
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred (Q+1111)) emptyTable ((before ++ V) ++ tail)
  apply TraceAppend.hitsBad_of_prefix
  apply AspisRR.RoundKS18.repeat_collision
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred (Q+1111)) emptyTable
    (eval H (AspisR33.FailureBound.expE D P)).1 at hit
  rw [(exp_of_eval D P H before inp hp).1, hv] at hit
  exact hit

#print axioms selected_collision_exclusion
end AspisRR.Round263
end
