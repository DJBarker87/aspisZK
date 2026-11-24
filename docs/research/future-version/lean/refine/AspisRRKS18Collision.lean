import AspisRRKS17Collision

/-! Collision-event transport for an arbitrary decision and a repeated verifier segment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS18
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS3
attribute [local instance] Classical.propDecidable

/-- A collision in the selected single-pass prefix survives in the campaign log. -/
theorem collision_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (k N : Nat) (H : Bytes → State) (i : Nat) (hi : i < k) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (AspisR33.HitMass.original D d (pre D d A i [] []))) →
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (camp D d A k [] [])) := by
  intro hc
  obtain ⟨tail, ht⟩ := camp_prefix_orig D d A H k [] [] i hi
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred N) emptyTable
    (eval H (AspisR33.HitMass.original D d (pre D d A i [] []))).1 at hc
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred N) emptyTable (eval H (camp D d A k [] [])).1
  rw [ht]
  exact TraceAppend.hitsBad_of_prefix _ _ _ _ hc

/-- Replaying exactly the same verifier segment cannot introduce a fresh collision event. -/
theorem repeat_collision (N : Nat) (prover verifier : List (Bytes × State)) :
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable (prover ++ verifier ++ verifier) →
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable (prover ++ verifier) := by
  exact hitsBad_dup _ _ _ _

/-- A collision in a single-pass prefix followed by its repeated verifier segment
is a collision of the shared campaign. -/
theorem collision_replayed_prefix (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv)
    (k N : Nat) (H : Bytes → State) (i : Nat) (hi : i < k) :
    hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred N) emptyTable
      ((eval H (pre D d A i [] [])).1 ++
       (eval H (AspisR33.HitMass.verifier D d (eval H (pre D d A i [] [])).2)).1 ++
       (eval H (AspisR33.HitMass.verifier D d (eval H (pre D d A i [] [])).2)).1) →
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N
      (eval H (camp D d A k [] [])) := by
  intro hc
  apply collision_prefix D d A k N H i hi
  change hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred N) emptyTable
    (eval H (AspisR33.HitMass.original D d (pre D d A i [] []))).1
  rw [AspisR33.HitMass.original_eval]
  exact repeat_collision N _ _ hc

#print axioms collision_replayed_prefix
#print axioms collision_prefix
#print axioms repeat_collision
end AspisRR.RoundKS18
end
