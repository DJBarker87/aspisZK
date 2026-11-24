import AspisRRKS17Collision
import AspisRRKS60Codec

/-! Separate collision bounds for a parameterized campaign decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS85
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS3 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem collision_masses (node : Node) (D : LiteralByteProtocol.Decoder) (A : Adv)
    (k N : Nat)
    (hbudget : ∀ H : Bytes → State,
      (eval H (camp D (decision node) A k [] [])).1.length ≤ N) :
    (lazyMean (camp D (decision node) A k [] []) emptyTable
      (fun v => indicator (BinCombinedMerkleCollision.Coll
        SelectedTranscriptParams.params.iv (N+1111) v)) ≤
      BinCombinedMerkleCollision.kappa (N+1111)) ∧
    (lazyMean (camp D (decision node) A k [] []) emptyTable
      (fun v => indicator (hitsBad (AllAddressCollision.bad
        SelectedTranscriptParams.params.iv AspisRR.RoundKS60.nodeCTarget (N+1111))
          emptyTable v.1)) ≤ 6 * ((N+1111 : Nat) : ℚ)^2 / (256^32 : ℚ)) := by
  constructor
  · exact AspisRR.RoundKS17.camp_collision_mass D (decision node) A k N hbudget
  · apply AspisRR.RoundKS60.nodeC_collision_mass
    intro H
    exact (firstReads_le_length3 _ _).trans ((hbudget H).trans (Nat.le_add_right _ _))

#print axioms collision_masses
end AspisRR.RoundKS85
end
