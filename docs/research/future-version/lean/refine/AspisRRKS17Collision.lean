import AspisRRKS16Hit
import AspisRRKS3Campaign

/-! Collision mass and prefix read budget for an arbitrary campaign decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS17
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS3
attribute [local instance] Classical.propDecidable

theorem pre_budget (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State, (eval H (camp D d A k [] [])).1.length ≤ N)
    (i : Nat) (hi : i < k) :
    ∀ H : Bytes → State, (eval H (pre D d A i [] [])).1.length ≤ N := by
  intro H
  obtain ⟨t, ht⟩ := camp_prefix D d A H k [] [] i hi
  have h := hbudget H
  rw [ht, List.length_append] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem camp_collision_mass (D : LiteralByteProtocol.Decoder) (d : Decision) (A : Adv) (k N : Nat)
    (hbudget : ∀ H : Bytes → State, (eval H (camp D d A k [] [])).1.length ≤ N) :
    lazyMean (camp D d A k [] []) emptyTable
      (fun v => indicator
        (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111) v)) ≤
      BinCombinedMerkleCollision.kappa (N+1111) := by
  apply BinCombinedMerkleCollision.mass
  intro H
  exact (firstReads_le_length3 _ _).trans ((hbudget H).trans (Nat.le_add_right _ _))

#print axioms pre_budget
#print axioms camp_collision_mass
end AspisRR.RoundKS17
end
