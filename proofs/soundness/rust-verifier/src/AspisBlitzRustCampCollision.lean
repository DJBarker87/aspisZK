import AspisBlitzRustCampModelBridge

/-! A model campaign bound with one explicit shared-log collision term.
This is a predecessor for Rust transport, not a Rust campaign theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustCamp
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14 AspisRR.RoundKSC2
attribute [local instance] Classical.propDecidable

def modelFailureOrCollision (D : LiteralByteProtocol.Decoder) (N : Nat)
    (v : View Bytes State (List RunView)) : ℚ :=
  mean (fun coins : GSConcreteByteDecoderBank.RawCoins => indicator
    ((∃ r ∈ v.2, nodeFails D r coins) ∨
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N v))

theorem model_union_pointwise (D : LiteralByteProtocol.Decoder) (N : Nat)
    (v : View Bytes State (List RunView)) :
    modelFailureOrCollision D N v ≤ nodeCampMass D v.2 +
      indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N v) := by
  unfold modelFailureOrCollision nodeCampMass
  calc
    _ ≤ mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (∃ r ∈ v.2, nodeFails D r coins) +
          indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv N v)) :=
      mean_mono (fun _ => indicator_or_le _ _)
    _ = _ := by rw [mean_add, mean_const]

/-- All submissions and statements are chosen by A, with one shared oracle.
The extra term is charged once on the full log, not once per fixed input. -/
theorem model_campaign_failure_or_collision
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk : 1 ≤ k)
    (hq : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
      (modelFailureOrCollision D (Q + k * 1111)) ≤
        ((Q : ℚ) + k) / (2 : ℚ)^100 + BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have budget := budget_of_adv_nodeC D A k Q hq
  have collision := BinCombinedMerkleCollision.mass SelectedTranscriptParams.params.iv
    (Q + k * 1111) (camp D (decision separatedNode) A k [] [])
    (fun H => (AspisRR.RoundKS3.firstReads_le_length3 _ _).trans (budget H))
  have failure := AspisRR.RoundKSC5.campaign_D4_final D A k Q hk hq
  calc
    _ ≤ lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
        (fun v => nodeCampMass D v.2 +
          indicator (BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
            (Q + k * 1111) v)) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun H => model_union_pointwise D _ _)
    _ = nodeCampaignWin D A k + lazyMean (camp D (decision separatedNode) A k [] [])
        emptyTable (fun v => indicator (BinCombinedMerkleCollision.Coll
          SelectedTranscriptParams.params.iv (Q + k * 1111) v)) := by
      rw [lazyMean_add]
      rfl
    _ ≤ _ := add_le_add failure collision

#check model_union_pointwise
#print axioms model_union_pointwise
#check model_campaign_failure_or_collision
#print axioms model_campaign_failure_or_collision
end AspisBlitzRustCamp
