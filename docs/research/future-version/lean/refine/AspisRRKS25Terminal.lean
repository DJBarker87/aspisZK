import AspisRRKS22Clean
import AspisOneTxMergedRecovery

/-! Accepted parameterised terminal runs execute each merged tree. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS25
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

 theorem accepted_merged (node : Node) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision node) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → (eval H (merged node p q kind)).2 = true ∧
        ∀ a, Read (eval H (merged node p q kind)).1 a →
          Read (eval H (mergedAll node p q)).1 a := by
  obtain ⟨p,q,_,_,hp,hq,hm,_⟩ := RoundKS22.accepted_parts node D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk
  have member : merged node p q kind ∈ [0,1,2].map (merged node p q) := by
    apply List.mem_map.mpr
    refine ⟨kind,?_,rfl⟩
    interval_cases kind <;> simp
  exact ⟨short_accepted H _ hm _ member, fun a h => short_read H _ hm _ member a h⟩

#print axioms accepted_merged
end AspisRR.RoundKS25
end
