import AspisRRKSP3Assembly

/-! Conditional recovery at the enriched query frame's actual first-read table. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSP3
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisCharge40
attribute [local instance] Classical.propDecidable

open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortAllSelectedRecoveryC6
attribute [local irreducible] transcriptR33 HitMass.original
  AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS14.decision

theorem row31_enriched_recovery (recovery : AspisRR.RoundKSW1.RecoveryAt31)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ a,
        firstCell (chainR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 31) = some a →
        AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
          (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
          (OraclePortAllSelectedRecoveryC6.tag k.val) (OraclePortAllSelectedRecoveryC6.width k.val)
          (BinMultiproof.slots 18 (OraclePortSelectedDraft.index q k.val pos))
          (OraclePortBatchDraft.committedRoot p k.val) =
            some (OraclePortPackedChoiceC4.payload p k.val pos, OraclePortAllSelectedRecoveryC6.salt p k.val pos) := by
  obtain ⟨p, q, hp, hq, hr⟩ := recovery D (canon P) H iv Q ha budget
  refine ⟨p, q, hp, hq, ?_⟩
  intro k pos hpos a hf
  obtain ⟨frame, hframe, he⟩ := hr k pos hpos
  rcases he with he | he | he
  · exact False.elim (hc he)
  · exact False.elim (hb he)
  dsimp only [OraclePortStoredExperimentC4.enrich] at hf
  rw [FinalDecoding.chain_enriched] at hf
  have eq : frame = a := Option.some.inj (hframe.symm.trans hf)
  exact eq ▸ he

#print axioms row31_enriched_recovery
end AspisRR.RoundKSP3
end
