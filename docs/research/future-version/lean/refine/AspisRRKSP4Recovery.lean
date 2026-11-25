import AspisRRKSP4RowsOrder
import AspisRRKSP3RowsRecovery
import AspisRRKS116Recovery

/-! Unconditional recovery at both enriched query-adjacent rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisRR.RoundKS115 (frame)
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision
  AspisRR.RoundKS79.wordsFromRun transcriptR33

theorem frame_eq_first (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (n : Nat) (hn : n < 33) (a : Bytes)
    (hf : firstCell (chainR33 (pr D) (input P H).stored H (input P H).statement
      (input P H).proof n) = some a) : frame D P H n = a := by
  rw [chain_first33 D (AspisRows40.Protocol.protocol D).extract _ H _ _ n hn] at hf
  change firstCell (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D
    (AspisRows40.Protocol.protocol D).extract).transcript H (input P H).statement
      (input P H).proof n) ((input P H).proof n)) = some a at hf
  rw [LiteralByteProtocol.transcript_eq] at hf
  unfold frame
  rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H n (by omega)]
  unfold RawCutWordsFromView.frame
  change (firstCell (LiteralByteSampler.samp n ((LiteralByteProtocol.protocol D).transcript H
    (input P H).statement (input P H).proof n) ((input P H).proof n))).getD [] = a
  rw [LiteralByteProtocol.transcript_eq, hf]
  rfl

theorem query_rows_recovery (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (bad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (coll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ (n : Nat), 31 ≤ n → n < 33 → ∀ (k : Fin 3) (pos : Nat), pos < 22 → ∀ a,
      firstCell (chainR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof n) = some a →
      AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS23.node
        (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
        (tag k.val) (width k.val) (BinMultiproof.slots 18 (index q k.val pos))
        (OraclePortBatchDraft.committedRoot p k.val) =
        some (OraclePortPackedChoiceC4.payload p k.val pos, salt p k.val pos) := by
  obtain ⟨p,q,hp,hq,rec⟩ := AspisRR.RoundKSP3.row31_enriched_recovery
    AspisRR.RoundKS116.recovery_at31 D P H iv Q ha budget bad coll
  refine ⟨p,q,hp,hq,?_⟩
  intro n lo hi k pos hpos a hf
  by_cases eq : n = 31
  · subst n
    exact rec k pos hpos a hf
  · have eq : n = 32 := by omega
    subst n
    obtain ⟨early,first,_⟩ := AspisRR.RoundKS105.actual_frame_exists40 separatedNode D
      (canon P) H 31 (by omega)
    have firstEnriched := first
    rw [← FinalDecoding.chain_enriched D _
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P))))) H _ _ 31]
      at firstEnriched
    have found := rec k pos hpos early firstEnriched
    have firstA := hf
    dsimp only [OraclePortStoredExperimentC4.enrich] at firstA
    rw [FinalDecoding.chain_enriched] at firstA
    have order := row31_before32 D (canon P) H iv Q ha budget bad
    rw [frame_eq_first D (canon P) H 31 (by omega) early first,
      frame_eq_first D (canon P) H 32 (by omega) a firstA] at order
    exact (AspisRR.RoundKSH2.recovery_later_cut AspisRR.RoundKS23.node iv Q H _
      (FS.eval_consistent H _) budget early a order _ _ _ _ _ found).resolve_right coll

#print axioms frame_eq_first
#print axioms query_rows_recovery
end AspisRR.RoundKSP4
end
