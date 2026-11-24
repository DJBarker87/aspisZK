import AspisRRKS48Rows
import AspisRRKS40Terminal

/-! Accepted nodeC rows and terminal authentication share the same parsed run. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS54
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.Round50
attribute [local instance] Classical.propDecidable

-- The elaboration of this composed authentication theorem needs a larger heartbeat budget.
set_option maxHeartbeats 800000 in
theorem accepted_aligned_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q i, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      (eval H (mergedAll separatedNode p q)).2 = true ∧
      AspisR1.OraclePortStoredDecisionDraftC4.input p q
        (take33 (reached40 D (canon P) H)) = some i ∧
      verifySR33 (typedRows p q (reached40 D (canon P) H)) i = true ∧
      AspisR1.OraclePortReaderPlumbingC6.reword
        (AspisR1.BinCompiledRunWordStability.wordsFromRun D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
        (typedRows p q (reached40 D (canon P) H)) =
          AspisR33.Checked.rows40 D (decision separatedNode) (canon P) H ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q
                (eval H (HitMass.original D (decision separatedNode) (canon P))) := by
  obtain ⟨p,q,i,hp,hq,hm,hi,hv,rows⟩ := AspisRR.RoundKS48.accepted_aligned D P H ha
  obtain ⟨p',q',hp',hq',auth⟩ := AspisRR.RoundKS40.terminal_auth D (canon P) H iv Q ha budget
  have peq : p' = p := Option.some.inj (hp'.symm.trans hp)
  have qeq : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'; subst q'
  exact ⟨p,q,i,hp,hq,hm,hi,hv,rows,auth⟩

#print axioms accepted_aligned_terminal
end AspisRR.RoundKS54
end
