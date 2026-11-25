import AspisRRKS86Terminal
import AspisR33CleanFactsCore
import AspisR33FinalLiteral

/-! Final-row syntax derived from accepted canonical nodeC runs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH3
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_final_shape (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    i.statement.tag = 2 ∧ RWireCheckedFormat.Format i.proof ∧
      RWireCheckedFormat.Format (enrich w i).proof ∧
      FinalShape.LatePayload (enrich w i).proof ∧
      FinalLiteral.LateLiteral (enrich w i).proof ∧
      FinalLegacy.Valid40 (enrich w i).proof := by
  dsimp only
  let i := input (canon P) H
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
    (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
  obtain ⟨_, _, _, _, checks⟩ :=
    AspisRR.RoundKS86.canonical_nodeC_checks_or_collision D P H iv Q accepted budget
  have checks := (checks.resolve_left clean).resolve_left collision
  obtain ⟨checks⟩ := checks
  have format := CleanFacts.format_of_checks D i.stored H i.statement (enrich w i).proof checks
  have late := FinalShape.latePayload_of_checks D i.stored H i.statement (enrich w i).proof checks
  have baseLate : FinalShape.LatePayload i.proof :=
      (FinalShape.latePayload_enrich w i.proof).mp late
  have literal : FinalLiteral.LateLiteral i.proof := by
    change FinalShape.LatePayload (eval H (canon P)).2.proof at baseLate
    rw [canon_eval] at baseLate
    change FinalLiteral.LateLiteral (eval H (canon P)).2.proof
    rw [canon_eval]
    exact FinalLiteral.lateLiteral_of_canon _ baseLate
  have enrichedLiteral := FinalLiteral.lateLiteral_enrich w i.proof literal
  exact ⟨(AspisRR.RoundKS20.accepted_guard separatedNode D (canon P) H accepted).1,
      RWireCheckedFormat.format_of_enrich w i.proof format,
      format, late, enrichedLiteral, format.1, enrichedLiteral⟩

theorem accepted_final_messages (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    ∀ n, 33 ≤ n → n < 40 → ∃ b,
      effectiveMessage D i.stored H i.statement (enrich w i).proof n = .payload b := by
  dsimp only
  have shape := accepted_final_shape D P H iv Q accepted budget clean collision
  dsimp only at shape
  intro n hlo hhi
  rw [effectiveMessage_eq]
  exact FinalLiteral.effective_lateLiteral D _ H _ _ shape.2.2.2.2.1 n hlo hhi

#print axioms accepted_final_shape
#print axioms accepted_final_messages
end AspisRR.RoundKSH3
end
