import AspisRRKSP3Assembly
import AspisR33CleanFactsCore

/-! Source-format prerequisites derived on the actual accepted nodeC run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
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

attribute [local irreducible] RWireCheckedFormat.Format FinalShape.LatePayload
  transcriptR33 HitMass.original
  AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS14.decision

theorem accepted_clean_shapes (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
      (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
    RWireCheckedFormat.Format i.proof ∧
    RWireCheckedFormat.Format (enrich w i).proof ∧
    i.statement.tag = 2 ∧
    FinalShape.LatePayload i.proof ∧
    FinalShape.LatePayload (enrich w i).proof := by
  dsimp only
  obtain ⟨_, _, _, _, h⟩ := AspisRR.RoundKS86.canonical_nodeC_checks_or_collision
    D P H iv Q ha budget
  rcases h with h | h | h
  · exact False.elim (hc h)
  · exact False.elim (hb h)
  obtain ⟨checks⟩ := h
  have fmt := CleanFacts.format_of_checks D _ H _ _ checks
  have late := FinalShape.latePayload_of_checks D _ H _ _ checks
  have fmt0 := RWireCheckedFormat.format_of_enrich _ _ fmt
  have late0 := (FinalShape.latePayload_enrich _ _).mp late
  have tag := (AspisRR.RoundKS20.accepted_guard separatedNode D (canon P) H ha).1
  change (transcriptR33 (pr D) (input (canon P) H).stored H
    (input (canon P) H).statement (input (canon P) H).proof 40).statement.tag = 2 at tag
  rw [AspisR33.transcript_statement] at tag
  exact ⟨fmt0, fmt, tag, late0, late⟩

#print axioms accepted_clean_shapes
end AspisRR.RoundKSP3
end
