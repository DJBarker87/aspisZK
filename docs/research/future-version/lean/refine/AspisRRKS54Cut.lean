import AspisRRKS52Trace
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
theorem accepted_cut_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    ∃ p q, parseReachedS (input (canon P) H).stored (reached40 D (canon P) H) = some p ∧
      queries (take33 (reached40 D (canon P) H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
      ∀ (layer : Nat → State) (b : Bytes),
        layer (index q kind pos) = H b →
        AspisRR.RoundKS51.cutRoot H 18 layer (index q kind pos) = committedRoot p kind →
        RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
          (b :: AspisRR.RoundKS52.cutInputs H 18 layer (index q kind pos)) →
        leaf p kind pos = b ∨ BinCombinedMerkleCollision.Coll iv Q
          (eval H (HitMass.original D (decision separatedNode) (canon P))) := by
  obtain ⟨p,q,hp,hq,auth⟩ := AspisRR.RoundKS40.terminal_auth D (canon P) H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos layer b start root recorded
  obtain ⟨path,_,compare⟩ := auth kind hk pos hpos
  have traceEq : AspisRR.RoundKS23.trace (AspisRR.RoundKS51.cutPath H 18 layer (index q kind pos)) (H b) H =
      AspisRR.RoundKS52.cutInputs H 18 layer (index q kind pos) := by
    rw [← start]
    exact AspisRR.RoundKS52.cutPath_trace H 18 layer (index q kind pos)
  have rootEq : AspisRR.RoundKS23.fold (AspisRR.RoundKS51.cutPath H 18 layer (index q kind pos)) (H b) H =
      committedRoot p kind := by
    rw [← start, AspisRR.RoundKS51.cutPath_root]
    exact root
  have recEq : RecordedInputs H (eval H (HitMass.original D (decision separatedNode) (canon P))).1
      (b :: AspisRR.RoundKS23.trace (AspisRR.RoundKS51.cutPath H 18 layer (index q kind pos)) (H b) H) := by
    rw [traceEq]
    exact recorded
  rcases compare _ b recEq rootEq with good | collision
  · exact Or.inl good.1
  · exact Or.inr collision

#print axioms accepted_cut_auth
end AspisRR.RoundKS54
end
