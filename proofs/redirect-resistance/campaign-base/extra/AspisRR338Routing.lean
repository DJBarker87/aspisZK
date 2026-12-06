import AspisRR337Routing
import AspisRR333Receipts

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round77 AspisRR.Round98 AspisRR.RoundKS9

/-- Both item-29 child edges follow from the retained collision complement. -/
theorem retained_collision_children_order (H : Bytes → State) (iv left right : State)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (a b : Bytes) (childA : Read log a) (childB : Read log b)
    (parent : Read log (nodeC 0xFF left right))
    (answerA : H a = left) (answerB : H b = right) :
    Before log a (nodeC 0xFF left right) ∧ Before log b (nodeC 0xFF left right) := by
  rw [Round337.nodeC_eq_binary] at parent ⊢
  exact ⟨BinRawByteCollisionTargets.child_before_node iv H log Q consistent budget clean
      (OracleDecisionMultiTree.children left right) 0 a childA parent answerA,
    BinRawByteCollisionTargets.child_before_node iv H log Q consistent budget clean
      (OracleDecisionMultiTree.children left right) 1 b childB parent answerB⟩

#print axioms retained_collision_children_order
#print axioms Round333.arbitrary_decision_parser_obstruction
end AspisRR.Round338
end
