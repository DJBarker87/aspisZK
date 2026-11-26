import AspisRR331Chain
import AspisRRKS60Codec
import BinGrammar

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round337
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round77 AspisRR.Round98 AspisRR.RoundKS9

/-- The X22 binary node grammar is exactly the separated nodeC grammar. -/
theorem nodeC_eq_binary (left right : State) :
    nodeC 0xFF left right = BinMerkle32Path.nodeInput
      (OracleDecisionMultiTree.children left right) := by
  rw [BinGrammar.nodeInput_slices]
  simp [nodeC, bytes, OracleDecisionMultiTree.children]

/-- In X22 the retained collision event already enforces left-child order. -/
theorem retained_collision_left_order (H : Bytes → State) (iv left right : State)
    (log : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (budget : firstReads emptyTable log ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q (log,()))
    (child : Read log []) (parent : Read log (nodeC 0xFF left right))
    (answer : H [] = left) : Before log [] (nodeC 0xFF left right) := by
  rw [nodeC_eq_binary] at parent ⊢
  exact BinRawByteCollisionTargets.child_before_node iv H log Q consistent budget clean
    (OracleDecisionMultiTree.children left right) 0 [] child parent answer

/-- Exact negation of round 333's retained_collision_left_order_obstruction;
the previous-format existential is false after the format switch. -/
theorem previous_format_obstruction_false :
    ¬ (∃ (H : Bytes → State) (iv left right value : State) (log : List (Bytes × State)),
      log = [([1],right),(nodeC 0xFF left right,value),([],left)] ∧
      (∀ av ∈ log, av.2 = H av.1) ∧ firstReads emptyTable log ≤ 3 ∧
      ¬ BinCombinedMerkleCollision.Coll iv 3 (log,()) ∧
      Read log [] ∧ Read log (nodeC 0xFF left right) ∧ H [] = left ∧
      ¬ Before log [] (nodeC 0xFF left right)) := by
  rintro ⟨H,iv,left,right,value,log,_,consistent,budget,clean,child,parent,answer,noOrder⟩
  exact noOrder (retained_collision_left_order H iv left right log 3
    consistent budget clean child parent answer)

#print axioms nodeC_eq_binary
#print axioms retained_collision_left_order
#print axioms previous_format_obstruction_false
end AspisRR.Round337
end
