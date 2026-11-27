import AspisRRKS62Nodes

/-! The nodeC child event and recorded table at the commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS62
open FS FS2.Duplex AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem nodeC_cut_child_or_collision (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (frame a : Bytes) (l r : State) (j : Fin 2)
    (childRead : Read tr a)
    (nodeRead : Read (BinRawByteCutRecovery.cut tr frame) (AspisRR.RoundKS9.nodeC 0xFF l r))
    (childValue : H a = if j = 0 then l else r) :
    FS.hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
      (Read (BinRawByteCutRecovery.cut tr frame) a ∧
        ∃ cs, BinMerkleTable.lookup
          (nodes AspisRR.RoundKS23.node (BinRawByteCutRecovery.cut tr frame))
          (H (AspisRR.RoundKS9.nodeC 0xFF l r)) = some cs) := by
  rcases AspisRR.RoundKS61.child_in_cut_or_collision iv H tr Q consistent budget
      frame a l r j childRead nodeRead childValue with bad | child
  · exact Or.inl bad
  · right
    refine ⟨child, ?_⟩
    obtain ⟨⟨input, output⟩, hin, eq⟩ := List.mem_map.mp nodeRead
    dsimp only at eq
    subst input
    have out : output = H (AspisRR.RoundKS9.nodeC 0xFF l r) :=
      consistent _ (List.mem_of_mem_take hin)
    subst output
    have h : (AspisRR.RoundKS23.node (AspisR1.OracleDecisionMultiTree.children l r),
        H (AspisRR.RoundKS9.nodeC 0xFF l r)) ∈ BinRawByteCutRecovery.cut tr frame := by
      simpa [AspisRR.RoundKS23.node, AspisR1.OracleDecisionMultiTree.children] using hin
    exact nodeC_present h

#print axioms nodeC_cut_child_or_collision
end AspisRR.RoundKS62
end
