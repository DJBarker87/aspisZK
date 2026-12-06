import AspisRRKS60Order

/-! Child reads propagate into a first-commitment cut at nodeC. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS61
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1
attribute [local instance] Classical.propDecidable

theorem child_in_cut_or_collision (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (frame a : Bytes) (l r : State) (j : Fin 2)
    (childRead : Read tr a)
    (nodeInCut : Read (BinRawByteCutRecovery.cut tr frame) (AspisRR.RoundKS9.nodeC 255 l r))
    (childValue : H a = if j = 0 then l else r) :
    hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
      Read (BinRawByteCutRecovery.cut tr frame) a := by
  by_cases bad : hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr
  · exact Or.inl bad
  · right
    have beforeFrame := (BinRawByteCutRecovery.read_cut_iff tr frame _).mp nodeInCut
    have nodeRead : Read tr (AspisRR.RoundKS9.nodeC 255 l r) := beforeFrame.1
    have beforeNode := AspisRR.RoundKS60.child_before_nodeC iv H tr Q consistent budget bad
      l r j a childRead nodeRead childValue
    exact (BinRawByteCutRecovery.read_cut_iff tr frame a).mpr ⟨beforeNode.1, lt_trans beforeNode.2 beforeFrame.2⟩

#print axioms child_in_cut_or_collision
end AspisRR.RoundKS61
end
