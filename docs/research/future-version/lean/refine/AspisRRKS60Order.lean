import AspisRRKS60Codec

/-! Chronological nodeC-child ordering outside the nodeC collision event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS60
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.UniformStateFirstHit
open AspisR1 AspisRR.RoundKS9

theorem child_before_nodeC (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (hcons : ∀ q ∈ tr, q.2 = H q.1) (hQ : firstReads emptyTable tr ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv nodeCTarget Q) emptyTable tr)
    (l r : State) (j : Fin 2) (a : Bytes)
    (ha : Read tr a) (hn : Read tr (nodeC 0xFF l r))
    (he : H a = if j = 0 then l else r) : Before tr a (nodeC 0xFF l r) := by
  apply AllAddressCollisionTrace.parsed_target_after iv nodeCTarget H tr Q hcons hQ hout
    ⟨j.val, by omega⟩ a (nodeC 0xFF l r) ha hn
  fin_cases j
  · simpa [he] using nodeC_target_left l r
  · simpa [he] using nodeC_target_right l r

#print axioms child_before_nodeC
end AspisRR.RoundKS60
end
