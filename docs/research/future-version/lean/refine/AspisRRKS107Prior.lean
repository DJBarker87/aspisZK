import AspisRRKS106Actual

/-! A finite unrestricted-byte trace illustrating first-occurrence order. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS107
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.AdaptiveFirstReadLaw
open AspisR1

def s (n : AspisV8R19.DuplexFrames.Byte) : State := fun _ => n

def exampleTrace : List (Bytes × State) := [([], s 1), ([0], s 2), ([], s 1)]

theorem repeated_early_frame :
    Read (BinRawByteCutRecovery.cut exampleTrace [0]) [] ∧
    firstIdx ([] : Bytes) exampleTrace < firstIdx ([0] : Bytes) exampleTrace ∧
    ∀ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j [] ≠ some (s 3) := by
  constructor
  · simp [BinRawByteCutRecovery.cut, exampleTrace, firstIdx, Read]
  constructor
  · simp [exampleTrace, firstIdx]
  · intro j
    fin_cases j <;> simp [AspisRR.RoundKS60.nodeCTarget,
      BinRawByteCollisionTargets.pred, BinRawByteCollisionTargets.fixed,
      BinRawByteCollisionTargets.trailing, BinRawByteCollisionTargets.child,
      BinMerkleNodeCodec.parse]

theorem example_no_charged_collision :
    ¬ hitsBad (AllAddressCollision.bad (s 0) AspisRR.RoundKS60.nodeCTarget 2)
        emptyTable exampleTrace ∧
    ¬ BinCombinedMerkleCollision.Coll (s 0) 2 (exampleTrace, ()) := by
  simp [exampleTrace, hitsBad, AllAddressCollision.bad, emptyTable, AspisV8PairedCommitment.put,
    AspisRR.RoundKS60.nodeCTarget, BinCombinedMerkleCollision.Coll,
    BinRawByteCollisionTargets.event, BinRawByteCollisionTargets.pred,
    BinRawByteCollisionTargets.fixed, BinRawByteCollisionTargets.trailing,
    BinRawByteCollisionTargets.child, BinMerkleNodeCodec.parse,
    BinMerkle32Path.nodeInput, s, funext_iff]

def exampleOracle (a : Bytes) : State := if a = [] then s 1 else s 2

theorem example_consistent : ∀ q ∈ exampleTrace, q.2 = exampleOracle q.1 := by
  simp [exampleTrace, exampleOracle]

theorem example_budget : firstReads emptyTable exampleTrace ≤ 2 := by
  simp [exampleTrace, firstReads, emptyTable, AspisV8PairedCommitment.put]

#print axioms example_consistent
#print axioms example_budget
#print axioms repeated_early_frame
#print axioms example_no_charged_collision
end AspisRR.RoundKS107
end
