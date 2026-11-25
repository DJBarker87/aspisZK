import AspisRRKSH3Order
import RWireRawBoundedCollision
import TraceAppend

/-! The fixed-state raw bridge uses an event already excluded by Coll. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSH5
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

abbrev iv0 : State := SelectedTranscriptParams.params.iv

theorem raw_collision_excluded {O : Type} (iv : State) (Q : Nat)
    (v : View Bytes State O) (collision : ¬ BinCombinedMerkleCollision.Coll iv Q v) :
    ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable v.1 := collision

theorem bridge_exclusions (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q (tr, ())) :
    (¬ hitsBad (badColl SelectedTranscriptParams.params Q) emptyTable
      (RawBoundedTrace.trace SelectedTranscriptParams.L tr)) ∧
    (¬ hitsBad (ParsedStateCollision.bad
      (TrailingStateFrame.tailState (L := SelectedTranscriptParams.L)) Q) emptyTable
      (RawBoundedTrace.trace SelectedTranscriptParams.L tr)) := by
  have raw := raw_collision_excluded iv0 Q (tr, ()) collision
  exact ⟨RWireRawBoundedCollision.no_duplex_collision SelectedTranscriptParams.params
    H tr Q consistent budget raw,
    RWireRawBoundedCollision.no_tail_collision iv0 H tr Q consistent budget raw⟩

theorem prefix_exclusions (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv0 Q
      (eval H (HitMass.original D (decision separatedNode) P))) :
    firstReads emptyTable (FinalRun.proverPrefix D P H) ≤ Q ∧
    ¬ hitsBad (AllAddressCollision.bad iv0 BinRawByteCollisionTargets.pred Q)
      emptyTable (FinalRun.proverPrefix D P H) := by
  obtain ⟨tail, split⟩ := AspisRR.RoundKSH3.original_prefix_split separatedNode D P H
  change (eval H (HitMass.original D (decision separatedNode) P)).1 =
    FinalRun.proverPrefix D P H ++ tail at split
  have raw := raw_collision_excluded iv0 Q _ collision
  rw [split] at budget raw
  exact ⟨(TraceAppend.firstReads_le_append _ _ _).trans budget,
    fun hit => raw (TraceAppend.hitsBad_of_prefix _ _ _ tail hit)⟩

#print axioms raw_collision_excluded
#print axioms bridge_exclusions
#print axioms prefix_exclusions
end AspisRR.RoundKSH5
end
