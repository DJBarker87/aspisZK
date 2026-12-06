import AspisOneTxMergedRecovery
import BinRawByteCollisionTargets

/-! Duplicate leaf occurrences: read coverage and the existing collision event.
These are model lemmas, not a complete emitted-entry refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Collision
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder

/-- One event for all three trees, including C1/C2 equal-query occurrences
and folded-tree occurrences sharing a parent. Distinct *preimages*, not
merely distinct occurrence numbers, are required. -/
def LeafDupColl (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144) : Prop :=
  ∃ kind : Fin 3, ∃ i j : Fin 22,
    index q kind.val i.val = index q kind.val j.val ∧
    leaf p kind.val i.val ≠ leaf p kind.val j.val ∧
    H (leaf p kind.val i.val) = H (leaf p kind.val j.val)

/-- Every occurrence is hashed on a successful merged slot, including
occurrences subsequently coalesced by digest equality. -/
theorem verifyMerged_reads_occurrence (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (kind : Nat) (pos : Fin 22)
    (accepted : (eval H (AspisOneTx.verifyMerged p q kind)).2 = true) :
    Read (eval H (AspisOneTx.verifyMerged p q kind)).1 (leaf p kind pos.val) := by
  obtain ⟨path, _, reads⟩ := AspisOneTx.slotB_path 22 _ _ _ H p q kind pos.val
    (AspisOneTx.sortedAll_mem q kind pos.val pos.isLt) accepted
  exact reads _ (by simp [BinMerkle32Leaf.fullTrace])

/-- A duplicate-preimage collision is already in the bound owner's event
when these successful slots are contained in the consistent bounded log.
The containment premise is a caller obligation, not assumed Rust refinement. -/
theorem leafDupColl_subset (H : Bytes → State) (p : Parsed)
    (q : Fin 22 → Fin 262144) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ a ∈ tr, a.2 = H a.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (accepted : ∀ k : Fin 3, (eval H (AspisOneTx.verifyMerged p q k.val)).2 = true)
    (contains : ∀ k : Fin 3, ∀ a,
      Read (eval H (AspisOneTx.verifyMerged p q k.val)).1 a → Read tr a)
    (collision : LeafDupColl H p q) :
    BinRawByteCollisionTargets.event SelectedTranscriptParams.params.iv Q (tr, ()) := by
  obtain ⟨k,i,j,_,hne,heq⟩ := collision
  by_contra clean
  exact (AllAddressCollisionTrace.outputs_injective SelectedTranscriptParams.params.iv
    BinRawByteCollisionTargets.pred H tr Q consistent budget clean _ _
    (contains k _ (verifyMerged_reads_occurrence H p q k.val i (accepted k)))
    (contains k _ (verifyMerged_reads_occurrence H p q k.val j (accepted k))) hne) heq

#print axioms verifyMerged_reads_occurrence
#print axioms leafDupColl_subset
end AspisRefine.Collision
end
