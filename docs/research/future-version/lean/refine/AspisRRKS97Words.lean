import AspisRRKS97Recovery

/-! Three decoder tables recover the corresponding commitment-cut words. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS97
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path
open CanonicalCutEnrichedTranscript LiteralTableWordChoice
attribute [local instance] Classical.propDecidable

theorem words_or_collision {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (f0 f2 f30 : Bytes) (r0 r2 r30 : State) :
    AspisRR.RoundKS95.words node (tableBefore emptyTable v.1 f0)
      (tableBefore emptyTable v.1 f2) (tableBefore emptyTable v.1 f30) r0 r2 r30 =
    wordsFromMaps
      (fun i => AspisRR.RoundKS79.cutMap node 0x71 480 v.1 f0 r0 i.val)
      (fun i => AspisRR.RoundKS79.cutMap node 0xf1 128 v.1 f2 r2 i.val)
      (fun i => AspisRR.RoundKS79.cutMap node 0x72 128 v.1 f30 r30 i.val) ∨
    BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases bad : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr bad
  · left
    unfold AspisRR.RoundKS95.words AspisRR.RoundKS95.recoverFromTable AspisRR.RoundKS79.cutMap
    congr 1 <;> funext i <;>
      rw [(recovery_or_collision node iv Q H v consistent budget _ _ _ _ _).resolve_right bad]

#print axioms words_or_collision
end AspisRR.RoundKS97
end
