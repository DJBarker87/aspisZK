import AspisMerkleLevelSibling
import AspisMerkleLevelArithmetic
import AspisMerkleLevelBuffers
import AspisMerkleLevelHead

/-! The existing model's next parent on the source carried-index representation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def occupied (idx : Indices) (n i : Nat) (index : U32) : Prop :=
  i+1 < n ∧ idx.val[i+1]! = index ^^^ 1#u32

attribute [local instance] Classical.propDecidable

theorem levelHead_pending (H : Oracle) (idx : Indices) (cur : Digests)
    (n i : Nat) (index : U32) (nodes : Bytes) (active : i < n)
    (ordered : ((pendingLive idx cur n i index).map Prod.fst).Pairwise (· < ·)) :
    levelHead H (pendingLive idx cur n i index) nodes =
      if occupied idx n i index then
        some ((index.val/2, stateOf (parentDigest H cur.val[i]! cur.val[i+1]!)),
          bufferRange idx cur (i+2) (n-(i+2)), nodes)
      else match AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) with
      | none => none
      | some sibling => some ((index.val/2, H (AspisR1.BinMerkle32Path.nodeInput
          (if index.val % 2 = 0 then
            AspisR1.OracleDecisionMultiTree.children (stateOf cur.val[i]!) sibling
          else AspisR1.OracleDecisionMultiTree.children sibling (stateOf cur.val[i]!)))),
          bufferRange idx cur (i+1) (n-(i+1)), nodes.drop 32) := by
  by_cases more : i+1 < n
  · rw [pendingLive_pair idx cur n i index more] at ordered ⊢
    simp only [List.map_cons] at ordered
    have ascending : index.val < idx.val[i+1]!.val :=
      (List.pairwise_cons.mp ordered).1 _ (by simp)
    have pairing := sibling_test index idx.val[i+1]! ascending
    have tailEq : bufferRange idx cur (i+1) (n-(i+1)) =
        (idx.val[i+1]!.val, stateOf cur.val[i+1]!) ::
        bufferRange idx cur (i+2) (n-(i+2)) := by
      have h : n-(i+1) = (n-(i+2))+1 := by omega
      rw [h, bufferRange_succ]
    by_cases both : idx.val[i+1]! = index ^^^ 1#u32
    · rw [if_pos (show occupied idx n i index from ⟨more,both⟩)]
      simp only [levelHead, pairing.mp both, decide_true, ↓reduceIte,
        List.drop_succ_cons, List.drop_zero, List.head!_cons, parentDigest, stateOf_bytesOf]
    · have hp : ¬ paired index.val idx.val[i+1]!.val := by simpa only [← pairing] using both
      rw [if_neg (show ¬ occupied idx n i index from fun h => both h.2)]
      simp only [levelHead, hp, decide_false, Bool.false_eq_true, ↓reduceIte, tailEq]
      all_goals cases AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;> rfl
  · rw [pendingLive_single idx cur n i index active]
    have tailEmpty : n-(i+1) = 0 := by omega
    have noNext : n-(i+2) = 0 := by omega
    rw [if_neg (show ¬ occupied idx n i index from fun h => more h.1)]
    simp only [bufferRange_zero, tailEmpty, noNext, levelHead, Bool.false_eq_true, ↓reduceIte]
    all_goals cases AspisR1.SemanticRecordCodec.decodeState (nodes.take 32) <;> rfl


#print axioms levelHead_pending
end AspisRefine.Merkle
end
