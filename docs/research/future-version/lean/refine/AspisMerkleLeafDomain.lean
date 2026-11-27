import AspisMerkleLeafFirstShort

/-! Exhaustive opening-read domain split, preserving source evaluation order. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem first_unreadable (limit : Nat) (positions : List Nat)
    (notAll : ¬ ∀ pos ∈ positions, 10055 + pos*832 + 832 ≤ limit) :
    ∃ before bad tail, positions = before ++ bad :: tail ∧
      (∀ pos ∈ before, 10055 + pos*832 + 832 ≤ limit) ∧
      ¬ 10055 + bad*832 + 832 ≤ limit := by
  induction positions with
  | nil => simp at notAll
  | cons pos rest ih =>
    by_cases readable : 10055 + pos*832 + 832 ≤ limit
    · have notRest : ¬ ∀ x ∈ rest, 10055 + x*832 + 832 ≤ limit := by
        intro all
        exact notAll (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx
                         exact readable
                         exact all x hx)
      obtain ⟨before,bad,tail,equal,all,short⟩ := ih notRest
      refine ⟨pos :: before,bad,tail,?_,?_,short⟩
      · simp only [equal,List.cons_append]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact readable
        · exact all x hx
    · exact ⟨[],pos,rest,rfl,by simp,readable⟩

theorem leaf_loop_domain (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (positions : List Nat)
    (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues) (d : Usize)
    (keys : iter.slice.val.drop iter.i = positions.map (sourceLeafKey q tree.val))
    (legal : ∀ pos ∈ positions, pos < 22) (capacity : d.val + positions.length ≤ 22) :
    if ∀ pos ∈ positions, 10055 + pos*832 + 832 ≤ proof.val.length then
      match (eval H (hashLeavesForward p q tree.val positions (livePrefix idx vals d.val))).2 with
      | none => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
          (dig H) iter proof root tree () idx vals d =
            .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
      | some live => ∃ idx' vals' d', d'.val ≤ 22 ∧ livePrefix idx' vals' d'.val = live ∧
          aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
            (dig H) iter proof root tree () idx vals d = leafFinish H proof root tree idx' vals' d'
    else ∃ before bad tail, positions = before ++ bad :: tail ∧
      (∀ pos ∈ before, 10055 + pos*832 + 832 ≤ proof.val.length) ∧
      (¬ 10055 + bad*832 + 832 ≤ proof.val.length) ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
        (dig H) iter proof root tree () idx vals d =
        match (eval H (hashLeavesForward p q tree.val before (livePrefix idx vals d.val))).2 with
        | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        | some _ => .fail .panic := by
  by_cases readable : ∀ pos ∈ positions, 10055 + pos*832 + 832 ≤ proof.val.length
  · simp only [if_pos readable]
    exact leaf_loop_model H proof p q wire root tree positions iter idx vals d keys legal readable capacity
  · simp only [if_neg readable]
    obtain ⟨before,bad,tail,equal,all,short⟩ := first_unreadable proof.val.length positions readable
    refine ⟨before,bad,tail,equal,all,short,?_⟩
    subst positions
    exact leaf_loop_first_short H proof p q wire root tree before bad tail iter idx vals d
      keys legal all short capacity

#print axioms first_unreadable
#print axioms leaf_loop_domain
end AspisRefine.Merkle
end
