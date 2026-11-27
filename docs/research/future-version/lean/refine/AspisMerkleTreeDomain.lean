import AspisMerkleLeafDomain
import AspisMerkleLeafBoundary

/-! Initialized sorted-key scan on all proof lengths. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem merged_tree_first_short (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) (keys : Keys)
    (keylist : keys.val = (AspisOneTx.sortedAll q tree.val).map (sourceLeafKey q tree.val))
    (short : ¬ 28359 ≤ proof.val.length) :
    ∃ before bad tail, AspisOneTx.sortedAll q tree.val = before ++ bad :: tail ∧
      (∀ pos ∈ before, 10055 + pos*832 + 832 ≤ proof.val.length) ∧
      (¬ 10055 + bad*832 + 832 ≤ proof.val.length) ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree
        (dig H) proof keys root tree () =
        match (eval H (hashLeavesForward p q tree.val before [])).2 with
        | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        | some _ => .fail .panic := by
  have notAll : ¬ ∀ pos ∈ AspisOneTx.sortedAll q tree.val,
      10055 + pos*832 + 832 ≤ proof.val.length := by
    intro all
    have atLast := all 21 (AspisOneTx.sortedAll_mem q tree.val 21 (by omega))
    omega
  obtain ⟨before,bad,tail,equal,all,incomplete⟩ := first_unreadable proof.val.length
    (AspisOneTx.sortedAll q tree.val) notAll
  refine ⟨before,bad,tail,equal,all,incomplete,?_⟩
  let is : LeafIndices := Array.repeat 22#usize 0#u32
  let vs : LeafValues := Array.repeat 22#usize (Array.repeat 32#usize 0#u8)
  let it : LeafIter := ⟨Slice.from keys.val (by scalar_tac), 0⟩
  have h := leaf_loop_first_short H proof p q wire root tree before bad tail it is vs 0#usize
    (by simpa [it,← equal] using keylist)
    (by intro pos hp; rw [← equal] at hp; simpa [AspisOneTx.sortedAll] using hp)
    all incomplete
    (by simp only [← equal]; simp [AspisOneTx.sortedAll])
  have hpref : livePrefix is vs (0#usize).val = [] := rfl
  rw [hpref] at h
  cases he : (eval H (hashLeavesForward p q tree.val before [])).2 <;>
    simp only [he] at h ⊢ <;>
    simpa only [aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok,is,vs,it] using h

theorem keyTreeCall_domain (H : Oracle) (proof : Slice U8) (p : Parsed)
    (q : Fin 22 → Fin 262144) (wire : p.wire = proof.val.map byteOf)
    (root : DigestBytes) (tree : Usize) :
    if 28359 ≤ proof.val.length then
      match (eval H (hashLeaves p q tree.val (AspisOneTx.sortedAll q tree.val) [])).2 with
      | none => keyTreeCall H proof q root tree = .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
      | some live => ∃ idx vals d, d.val = live.length ∧ d.val ≤ 22 ∧ livePrefix idx vals d.val = live ∧
          keyTreeCall H proof q root tree = leafFinish H proof root tree idx vals d
    else ∃ before bad tail, AspisOneTx.sortedAll q tree.val = before ++ bad :: tail ∧
      (∀ pos ∈ before, 10055 + pos*832 + 832 ≤ proof.val.length) ∧
      (¬ 10055 + bad*832 + 832 ≤ proof.val.length) ∧
      keyTreeCall H proof q root tree =
        match (eval H (hashLeavesForward p q tree.val before [])).2 with
        | none => .ok (.Err aspis_r1_cost_probe.verifier.Error.Merkle)
        | some _ => .fail .panic := by
  by_cases readable : 28359 ≤ proof.val.length
  · simp only [if_pos readable]
    exact keyTreeCall_hashLeaves H proof p q wire root tree readable
  · simp only [if_neg readable]
    obtain ⟨keys,source,keylist⟩ := result_of_total _ _ (merged_keys_leafKeys q tree.val)
    obtain ⟨before,bad,tail,equal,all,incomplete,result⟩ :=
      merged_tree_first_short H proof p q wire root tree keys keylist readable
    refine ⟨before,bad,tail,equal,all,incomplete,?_⟩
    simpa only [keyTreeCall,source,bind_ok] using result

#print axioms merged_tree_first_short
#print axioms keyTreeCall_domain
end AspisRefine.Merkle
end
