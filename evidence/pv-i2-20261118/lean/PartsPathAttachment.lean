import PartsRead
import NodeInputs
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_r0_block_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Same Parts return supplies all path-array cells and symbolic digest/children calls. -/
theorem parts_path_read (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    pt.blocks.val.length = 57 ∧
    (∀ h : Usize, h.val < 57 → rust_writer_chain w p h = ok pt.blocks.val[h.val]!) ∧
    ∃ cur left right,
      (∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l) ∧
      (∀ l : Usize, l.val < 24 → tree_cur_r w p l = ok cur[l.val]!) ∧
      (∀ l : Usize, l.val < 24 → children w p (pathNode l) = ok (left[l.val]!,right[l.val]!)) := by
  obtain ⟨hlen,hblocks,cur,left,right,harr,hpath⟩ := parts_read platform w p pt h
  exact ⟨hlen,hblocks,cur,left,right,path_block_read platform _ _ _ _ _ hpath,
    path_arrays_current_read w p cur left right harr,
    fun l hl => path_children_read platform w p cur left right harr l hl⟩

/-- Conditional node branch attachment. The selector premise names this writer's
consumed call; it is not a theorem that the selector takes this branch. -/
theorem writer_node_read (platform : I1.PlatformWord64) w p h block left right
    (hkind : node_kind h = ok true)
    (hchildren : children w p h = ok (left,right))
    (hwrite : rust_writer_chain w p h = ok block) :
    (∀ k, k < 8 → block[192+k]! = left[k]!) ∧
    (∀ k, k < 7 → block[8+k]! = right[k]!) ∧
    (∃ t, m31_add right[7]! TWEAK = ok t ∧ block[15]! = t) ∧
    ∃ pre ab rounds,
      node_pre right = ok pre ∧ node_absorb left = ok ab ∧
      perm pre ab = ok rounds ∧ write_block pre ab rounds = ok block ∧
      (∀ k, k < 16 → block[176+k]! = (rounds[10]!)[k]!) := by
  unfold rust_writer_chain at hwrite
  simp only [hkind,bind_ok,↓reduceIte,hchildren] at hwrite
  obtain ⟨pre,hpre,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨ab,hab,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  obtain ⟨rounds,hrounds,hwrite⟩ := I1.bind_returns _ _ _ hwrite
  have ends := block_ends_read platform pre ab rounds block hwrite
  have prep := node_pre_read platform right pre hpre
  obtain ⟨t,ht,htread⟩ := prep.2
  refine ⟨?_,?_,⟨t,ht,(ends 15 (by decide)).1.trans htread⟩,
    pre,ab,rounds,hpre,hab,hrounds,hwrite,block_output_read platform pre ab rounds block hwrite⟩
  · intro k hk
    exact (ends k (by omega)).2.trans (node_absorb_read platform left ab hab k hk)
  · intro k hk
    exact (ends (8+k) (by omega)).1.trans (prep.1 k hk)

#print axioms parts_path_read
#print axioms writer_node_read
end I2
