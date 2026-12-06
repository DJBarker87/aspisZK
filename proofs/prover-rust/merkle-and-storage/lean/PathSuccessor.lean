import DigestOutput
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- One symbolic recurrence step, attaching adjacent path levels without reducing
any digest or permutation. The initial input-leaf endpoint is a separate obligation. -/
theorem path_successor_digest (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) (l : Usize) (hl : l.val < 23) :
    node_digest_r left[l.val]! right[l.val]! = ok cur[(l.wrapping_add 1#usize).val]! := by
  have hn := wrap_add_small platform l 1#usize (by simp; omega)
  change (l.wrapping_add 1#usize).val = l.val+1 at hn
  have hc := path_arrays_current_read w p cur left right h l (by omega)
  have next := path_arrays_current_read w p cur left right h (l.wrapping_add 1#usize)
    (by rw [hn]; omega)
  have he : (l.wrapping_add 1#usize).wrapping_sub 1#usize = l := by
    apply UScalar.eq_of_val_eq
    rw [wrap_sub_small platform _ _ (by rw [hn]; change 1 ≤ l.val+1; omega),hn]
    change l.val+1-1 = l.val
    omega
  have nz : l.wrapping_add 1#usize ≠ 0#usize := by
    intro eq
    have ev := congrArg UScalar.val eq
    rw [hn] at ev
    change l.val+1 = 0 at ev
    omega
  unfold path_arrays at h
  obtain ⟨a,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨lr,hlr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨left',hle,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨right',hri,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨sib,bit,hs,hb,hord⟩ := path_pair_read cur w lr hlr l (by omega)
  have pair : lr[l.val]! = (left[l.val]!,right[l.val]!) := by
    rw [path_left_read lr left hle l.val (by omega),path_right_read lr right hri l.val (by omega)]
  rw [pair] at hord
  rw [tree_cur_r] at next
  simp only [nz,↓reduceIte,lift,bind_ok,he,hc,hs,hb,hord] at next
  exact next

/-- Except for the initial input leaf, each current digest attaches to the preceding
node writer once that same writer's node selection has been established. -/
theorem path_successor_writer (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) (l : Usize) (hl : l.val < 23) block
    (hk : node_kind (pathNode l) = ok true)
    (hw : rust_writer_chain w p (pathNode l) = ok block) :
    ∀ k, k < 8 → block[176+k]! = (cur[(l.wrapping_add 1#usize).val]!)[k]! :=
  writer_node_digest_read platform w p (pathNode l) block left[l.val]! right[l.val]!
    cur[(l.wrapping_add 1#usize).val]! hk
    (path_children_read platform w p cur left right h l (by omega)) hw
    (path_successor_digest platform w p cur left right h l hl)

#print axioms path_successor_digest
#print axioms path_successor_writer
end I2
