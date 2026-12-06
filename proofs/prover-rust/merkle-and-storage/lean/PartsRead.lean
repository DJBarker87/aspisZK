import PathChildren
import BlockEnds
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- One Parts loop, preserving the exact writer return for every stored block. -/
theorem parts_loop_read (platform : I1.PlatformWord64) w p blocks i out
    (hlen : blocks.val.length = i.val) (hi : i.val ≤ 57)
    (hold : ∀ h : Usize, h.val < i.val →
      rust_writer_chain w p h = ok blocks.val[h.val]!)
    (h : parts_loop w p blocks i = ok out) :
    out.val.length = 57 ∧ ∀ h : Usize, h.val < 57 →
      rust_writer_chain w p h = ok out.val[h.val]! := by
  apply I1.loop_return_invariant
    (fun s => parts_loop.body w p s.1 s.2)
    (fun s => s.1.val.length = s.2.val ∧ s.2.val ≤ 57 ∧
      ∀ h : Usize, h.val < s.2.val → rust_writer_chain w p h = ok s.1.val[h.val]!)
    (fun b => b.val.length = 57 ∧ ∀ h : Usize, h.val < 57 →
      rust_writer_chain w p h = ok b.val[h.val]!) ?_ (blocks,i) ⟨hlen,hi,hold⟩ out h
  rintro ⟨b,i⟩ ⟨hlen,hi,hold⟩ res hh
  dsimp only at hlen hi hold
  unfold parts_loop.body at hh
  split at hh
  · rename_i hl
    change i.val < 57 at hl
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨b',hp,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    have hn := wrap_add_small platform i 1#usize (by simp; omega)
    change (Usize.wrapping_add i 1#usize).val = i.val+1 at hn
    have hv := vec_push_eq b b' a hp
    dsimp only
    refine ⟨by rw [hv,List.length_append,hn]; simp only [List.length_singleton]; omega, by rw [hn]; omega, ?_⟩
    intro j hj
    rw [hn] at hj
    by_cases he : j.val < i.val
    · rw [hv, List.getElem!_append_left b.val [a] j.val (by omega)]
      exact hold j he
    · have ej : j = i := UScalar.eq_of_val_eq (by omega)
      subst j
      rw [hv, List.getElem!_append_right b.val [a] i.val (by omega)]
      simp only [hlen,Nat.sub_self,List.getElem!_cons_zero]
      exact ha
  · rename_i hl
    change ¬ i.val < 57 at hl
    cases Result.ok_injective hh
    have he : i.val = 57 := by omega
    exact ⟨hlen.trans he, by simpa only [he] using hold⟩

/-- Unpack returns from this execution only; the auxiliary writer is left opaque. -/
theorem parts_read (platform : I1.PlatformWord64) w p pt
    (h : parts w p = ok pt) :
    pt.blocks.val.length = 57 ∧
    (∀ h : Usize, h.val < 57 → rust_writer_chain w p h = ok pt.blocks.val[h.val]!) ∧
    ∃ cur left right,
      path_arrays w p = ok (cur,left,right) ∧
      aspis_r0_writer_copies.write_path_block w.bits cur left right = ok pt.path := by
  unfold parts at h
  obtain ⟨blocks,hb,h⟩ := I1.bind_returns _ _ _ h
  have br := parts_loop_read platform w p _ 0#usize blocks
    (by simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]) (by decide)
    (by intro j hj; change j.val < 0 at hj; omega) hb
  obtain ⟨⟨cur,left,right⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨path,hw,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨input,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨output,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨aux,_,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact ⟨br.1,br.2,cur,left,right,hp,hw⟩

#print axioms parts_read
end I2
