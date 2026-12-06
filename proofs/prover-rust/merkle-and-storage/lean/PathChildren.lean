import PathCurrentRead
import PathBlock
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Read the ordered pair callback at the index actually visited by from_fn. -/
theorem path_pair_read cur w lr
    (h : core.array.from_fn 24#usize
      path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328
      (cur,w) = ok lr) :
    ∀ l : Usize, l.val < 24 → ∃ sib bit,
      Array.index_usize w.sibs l = ok sib ∧ bit_b w l = ok bit ∧
      ordered_r cur[l.val]! sib bit = ok lr[l.val]! := by
  have reads : ∀ j, j < (24#usize).val → ∀ l : Usize, l.val = j → ∃ sib bit,
      Array.index_usize w.sibs l = ok sib ∧ bit_b w l = ok bit ∧
      ordered_r cur[j]! sib bit = ok lr[j]! := by
    apply from_fn_indexed 24#usize
      path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328
      (fun j d => ∀ l : Usize, l.val = j → ∃ sib bit,
        Array.index_usize w.sibs l = ok sib ∧ bit_b w l = ok bit ∧
        ordered_r cur[j]! sib bit = ok d)
      (fun c => c = (cur,w)) (cur,w) lr rfl ?_ h
    intro c i x c' hc hi hh
    subst c
    simp only [path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328,
      path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328.call_mut] at hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨sib,hs,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨bit,hb,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨pair,hp,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    refine ⟨?_, rfl⟩
    intro l he
    have ei : l = i := UScalar.eq_of_val_eq he
    subst l
    exact ⟨sib,bit,hs,hb,by simpa only [index_read _ _ _ ha] using hp⟩
  intro l hl
  exact reads l.val hl l rfl

theorem path_left_read lr left
    (h : core.array.from_fn 24#usize
      path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 lr = ok left) :
    ∀ j, j < 24 → left[j]! = (lr[j]!).1 := by
  apply from_fn_indexed 24#usize
    path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (fun j d => d = (lr[j]!).1) (fun c => c = lr) lr left rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
    path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
  obtain ⟨pair,hp,hh⟩ := I1.bind_returns _ _ _ hh
  cases Result.ok_injective hh
  exact ⟨by rw [index_read _ _ _ hp],rfl⟩

theorem path_right_read lr right
    (h : core.array.from_fn 24#usize
      path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 lr = ok right) :
    ∀ j, j < 24 → right[j]! = (lr[j]!).2 := by
  apply from_fn_indexed 24#usize
    path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
    (fun j d => d = (lr[j]!).2) (fun c => c = lr) lr right rfl ?_ h
  intro c i x c' hc hi hh
  subst c
  simp only [path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
    path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
  obtain ⟨pair,hp,hh⟩ := I1.bind_returns _ _ _ hh
  cases Result.ok_injective hh
  exact ⟨by rw [index_read _ _ _ hp],rfl⟩

theorem wrap_sub_small (platform : I1.PlatformWord64) (a b : Usize)
    (h : b.val ≤ a.val) : (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hs : UScalar.size .Usize = 18446744073709551616 := by
    simp [UScalar.size, Usize.size, Usize.numBits, platform, I1.PlatformWord64]
  rw [hs]
  have ha : a.val < 18446744073709551616 := by
    have hh := a.hmax
    simpa [UScalar.size, Usize.size, Usize.numBits, platform, I1.PlatformWord64] using hh
  have hb : b.val < 18446744073709551616 := by omega
  have he : a.val + (18446744073709551616 - b.val) =
      (a.val-b.val)+18446744073709551616 := by omega
  rw [he, Nat.add_mod]
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (show a.val-b.val < 18446744073709551616 by omega)]

/-- Native node index used by both path endpoints, for all 24 levels. -/
def pathNode (l : Usize) : Usize :=
  if l.val ≤ 20 then Usize.wrapping_add l 4#usize else Usize.wrapping_add l 33#usize

theorem path_children_read (platform : I1.PlatformWord64) w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) (l : Usize) (hl : l.val < 24) :
    children w p (pathNode l) = ok (left[l.val]!,right[l.val]!) := by
  have current := path_arrays_current_read w p cur left right h l hl
  unfold path_arrays at h
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨lr,hlr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨left',hle,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨right',hri,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨sib,bit,hs,hb,hord⟩ := path_pair_read cur w lr hlr l hl
  have pair : lr[l.val]! = (left[l.val]!,right[l.val]!) := by
    rw [path_left_read lr left hle l.val hl, path_right_read lr right hri l.val hl]
  rw [pair] at hord
  unfold pathNode
  split
  · rename_i h20
    have hn := wrap_add_small platform l 4#usize (by simp; omega)
    change (Usize.wrapping_add l 4#usize).val = l.val+4 at hn
    have he : Usize.wrapping_sub (Usize.wrapping_add l 4#usize) 4#usize = l := by
      apply UScalar.eq_of_val_eq
      rw [wrap_sub_small platform _ _ (by rw [hn]; change 4 ≤ l.val+4; omega),hn]
      change l.val + 4 - 4 = l.val
      omega
    unfold children
    simp only [show 4#usize ≤ Usize.wrapping_add l 4#usize from (by change 4 ≤ _; rw [hn]; omega),
      show Usize.wrapping_add l 4#usize ≤ 24#usize from (by change _ ≤ 24; rw [hn]; omega),
      ↓reduceIte, lift, bind_ok,he,current,hs,hb,hord]
  · rename_i h20
    have hn := wrap_add_small platform l 33#usize (by simp; omega)
    change (Usize.wrapping_add l 33#usize).val = l.val+33 at hn
    have he : Usize.wrapping_sub (Usize.wrapping_add l 33#usize) 33#usize = l := by
      apply UScalar.eq_of_val_eq
      rw [wrap_sub_small platform _ _ (by rw [hn]; change 33 ≤ l.val+33; omega),hn]
      change l.val + 33 - 33 = l.val
      omega
    unfold children
    simp only [show 4#usize ≤ Usize.wrapping_add l 33#usize from (by change 4 ≤ _; rw [hn]; omega),
      show ¬ Usize.wrapping_add l 33#usize ≤ 24#usize from (by change ¬ _ ≤ 24; rw [hn]; omega),
      show 54#usize ≤ Usize.wrapping_add l 33#usize from (by change 54 ≤ _; rw [hn]; omega),
      ↓reduceIte,lift,bind_ok,he,current,hs,hb,hord]

#print axioms path_children_read
end I2
