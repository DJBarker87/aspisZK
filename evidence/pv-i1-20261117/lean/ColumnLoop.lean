import ColumnFromFn
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem vec_push_length {α : Type} (v out : alloc.vec.Vec α) x
    (h : alloc.vec.Vec.push v x = ok out) : out.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [alloc.vec.Vec.from_val, List.length_concat]
  · simp at h

theorem usize_small_succ (r : Usize) (hr : r.val < 65536) :
    (Usize.wrapping_add r 1#usize).val = r.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hsize : 65537 < UScalar.size .Usize := by
    simp only [UScalar.size, UScalarTy.Usize_numBits_eq]
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) System.Platform.le_numBits
    omega
  have hone : (1#usize).val = 1 := by simp
  rw [hone]
  exact Nat.mod_eq_of_lt (by omega)

theorem slice_index_preserves {α : Type} (P : α → Prop) (s : Slice α) i out
    (hs : ∀ x ∈ s.val, P x) (h : Slice.index_usize s i = ok out) : P out := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i x hx
    cases Result.ok_injective h
    exact hs _ (List.mem_of_getElem? hx)

theorem column_loop_return (s : Slice U32) (v out : alloc.vec.Vec U32) (r : Usize)
    (hs : ∀ x ∈ s.val, CanonM x) (hlen : s.val.length ≤ 1024)
    (hv : ∀ x ∈ v.val, CanonM x) (hr : v.val.length = r.val) (hle : r.val ≤ s.val.length)
    (h : columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop s v r = ok out) :
    out.val.length = s.val.length ∧ ∀ x ∈ out.val, CanonM x := by
  apply loop_return_invariant
    (fun p => columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body s p.1 p.2)
    (fun p => (∀ x ∈ p.1.val, CanonM x) ∧ p.1.val.length = p.2.val ∧ p.2.val ≤ s.val.length)
    (fun out => out.val.length = s.val.length ∧ ∀ x ∈ out.val, CanonM x)
    ?_ (v, r) ⟨hv, hr, hle⟩ out h
  rintro ⟨v, r⟩ ⟨hv, hr, hle⟩ res hh
  dsimp only at hv hr hle
  unfold columns.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut_loop.body at hh
  dsimp only at hh
  split at hh
  · rename_i hlt
    have hlt' : r.val < s.val.length := by simpa [UScalar.lt_equiv] using hlt
    obtain ⟨x, hx, hh⟩ := bind_returns _ _ _ hh
    have cx := slice_index_preserves CanonM _ _ _ hs hx
    obtain ⟨v', hp, hh⟩ := bind_returns _ _ _ hh
    have cv := vec_push_preserves CanonM _ _ _ hv cx hp
    have lv := vec_push_length _ _ _ hp
    simp only [lift, bind_ok] at hh
    have he := Result.ok_injective hh
    subst res
    have sr := usize_small_succ r (by omega)
    exact ⟨cv, by simpa [sr, hr] using lv, by rw [sr]; omega⟩
  · rename_i hlt
    have hlt' : ¬ r.val < s.val.length := by simpa [UScalar.lt_equiv] using hlt
    have he := Result.ok_injective hh
    subst res
    exact ⟨by omega, hv⟩

#print axioms column_loop_return
#print axioms usize_small_succ
end I1
