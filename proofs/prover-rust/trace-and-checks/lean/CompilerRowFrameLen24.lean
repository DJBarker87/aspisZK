import CompilerRowFrameBalance24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem slice_index_read24 {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (x : α)
    (h : Slice.index_usize s i = ok x) : i.val < s.val.length ∧ x = s.val[i.val]! := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    have hy' : s.val[i.val]? = some y := by simpa only [Slice.getElem?_Usize_eq] using hy
    cases Result.ok_injective h
    exact ⟨(List.getElem?_eq_some_iff.mp hy').1, (List.getElem!_of_getElem? hy').symm⟩

theorem succ_no_wrap24 (platform : I1.PlatformWord64) (i : Usize) (n : Nat) (hn : n ≤ Usize.max)
    (hi : i.val < n) : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have h1 : (1#usize).val = 1 := by simp
  have hmx : Usize.max + 1 = UScalar.size .Usize := by
    rcases platform with hbits | hbits <;>
      simp [Usize.max, UScalar.size, Usize.size, Usize.numBits, hbits]
  rw [h1]
  apply Nat.mod_eq_of_lt
  omega

theorem any_or_step24 (any hit r : Bool)
    (h : aspis_prover.state_only_hiding.any_or_step any hit = ok r) : r = false → any = false ∧ hit = false := by
  unfold aspis_prover.state_only_hiding.any_or_step at h
  cases hit <;> simp at h <;> subst h <;> simp

open aspis_prover.state_only_hiding in
theorem len_body24 (platform : I1.PlatformWord64) (columns : Slice (alloc.vec.Vec aspis_core.field.M31)) (len : Usize)
    (any : Bool) (index : Usize)
    (hinv : any = false → ∀ j, j < index.val → j < columns.val.length → (columns.val[j]!).val.length = len.val) :
    I1.Returns (fun r => match r with
      | .cont p => p.1 = false → ∀ j, j < p.2.val → j < columns.val.length → (columns.val[j]!).val.length = len.val
      | .done b => b = false → ∀ j, j < columns.val.length → (columns.val[j]!).val.length = len.val)
      (any_m31_column_len_differs_loop.body columns len any index) := by
  intro r hr
  unfold any_m31_column_len_differs_loop.body at hr
  by_cases hlt : index < Slice.len columns
  · simp only [hlt, ↓reduceIte] at hr
    obtain ⟨v, hv, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨any1, hany, hr⟩ := I1.bind_returns _ _ _ hr
    have hlt' : index.val < columns.val.length := by
      have := (UScalar.lt_equiv index (Slice.len columns)).mp hlt
      simpa using this
    obtain ⟨hb, hvv⟩ := slice_index_read24 _ _ _ hv
    have hstep := any_or_step24 _ _ _ hany
    simp only [lift, bind_ok] at hr
    cases Result.ok_injective hr
    have hs := succ_no_wrap24 platform index columns.val.length (by have := columns.length_ineq; omega) hlt'
    intro hf j hj hjl
    obtain ⟨ha, hh⟩ := hstep hf
    rw [hs] at hj
    by_cases hjj : j = index.val
    · subst hjj
      rw [← hvv]
      have hne : alloc.vec.Vec.len v = len := bne_eq_false_iff_eq.mp hh
      have := congrArg UScalar.val hne
      rwa [alloc.vec.Vec.len_val] at this
    · exact hinv ha j (by omega) hjl
  · simp only [hlt, ↓reduceIte] at hr
    cases Result.ok_injective hr
    intro hf j hj
    apply hinv hf j _ hj
    have : ¬ index.val < columns.val.length := by
      intro hh
      apply hlt
      rw [UScalar.lt_equiv]
      simpa using hh
    omega

open aspis_prover.state_only_hiding in
theorem len_check24 (platform : I1.PlatformWord64) (columns : Slice (alloc.vec.Vec aspis_core.field.M31)) (len : Usize)
    (h : any_m31_column_len_differs columns len = ok false) :
    ∀ j, j < columns.val.length → (columns.val[j]!).val.length = len.val := by
  unfold any_m31_column_len_differs any_m31_column_len_differs_loop at h
  have := I1.loop_return_invariant (fun s => any_m31_column_len_differs_loop.body columns len s.1 s.2)
    (fun s => s.1 = false → ∀ j, j < s.2.val → j < columns.val.length → (columns.val[j]!).val.length = len.val)
    (fun b => b = false → ∀ j, j < columns.val.length → (columns.val[j]!).val.length = len.val)
    (by
      rintro ⟨a, i⟩ hs r hr
      have key := len_body24 platform columns len a i hs r hr
      cases r <;> exact key)
    (false, 0#usize) (by intro _ j hj; simp at hj) false h
  exact this rfl

theorem state_rows24 (platform : I1.PlatformWord64) :
    ∃ z, aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok z ∧ z.val = 1024 := by
  unfold aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  have hs : (1#usize <<< 10#i32 : Result Usize) = UScalar.shiftLeft_IScalar (1#usize) (10#i32) := rfl
  refine ⟨usizen9 1024, ?_, usizen9_val 1024 (by omega)⟩
  rw [hs]
  rcases platform with hbits | hbits <;> (
    simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalarTy.Usize_numBits_eq, hbits]
    apply UScalar.eq_of_val_eq
    rw [usizen9_val 1024 (by omega)]
    simp [UScalar.val, BitVec.toNat_shiftLeft, hbits])

#print axioms len_check24
#print axioms state_rows24
end I2
