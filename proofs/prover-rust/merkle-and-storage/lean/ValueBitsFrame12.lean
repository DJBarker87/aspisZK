import AuxSource12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem value_bits_frame12 (platform : I1.PlatformWord64) block raw base bit out j
    (hb : base = 0#usize ∨ base = 2#usize ∨ base = 4#usize)
    (hj : 10 ≤ j % 16)
    (h : write_value_block_loop0_loop0 block raw base bit = ok out) : out[j]! = block[j]! := by
  apply I1.loop_return_invariant
    (fun s => write_value_block_loop0_loop0.body raw base s.1 s.2)
    (fun s => s.1[j]! = block[j]!) (fun b => b[j]! = block[j]!) ?_ (block,bit) rfl out h
  rintro ⟨b,i⟩ hi cf hh
  unfold write_value_block_loop0_loop0.body at hh
  split at hh
  · rename_i hit
    obtain ⟨row,hr,hh⟩ := I1.bind_returns _ _ _ hh
    have rb : row.val < 16 := by
      rcases hb with hb | hb | hb
      all_goals
        subst base
        split at hr
        · cases Result.ok_injective hr; decide
        · split at hr <;> cases Result.ok_injective hr
          all_goals first | decide | simp [Usize.wrapping_add_val_eq,UScalar.size_def,UScalarTy.Usize_numBits_eq,platform]
    try simp only [lift,bind_ok] at hh
    obtain ⟨col,hcol,hh⟩ := I1.bind_returns _ _ _ hh
    have rs := UScalar.rem_spec i (y := 10#u32) (by decide : (10#u32).val ≠ 0)
    rw [hcol] at rs
    have cv : col.val = i.val % 10 := (Aeneas.Std.WP.spec_ok col).mp rs
    have cast : (UScalar.cast .Usize col).val = col.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
    try simp only [lift,bind_ok] at hh
    obtain ⟨b',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have mul := wrap_mul_small platform row 16#usize (by simp; omega)
    have add := wrap_add_small platform (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col) (by rw [mul,cast]; change row.val*16+col.val < 65536; omega)
    have ne : (Usize.wrapping_add (Usize.wrapping_mul row 16#usize) (UScalar.cast .Usize col)).val ≠ j := by
      rw [add,mul,cast]
      change row.val*16+col.val ≠ j
      intro he
      have mod : (row.val*16+col.val)%16 = col.val := by omega
      rw [←he,mod] at hj
      omega
    exact (update_read_frame b b' _ _ j ne hu).trans hi
  · cases Result.ok_injective hh
    exact hi

#print axioms value_bits_frame12
end I2
