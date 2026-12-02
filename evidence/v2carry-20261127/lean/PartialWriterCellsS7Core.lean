import PartialWriterFrameS7Core
import PathChildren

/-! Exact address arithmetic of the emitted partial writer. No loop unfolding.
The platform premise is the existing source word-width premise. -/
namespace I2.PartialWriterCellsS7Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open PartialWriterFrameS7Core
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem cell_shape (platform : I1.PlatformWord64) (bit row column : Usize)
    (hb : bit.val < 30)
    (h : fee_conservation.partial_bit_cell 1008#usize bit = ok (row,column)) :
    (row.val = 1014 ∧ 3 ≤ column.val ∧ column.val < 13) ∨
    (row.val = 1015 ∧ 2 ≤ column.val ∧ column.val < 16) ∨
    (row.val = 1018 ∧ 10 ≤ column.val ∧ column.val < 16) := by
  unfold fee_conservation.partial_bit_cell at h
  split at h
  · rename_i h10
    change bit.val < 10 at h10
    simp only [lift,bind_ok] at h
    have e := Result.ok_injective h
    have er := congrArg (fun p : Usize × Usize => p.1.val) e
    have ec := congrArg (fun p : Usize × Usize => p.2.val) e
    have vr := wrap_add_small platform 1008#usize 6#usize (by decide)
    have vc := wrap_add_small platform 3#usize bit (by change 3+bit.val<65536; omega)
    change (Usize.wrapping_add 1008#usize 6#usize).val = row.val at er
    change (Usize.wrapping_add 3#usize bit).val = column.val at ec
    rw [vr] at er
    rw [vc] at ec
    exact Or.inl ⟨by simpa using er.symm,by change 3+bit.val=column.val at ec; omega,
      by change 3+bit.val=column.val at ec; omega⟩
  · rename_i hn10
    change ¬bit.val < 10 at hn10
    split at h
    · rename_i h24
      change bit.val < 24 at h24
      simp only [lift,bind_ok] at h
      have e := Result.ok_injective h
      have er := congrArg (fun p : Usize × Usize => p.1.val) e
      have ec := congrArg (fun p : Usize × Usize => p.2.val) e
      have vr := wrap_add_small platform 1008#usize 7#usize (by decide)
      have vc := wrap_add_small platform 2#usize bit (by change 2+bit.val<65536; omega)
      have vs := wrap_sub_small platform (Usize.wrapping_add 2#usize bit) 10#usize
        (by rw [vc]; change 10≤2+bit.val; omega)
      change (Usize.wrapping_add 1008#usize 7#usize).val = row.val at er
      change (Usize.wrapping_sub (Usize.wrapping_add 2#usize bit) 10#usize).val = column.val at ec
      rw [vr] at er
      rw [vs,vc] at ec
      exact Or.inr (Or.inl ⟨by simpa using er.symm,by change 2+bit.val-10=column.val at ec; omega,
        by change 2+bit.val-10=column.val at ec; omega⟩)
    · rename_i h24
      change ¬bit.val < 24 at h24
      simp only [lift,bind_ok] at h
      have e := Result.ok_injective h
      have er := congrArg (fun p : Usize × Usize => p.1.val) e
      have ec := congrArg (fun p : Usize × Usize => p.2.val) e
      have vr := wrap_add_small platform 1008#usize 10#usize (by decide)
      have vc := wrap_add_small platform 10#usize bit (by change 10+bit.val<65536; omega)
      have vs := wrap_sub_small platform (Usize.wrapping_add 10#usize bit) 24#usize
        (by rw [vc]; change 24≤10+bit.val; omega)
      change (Usize.wrapping_add 1008#usize 10#usize).val = row.val at er
      change (Usize.wrapping_sub (Usize.wrapping_add 10#usize bit) 24#usize).val = column.val at ec
      rw [vr] at er
      rw [vs,vc] at ec
      exact Or.inr (Or.inr ⟨by simpa using er.symm,by change 10+bit.val-24=column.val at ec; omega,
        by change 10+bit.val-24=column.val at ec; omega⟩)

/-- Exactly the three address regions which may be written. -/
def Protected (column row : Nat) : Prop :=
  (row ≠ 1014 ∨ column < 3 ∨ 13 ≤ column) ∧
  (row ≠ 1015 ∨ column < 2 ∨ 16 ≤ column) ∧
  (row ≠ 1018 ∨ column < 10 ∨ 16 ≤ column)

theorem protected_not_touched (platform : I1.PlatformWord64) (column row : Nat)
    (hp : Protected column row) : ¬ Touched 1008#usize column row := by
  rintro ⟨bit,r,c,hb,hcell,hc,hr⟩
  have hs := cell_shape platform bit r c hb hcell
  rcases hp with ⟨hp1,hp2,hp3⟩
  rcases hs with hs | hs | hs <;> omega

theorem protected_read (platform : I1.PlatformWord64) (a b : Bank)
    (h : fee_conservation.write_partial_bits a 1008#usize = ok b)
    (column row : Nat) (hp : Protected column row) :
    (b[column]!).val[row]! = (a[column]!).val[row]! :=
  (write_partial_bits_frame a b 1008#usize h).2 column row
    (protected_not_touched platform column row hp)

theorem before_aux_protected (column row : Nat) (hr : row < 1008) : Protected column row := by
  unfold Protected
  omega

#print axioms cell_shape
#print axioms protected_not_touched
#print axioms protected_read
#print axioms before_aux_protected
end I2.PartialWriterCellsS7Core
