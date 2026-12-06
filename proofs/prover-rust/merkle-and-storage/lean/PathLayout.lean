import PathLevel
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def pathRow (l : Nat) : Nat := 16 * (l / 4) + 1 + 4 * (l % 4)
def pathBase (l : Nat) : Nat := pathRow l * 16

theorem wrap_mul_small (platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 65536) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  apply Nat.mod_eq_of_lt
  simp [Usize.size, Usize.numBits, platform, I1.PlatformWord64] at *
  omega

theorem path_base_layout (platform : I1.PlatformWord64) (level : Usize)
    (hl : level.val < 24) :
    ∃ row, path_base_local_row level = ok row ∧
      row.val = pathRow level.val ∧
      (Usize.wrapping_mul row 16#usize).val = pathBase level.val ∧
      (Usize.wrapping_mul row 16#usize).val ≤ 1500 := by
  obtain ⟨q, hq, vq, _⟩ := UScalar.div_bv_spec level (y := 4#usize) (by simp)
  have hex : ∃ r, level % 4#usize = ok r := by
    simp [HMod.hMod, UScalar.rem]
  obtain ⟨r, hr⟩ := hex
  have vs := UScalar.rem_spec level (y := 4#usize) (by simp)
  rw [hr] at vs
  have vr := (Aeneas.Std.WP.spec_ok _).mp vs
  change q.val = level.val / (4#usize).val at vq
  change r.val = level.val % (4#usize).val at vr
  change q.val = level.val / 4 at vq
  change r.val = level.val % 4 at vr
  have hq' : q.val ≤ 5 := by omega
  have hr' : r.val < 4 := by omega
  have m1 := wrap_mul_small platform 16#usize q (by simp; omega)
  have a1 := wrap_add_small platform (Usize.wrapping_mul 16#usize q) 1#usize (by rw [m1]; simp; omega)
  have m2 := wrap_mul_small platform 4#usize r (by simp; omega)
  have a2 := wrap_add_small platform (Usize.wrapping_add (Usize.wrapping_mul 16#usize q) 1#usize)
    (Usize.wrapping_mul 4#usize r) (by rw [a1, m1, m2]; simp; omega)
  refine ⟨Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul 16#usize q) 1#usize)
    (Usize.wrapping_mul 4#usize r), ?_, ?_, ?_, ?_⟩
  · unfold path_base_local_row
    rw [hq]
    simp only [bind_ok, lift]
    rw [hr]
    simp only [bind_ok]
  · simpa [a2, a1, m1, m2, vq, vr, pathRow]
  · rw [wrap_mul_small platform _ 16#usize (by rw [a2, a1, m1, m2]; simp; omega)]
    simp [a2, a1, m1, m2, vq, vr, pathBase, pathRow]
  · rw [wrap_mul_small platform _ 16#usize (by rw [a2, a1, m1, m2]; simp; omega)]
    rw [a2, a1, m1, m2]
    change (16 * q.val + 1 + 4 * r.val) * 16 ≤ 1500
    omega

theorem path_base_separated (i j : Nat) (h : i < j) :
    pathBase i + 32 ≤ pathBase j := by
  unfold pathBase pathRow
  omega

#print axioms path_base_layout
#print axioms path_base_separated
end I2
