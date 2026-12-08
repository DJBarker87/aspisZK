import R2LAttemptGuardLoops

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The quotient chosen from the native library's total nonzero-divisor law. -/
def guardBlock (p : Usize) : Usize :=
  Classical.choose (UScalar.div_spec p (y := 112#usize) (by decide))

/-- Exact machine remainder, independent of the array being traversed. -/
def guardOffset (p : Usize) : Usize := ⟨p.bv.umod (112#usize).bv⟩

theorem guard_block_spec (p : Usize) :
    p / 112#usize = ok (guardBlock p) ∧ (guardBlock p).val = p.val / 112 := by
  exact Classical.choose_spec (UScalar.div_spec p (y := 112#usize) (by decide))

theorem guard_offset_eq (p : Usize) : p % 112#usize = ok (guardOffset p) := by
  simp only [HMod.hMod, UScalar.rem, show (112#usize).val = 112 from rfl,
    show ((112 : Nat) != 0) = true from rfl, ite_true, guardOffset]

theorem guard_offset_val (p : Usize) : (guardOffset p).val = p.val % 112 := by
  have h := UScalar.rem_spec p (y := 112#usize) (by decide)
  simpa only [guard_offset_eq, WP.spec_ok, show (112#usize).val = 112 from rfl] using h

theorem guard_offset_bound (p : Usize) : (guardOffset p).val < 112 := by
  rw [guard_offset_val]
  exact Nat.mod_lt _ (by decide)

/-- Flattening is an equation, including at starts beyond the stored blocks. -/
theorem guard_block_offset (p : Usize) :
    112 * (guardBlock p).val + (guardOffset p).val = p.val := by
  rw [(guard_block_spec p).2, guard_offset_val]
  exact Nat.div_add_mod _ _

#print axioms guard_block_spec
#print axioms guard_offset_eq
#print axioms guard_offset_val
#print axioms guard_offset_bound
#print axioms guard_block_offset
end PTOP.R2L
end
