import RegistryArithmetic10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem usize_add_small10 (x y : Usize) (h : x.val+y.val < 65536) :
    x + y = ok (usizen9 (x.val+y.val)) := by
  obtain ⟨v,hv,vv⟩ := spec_return7 _ _ (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  have eq : v = usizen9 (x.val+y.val) := by
    apply UScalar.eq_of_val_eq
    rw [usizen9_val _ h]
    exact vv
  simpa only [eq] using hv

theorem usize_mul_small10 (x y : Usize) (h : x.val*y.val < 65536) :
    x * y = ok (usizen9 (x.val*y.val)) := by
  obtain ⟨v,hv,vv⟩ := spec_return7 _ _ (UScalar.mul_spec (x := x) (y := y) (by scalar_tac))
  have eq : v = usizen9 (x.val*y.val) := by
    apply UScalar.eq_of_val_eq
    rw [usizen9_val _ h]
    exact vv
  simpa only [eq] using hv

#print axioms usize_add_small10
#print axioms usize_mul_small10
end I2
