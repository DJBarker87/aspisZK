import RegistryChecked10
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

theorem usize_add_literal (x y z : Usize) (sum : x.val+y.val=z.val) (bound : z.val < 65536) :
    x+y=ok z := by
  have h := I2.usize_add_small10 x y (by omega)
  have e : I2.usizen9 (x.val+y.val)=z := by
    apply UScalar.eq_of_val_eq
    rw [I2.usizen9_val _ (by omega)]
    exact sum
  exact h.trans (congrArg Result.ok e)

#print axioms usize_add_literal
end I3
