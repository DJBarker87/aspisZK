import ScheduleInventory9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem usize_div_four10 (x : Usize) (hx : x.val < 1024) :
    x / 4#usize = ok (usizen9 (x.val/4)) := by
  obtain ⟨q,hq,vq,_⟩ := UScalar.div_bv_spec x (y := 4#usize) (by simp)
  have eq : q = usizen9 (x.val/4) := by
    apply UScalar.eq_of_val_eq
    rw [usizen9_val _ (by omega)]
    exact vq
  simpa only [eq] using hq

theorem usize_rem_four10 (x : Usize) : x % 4#usize = ok (usizen9 (x.val%4)) := by
  obtain ⟨r,hr⟩ : ∃ r, x % 4#usize = ok r := by simp [HMod.hMod,UScalar.rem]
  have vr := rem_read x 4#usize r (by simp) hr
  have eq : r = usizen9 (x.val%4) := by
    apply UScalar.eq_of_val_eq
    rw [usizen9_val _ (by omega)]
    exact vr
  simpa only [eq] using hr

#print axioms usize_div_four10
#print axioms usize_rem_four10
end I2
