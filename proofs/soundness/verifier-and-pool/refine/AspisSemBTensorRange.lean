import AspisSemBTensorArrays
import AspisSemBSumProducts
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

def semBRange (f : Nat → QM31Exact) (start stop : Nat) : QM31Exact :=
  ((List.range' start (stop-start)).map f).sum

theorem semB_range_split (f : Nat → QM31Exact) (start count stop : Nat)
    (h : start+count≤stop) :
    semBRange f start stop=semBRange f start (start+count)+semBRange f (start+count) stop := by
  unfold semBRange
  rw [show stop-start=count+(stop-(start+count)) from by omega,← List.range'_append]
  simp only [List.map_append,List.sum_append,Nat.add_sub_cancel_left,one_mul]

theorem semB_dot_window (a b : Array aspis_core.field.QM31 4#usize)
    (f g : Nat → QM31Exact) (start count : Nat) (hc : 1≤count ∧ count≤4)
    (ea : ∀ j, absQM31 (arrayAt a j)=if j.val<count then f (start+j.val) else 0)
    (eb : ∀ j, absQM31 (arrayAt b j)=if j.val<count then g (start+j.val) else 0) :
    ((List.ofFn (fun j : Fin 4 => absQM31 (arrayAt a j)*absQM31 (arrayAt b j))).take count).sum=
      semBRange (fun k => f k*g k) start (start+count) := by
  have bound := hc.2
  interval_cases count <;> simp [semBRange,List.ofFn_succ,ea,eb,List.range'_succ,add_assoc]

#check semB_range_split
#print axioms semB_range_split
#check semB_dot_window
#print axioms semB_dot_window
end AspisRefine.Semantic
