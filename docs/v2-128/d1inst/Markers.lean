import d1sound.Adaptive

noncomputable section
namespace V2Model.D1Inst
open Redirect3 Redirect3.Pin FG V2.Redirect2 V2.Campaign
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {I V : Type} {n r k : ℕ} {g : Game d1 I V 1 n r k}

/-- Every two settled offers with the same serial occupy the same slot.
Prior spends may occur anywhere in the list. -/
theorem sameSlot (p : Pool g) (x : Keys 1) (v : View I) {i j : Fin k}
    (hi : .inr i ∈ p.slots x v) (hj : .inr j ∈ p.slots x v)
    (eq : ((plan g x).submit v i).pay.nullifier = ((plan g x).submit v j).pay.nullifier) :
    i = j := by
  have inj := List.inj_on_of_nodup_map (p.markers x v)
  exact Sum.inr.inj (inj hi hj eq)

/-- The marker rule applies before any assumption on extraction or simulation. -/
theorem incompatible (p : Pool g) (x : Keys 1) (v : View I) {i j : Fin k}
    (hi : .inr i ∈ p.slots x v) (hj : .inr j ∈ p.slots x v)
    (tr : ((plan g x).submit v i).pay.transfer = true)
    (wd : ((plan g x).submit v j).pay.transfer = false)
    (eq : ((plan g x).submit v i).pay.nullifier = ((plan g x).submit v j).pay.nullifier) :
    False := by
  rw [sameSlot p x v hi hj eq, wd] at tr
  contradiction

/-- The same obstruction applies when the transfer precedes the campaign. -/
theorem priorConflict (p : Pool g) (x : Keys 1) (v : View I) {i : Fin k} {e : SpendEntry}
    (he : .inl e ∈ p.slots x v) (hi : .inr i ∈ p.slots x v) :
    e.pub.nullifier ≠ ((plan g x).submit v i).pay.nullifier := by
  intro eq
  have inj := List.inj_on_of_nodup_map (p.markers x v)
  have h := inj he hi eq
  contradiction

#print axioms sameSlot
#print axioms incompatible
#print axioms priorConflict
end V2Model.D1Inst
