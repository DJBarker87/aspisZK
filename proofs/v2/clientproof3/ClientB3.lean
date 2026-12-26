import ClientBuild
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def made (a : Args) (h : ValidInput a) : CTrace := (build a h).choose
def published (a : Args) (h : ValidInput a) : CPublic := (build a h).choose_spec.choose

theorem built (a : Args) (h : ValidInput a) :
    call a = .ok (.Ok (made a h,published a h)) ∧ Runtime.Columns (made a h) ∧
    Origin a (made a h) (published a h) ∧ Occupancy (made a h) (witnessInput a) :=
  (build a h).choose_spec.choose_spec

def matrix (D : Geometry M F G) (t : CTrace) :=
  Payment.ordered D (logical (actual t))

theorem readCell (D : Geometry M F G) (t : CTrace) (c r : Nat)
    (hc : c < 24) (hr : r < 1024) (x : U32) (e : read t.state c r = some x) :
    cell (matrix D t) r c = (x.val : F) := by
  have len : c < t.state.val.length := by rw [t.state.property]; exact hc
  simp only [read,List.getElem?_eq_getElem len,Option.bind_some] at e
  rw [matrix,orderedCell _ _ r c hr (by omega)]
  simp only [actual,words,clientColumn,dite_eq_left hc,List.getElem?_map,e,Option.map_some,
    Option.getD_some,map_natCast]

theorem bitsValid (a : Args) (h : ValidInput a) :
    let x := witnessInput a
    (x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32) ∧
    (x.selected_second → x.pair_leaf.second_occupied = 1#u32) := by
  cases a with
  | send p x r c s l n =>
    change Send p x r c s at h
    exact ⟨h.opening.bit,h.opening.occupied⟩
  | withdraw p x c s l n =>
    change Withdraw p x c s at h
    exact ⟨h.opening.bit,h.opening.occupied⟩

theorem occupancyValid (D : Geometry M F G) (a : Args) (h : ValidInput a) (i : Nat) :
    occupancyB3 (cell (matrix D (made a h)) 1017) i = 0 := by
  have o := (built a h).2.2.2
  have e := readCell D _ 0 1017 (by decide) (by decide) _ o.flag
  have f := readCell D _ 1 1017 (by decide) (by decide) _ o.selected
  obtain ⟨bit,full⟩ := bitsValid a h
  unfold occupancyB3
  rw [e,f]
  cases b : (witnessInput a).selected_second with
  | false => rcases bit with u|u <;> simp [u]
  | true => simp [full b]

#print axioms built
#print axioms occupancyValid
end V2.ClientProof.Construction
