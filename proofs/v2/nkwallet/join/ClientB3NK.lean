import nkwallet.join.ClientBuildNK
import ClientB3

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std Sound Sound.IOP Sound.IOP.Payment Coupling.R3.Witness
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def madeNK (a : ArgsNK) (h : ValidInputNK a) : CTrace := (buildNK a h).choose
def publishedNK (a : ArgsNK) (h : ValidInputNK a) : CPublic := (buildNK a h).choose_spec.choose

theorem builtNK (a : ArgsNK) (h : ValidInputNK a) :
    callNK a = .ok (.Ok (madeNK a h, publishedNK a h)) ∧ Runtime.Columns (madeNK a h) ∧
    OriginNK a (madeNK a h) (publishedNK a h) ∧ OccupancyNK (madeNK a h) (witnessInputNK a) :=
  (buildNK a h).choose_spec.choose_spec

theorem bitsValidNK (a : ArgsNK) (h : ValidInputNK a) :
    let x := witnessInputNK a
    (x.pair_leaf.second_occupied = 0#u32 ∨ x.pair_leaf.second_occupied = 1#u32) ∧
    (x.selected_second → x.pair_leaf.second_occupied = 1#u32) := by
  cases a with
  | send p x r c s l n =>
    change SendNK p x r c s at h
    exact ⟨h.opening.bit, h.opening.occupied⟩
  | withdraw p x c s l n =>
    change WithdrawNK p x c s at h
    exact ⟨h.opening.bit, h.opening.occupied⟩

theorem occupancyValidNK (D : Geometry M F G) (a : ArgsNK) (h : ValidInputNK a) (i : Nat) :
    occupancyB3 (cell (matrix D (madeNK a h)) 1017) i = 0 := by
  have o := (builtNK a h).2.2.2
  have e := readCell D _ 0 1017 (by decide) (by decide) _ o.flag
  have f := readCell D _ 1 1017 (by decide) (by decide) _ o.selected
  obtain ⟨bit, full⟩ := bitsValidNK a h
  unfold occupancyB3
  rw [e, f]
  cases b : (witnessInputNK a).selected_second with
  | false => rcases bit with u | u <;> simp [u]
  | true => simp [full b]

#print axioms builtNK
#print axioms occupancyValidNK
end V2.ClientProof.Construction.NK
