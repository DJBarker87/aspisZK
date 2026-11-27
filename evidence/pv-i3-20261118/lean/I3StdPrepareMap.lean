import I3InternalMapCanonical
import I3PreparedQM
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

instance : Inhabited aspis_core.field.PreparedQm31Multiplier :=
  ⟨⟨Array.repeat 3#usize (Array.repeat 3#usize 0#u32)⟩⟩

abbrev ThreeQ := Array aspis_core.field.QM31 3#usize
abbrev ThreePrepared := Array aspis_core.field.PreparedQm31Multiplier 3#usize

def PrepareThreeMapRow (map : ThreeQ → Result ThreePrepared) : Prop :=
  ∀ input output, map input=ok output → ∀ i : Fin 3,
    aspis_core.field.PreparedQm31Multiplier.new input[i.val]! = ok output[i.val]!

def StdArrayMapPrepareThree19 : Prop := PrepareThreeMapRow (fun input => core.array.Array.map
  P.Insts.CoreOpsFunctionFnMutTupleQM31PreparedQm31Multiplier input aspis_core.field.PreparedQm31Multiplier.new)

def prepareThreeMapModel (input : ThreeQ) : Result ThreePrepared := do
  let a ← aspis_core.field.PreparedQm31Multiplier.new input[0]!
  let b ← aspis_core.field.PreparedQm31Multiplier.new input[1]!
  let c ← aspis_core.field.PreparedQm31Multiplier.new input[2]!
  ok (Array.make 3#usize [a,b,c])

theorem prepareThreeMapModel_satisfies : PrepareThreeMapRow prepareThreeMapModel := by
  intro input output success i
  unfold prepareThreeMapModel at success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c,hc,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  fin_cases i
  · simpa [Array.getElem!_Nat_eq] using ha
  · simpa [Array.getElem!_Nat_eq] using hb
  · simpa [Array.getElem!_Nat_eq] using hc

theorem prepareThreeMapModel_success (input : ThreeQ) (ci : ∀ q ∈ input.val, CanonQM31 q) :
    ∃ out, prepareThreeMapModel input=ok out := by
  have c0 : CanonQM31 input[0]! := by simpa only [Array.getElem!_Nat_eq] using list_get_preserves _ _ ci 0 (by simp [Array.property])
  have c1 : CanonQM31 input[1]! := by simpa only [Array.getElem!_Nat_eq] using list_get_preserves _ _ ci 1 (by simp [Array.property])
  have c2 : CanonQM31 input[2]! := by simpa only [Array.getElem!_Nat_eq] using list_get_preserves _ _ ci 2 (by simp [Array.property])
  obtain ⟨a,ha,_⟩ := prepare_qm31 input[0]! c0
  obtain ⟨b,hb,_⟩ := prepare_qm31 input[1]! c1
  obtain ⟨c,hc,_⟩ := prepare_qm31 input[2]! c2
  refine ⟨Array.make 3#usize [a,b,c],?_⟩
  simp only [prepareThreeMapModel,ha,hb,hc,bind_ok]

#print axioms prepareThreeMapModel_satisfies
#print axioms prepareThreeMapModel_success
end I3
