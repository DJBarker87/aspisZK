import I3PoseidonMatrixRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev FourQ := Array aspis_core.field.QM31 4#usize
abbrev FourLimbs := Array (Array U32 4#usize) 4#usize

/-- Draft argument-determined law, limited to the exact limb-extraction callback.
This is not I2's U32-to-M31 identity map instance, and is not an adopted fact. -/
def ExtensionLimbsMapRow (map : FourQ → Result FourLimbs) : Prop :=
  ∀ input output, map input=ok output → ∀ i l : Fin 4,
    (output[i.val]!)[l.val]! =limbWord input[i.val]! l.val

def StdArrayMapExtensionLimbs19 : Prop := ExtensionLimbsMapRow (fun input =>
  core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324 input
    aspis_statement.state_only_poseidon.extension_limbs)

def extensionLimbsModel (q : aspis_core.field.QM31) : Array U32 4#usize :=
  Array.make 4#usize [q.c0.a,q.c0.b,q.c1.a,q.c1.b]

def extensionMapModel (input : FourQ) : Result FourLimbs :=
  ok (Array.make 4#usize [extensionLimbsModel input[0]!,extensionLimbsModel input[1]!,
    extensionLimbsModel input[2]!,extensionLimbsModel input[3]!])

theorem extensionMapModel_satisfies : ExtensionLimbsMapRow extensionMapModel := by
  intro input output h i l
  unfold extensionMapModel at h
  cases Result.ok_injective h
  fin_cases i <;> fin_cases l <;> rfl

theorem extensionMapModel_success (input : FourQ) : ∃ output, extensionMapModel input=ok output :=
  ⟨_,rfl⟩

#print axioms extensionMapModel_satisfies
#print axioms extensionMapModel_success
end I3
