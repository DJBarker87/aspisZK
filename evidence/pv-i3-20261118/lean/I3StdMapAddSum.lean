import I3PackedLocalReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def AddSumMapRow (map : FourQ → aspis_core.field.QM31 → Result FourQ) : Prop :=
  ∀ input sum output, map input sum=ok output → ∀ i : Fin 4,
    aspis_core.field.QM31.add input[i.val]! sum=ok output[i.val]!

def StdArrayMapAddSum19 : Prop := AddSumMapRow (fun input sum => core.array.Array.map
  aspis_statement.state_only_poseidon.external_linear_packed.closure.Insts.CoreOpsFunctionFnMutTupleQM31QM31 input sum)

def additionMapModel (input : FourQ) (sum : aspis_core.field.QM31) : Result FourQ := do
  let a ← aspis_core.field.QM31.add input[0]! sum
  let b ← aspis_core.field.QM31.add input[1]! sum
  let c ← aspis_core.field.QM31.add input[2]! sum
  let d ← aspis_core.field.QM31.add input[3]! sum
  ok (Array.make 4#usize [a,b,c,d])

theorem additionMapModel_satisfies : AddSumMapRow additionMapModel := by
  intro input sum output success
  unfold additionMapModel at success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c,hc,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d,hd,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  intro i
  fin_cases i
  · simpa [Array.getElem!_Nat_eq] using ha
  · simpa [Array.getElem!_Nat_eq] using hb
  · simpa [Array.getElem!_Nat_eq] using hc
  · simpa [Array.getElem!_Nat_eq] using hd

theorem additionMapModel_success (input : FourQ) (sum : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cs : CanonQM31 sum) : ∃ out, additionMapModel input sum=ok out := by
  have c0 := I1.array_index_preserves CanonQM31 input ci 0#usize _ (array4_index_i3 input 0#usize (by decide))
  have c1 := I1.array_index_preserves CanonQM31 input ci 1#usize _ (array4_index_i3 input 1#usize (by decide))
  have c2 := I1.array_index_preserves CanonQM31 input ci 2#usize _ (array4_index_i3 input 2#usize (by decide))
  have c3 := I1.array_index_preserves CanonQM31 input ci 3#usize _ (array4_index_i3 input 3#usize (by decide))
  obtain ⟨a,ha,_,_⟩ := qm31_add_refines input[0]! sum c0 cs
  obtain ⟨b,hb,_,_⟩ := qm31_add_refines input[1]! sum c1 cs
  obtain ⟨c,hc,_,_⟩ := qm31_add_refines input[2]! sum c2 cs
  obtain ⟨d,hd,_,_⟩ := qm31_add_refines input[3]! sum c3 cs
  refine ⟨Array.make 4#usize [a,b,c,d],?_⟩
  simp only [additionMapModel,ha,hb,hc,hd,bind_ok]

#print axioms additionMapModel_satisfies
#print axioms additionMapModel_success
end I3
