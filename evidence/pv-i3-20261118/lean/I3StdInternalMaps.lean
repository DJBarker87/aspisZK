import I3InternalConstantsModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

abbrev SevenQ := Array aspis_core.field.QM31 7#usize
abbrev SevenM := Array U32 7#usize
abbrev SixteenQ := Array aspis_core.field.QM31 16#usize

def InternalMapsRow (weightMap : SixteenQ → Result SevenQ) (evenMap oddMap : Result SevenM) : Prop :=
  (∀ input out, weightMap input=ok out → ∀ k : Fin 7, out[k.val]! = input[k.val+2]!) ∧
  (∀ out, evenMap=ok out → ∀ k : Fin 7, out[k.val]! = aspis_statement.poseidon2.INTERNAL[2*k.val]!) ∧
  (∀ out, oddMap=ok out → ∀ k : Fin 7, out[k.val]! = aspis_statement.poseidon2.INTERNAL[2*k.val+1]!)

/-- Argument-determined contract for the three exact internal-column map instances. -/
def StdArrayMapInternal19 : Prop := InternalMapsRow
  (fun input => core.array.Array.map
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS input)
  (core.array.Array.map
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
    aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS ())
  (core.array.Array.map
    aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
    aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS ())

def internalWeightMapModel (input : SixteenQ) : Result SevenQ :=
  ok (Array.make 7#usize [input[2]!,input[3]!,input[4]!,input[5]!,input[6]!,input[7]!,input[8]!])

def internalConstantMapModel (parity : Nat) : Result SevenM :=
  ok (Array.make 7#usize [aspis_statement.poseidon2.INTERNAL[parity]!,
    aspis_statement.poseidon2.INTERNAL[2+parity]!,aspis_statement.poseidon2.INTERNAL[4+parity]!,
    aspis_statement.poseidon2.INTERNAL[6+parity]!,aspis_statement.poseidon2.INTERNAL[8+parity]!,
    aspis_statement.poseidon2.INTERNAL[10+parity]!,aspis_statement.poseidon2.INTERNAL[12+parity]!])

theorem internalMapsModel_satisfies : InternalMapsRow internalWeightMapModel
    (internalConstantMapModel 0) (internalConstantMapModel 1) := by
  refine ⟨?_,?_,?_⟩
  · intro input out h k
    cases Result.ok_injective h
    fin_cases k <;> rfl
  · intro out h k
    cases Result.ok_injective h
    fin_cases k <;> rfl
  · intro out h k
    cases Result.ok_injective h
    fin_cases k <;> rfl

theorem internalMapsModel_success (input : SixteenQ) :
    (∃ out, internalWeightMapModel input=ok out) ∧
    (∃ out, internalConstantMapModel 0=ok out) ∧ (∃ out, internalConstantMapModel 1=ok out) :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

#print axioms internalMapsModel_satisfies
#print axioms internalMapsModel_success
end I3
