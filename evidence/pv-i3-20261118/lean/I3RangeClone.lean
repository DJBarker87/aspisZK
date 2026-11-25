import I3BoundedRange
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

def RangeCloneRow (clone : core.ops.range.Range Usize → Result (core.ops.range.Range Usize)) : Prop :=
  ∀ input out, clone input=ok out → out=input

def StdRangeCloneUsize19 : Prop := RangeCloneRow
  (core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize)

def rangeCloneModel (input : core.ops.range.Range Usize) : Result (core.ops.range.Range Usize) := ok input

theorem rangeCloneModel_satisfies : RangeCloneRow rangeCloneModel := by
  intro input out success
  exact (Result.ok_injective success).symm

theorem rangeCloneModel_success (input : core.ops.range.Range Usize) : ∃ out, rangeCloneModel input=ok out := ⟨_,rfl⟩

#print axioms rangeCloneModel_satisfies
#print axioms rangeCloneModel_success
end I3
