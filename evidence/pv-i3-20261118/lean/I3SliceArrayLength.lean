import I3SelectedLayout
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

theorem slice_array_length {T : Type} {n : Usize} (a : Array T n) :
    Slice.len (Array.to_slice a)=n := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len,Array.val_to_slice,Array.property]

#print axioms slice_array_length
end I3
