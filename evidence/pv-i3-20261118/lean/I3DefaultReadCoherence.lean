import I3DefaultCoherence
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem qm31_get_coherent {n : Usize} (a : Array aspis_core.field.QM31 n) (i : Nat) :
    @getElem! (Array aspis_core.field.QM31 n) Nat aspis_core.field.QM31 (fun a i => i < a.val.length)
      _ I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence a i=
    @getElem! (Array aspis_core.field.QM31 n) Nat aspis_core.field.QM31 (fun a i => i < a.val.length)
      _ qm31InhabitedI3 a i := by
  rw [qm31_inhabited_coherent]

theorem qm31_array_get_coherent {n m : Usize} (a : Array (Array aspis_core.field.QM31 n) m) (i : Nat) :
    @getElem! (Array (Array aspis_core.field.QM31 n) m) Nat (Array aspis_core.field.QM31 n) (fun a i => i < a.val.length)
      _ (@instInhabitedArray aspis_core.field.QM31 n I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence) a i=
    @getElem! (Array (Array aspis_core.field.QM31 n) m) Nat (Array aspis_core.field.QM31 n) (fun a i => i < a.val.length)
      _ (@instInhabitedArray aspis_core.field.QM31 n qm31InhabitedI3) a i := by
  rw [qm31_inhabited_coherent]

#print axioms qm31_get_coherent
#print axioms qm31_array_get_coherent
end I3
