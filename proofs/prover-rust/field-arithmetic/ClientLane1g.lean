import ClientQM31SquareRefine
import SourceValueComplement
import SourceMultilinearFold

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
/-- Concrete decoding into the retained quadratic-over-quadratic field. -/
abbrev D := PVQM31.absQM31
abbrev Q31 := AspisV8R15.ExactTowerBase.QM31Exact

theorem concrete_qm31_add : QM31AddRefinement ValueCanonical D := by
  intro a b ha hb
  exact PVQM31.qm31_add_refines a b ha hb

theorem concrete_qm31_mul : QM31MulRefinement ValueCanonical D := by
  intro a b ha hb
  exact PVQM31.qm31_mul_refines a b ha hb

/-- The same valid/decoder interface as the lane's addition and multiplication. -/
def QM31SquareRefinement {Q : Type} [Mul Q] (valid : K → Prop) (decode : K → Q) : Prop :=
  ∀ a, valid a → ∃ c,
    aspis_core.field.QM31.square a = ok c ∧ valid c ∧ decode c = decode a * decode a

theorem concrete_qm31_square : QM31SquareRefinement ValueCanonical D := by
  intro a ha
  obtain ⟨c,hc,hv,hd⟩ := PVQM31.qm31_square_refines a ha
  exact ⟨c,hc,hv,by simpa only [pow_two] using hd⟩

theorem concrete_D_zero : D aspis_core.field.QM31.ZERO = 0 := PVQM31.absQM31_zero
theorem concrete_D_one : D aspis_core.field.QM31.ONE = 1 := PVQM31.absQM31_one

/-- The return-sensitive form needed by the V2 source power join. -/
theorem native_qm31_square_from_mul (a c : K) (ha : ValueCanonical a)
    (hc : aspis_core.field.QM31.square a = ok c) :
    ValueCanonical c ∧ D c = D a * D a := by
  obtain ⟨z,hz,hv,hd⟩ := concrete_qm31_square a ha
  have : z = c := by simpa [hc] using hz.symm
  subst c
  exact ⟨hv,hd⟩

#print axioms concrete_qm31_add
#print axioms concrete_qm31_mul
#print axioms concrete_qm31_square
#print axioms concrete_D_zero
#print axioms concrete_D_one
#print axioms native_qm31_square_from_mul
end PVSim.SourceGuard
