import I3MorePolynomialOperations
import R0P.Value

/-! Generic support for the owner proof port, on ProverAspis field types.
Origin details are in PARTIAL-NATIVE-PROVENANCE-S7.tsv. No library law added. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace I3.PartialRangeSourceS7
open Aeneas Aeneas.Std ProverAspis PVQM31 I3
open AspisV8R15.ExactTowerBase

def arrayAt {α : Type} {n : Usize} (a : Array α n) (i : Fin n.val) : α :=
  a.val[i.val]'(by have := a.property; omega)

theorem array_index_at {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) :
    Array.index_usize a i = .ok (arrayAt a ⟨i.val, h⟩) := by
  have hi : i.val < a.val.length := by have := a.property; omega
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  rfl

abbrev FrontierArray := Array (Array aspis_core.field.M31 8#usize) 20#usize

theorem state_array_update {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (x : α) (hi : i.val < n.val) :
    ∃ b, Array.update a i x = .ok b ∧
      ∀ j, arrayAt b j = if j.val = i.val then x else arrayAt a j := by
  have hl : i.val < a.val.length := by have := a.property; omega
  refine ⟨a.set i x, ?_, ?_⟩
  · simp [Array.update,Array.getElem?_Usize_eq,List.getElem?_eq_getElem hl,Aeneas.Std.Array.set]
  · intro j; simp [arrayAt,List.getElem_set,eq_comm]

theorem usize_sub_no_wrap (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hx : x.val < (UScalar.size UScalarTy.Usize) := x.hSize
  have hy : y.val < (UScalar.size UScalarTy.Usize) := y.hSize
  have he : x.val + ((UScalar.size UScalarTy.Usize) - y.val) = x.val - y.val + (UScalar.size UScalarTy.Usize) := by omega
  rw [he, Nat.add_mod]
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega : x.val-y.val < (UScalar.size UScalarTy.Usize))]

theorem mul_base_word_refines (x : aspis_core.field.QM31) (y : aspis_core.field.M31)
    (hx : CanonQM31 x) (hy : CanonM31 y) :
    ∃ out, aspis_core.field.QM31.mul_m31 x y = .ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 x*(y.val : QM31Exact) := by
  obtain ⟨out,ho,co,eo⟩ := I3.qm31_scalar x y hx hy
  exact ⟨out,ho,co,by simpa only [absM31,map_natCast] using eo⟩

#print axioms array_index_at
#print axioms state_array_update
#print axioms usize_sub_no_wrap
#print axioms mul_base_word_refines
end I3.PartialRangeSourceS7
