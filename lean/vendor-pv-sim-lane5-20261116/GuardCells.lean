import GuardPivot
import GuardPortField

namespace PVGuard
open Aeneas Aeneas.Std Result ProverAspis
open PVGuardPort.M31

def RowCanonical (r : Row) : Prop := ∀ i, i < 5 → Canonical r.val[i]!
def rowValue (r : Row) (i : Nat) : PVGuardPort.M31.K := decode r.val[i]!

theorem row_set_at (r : Row) (j : Usize) (z : F) (hj : j.val < 5) :
    (r.set j z).val[j.val]! = z := by
  simpa only [Array.getElem!_Nat_eq] using
    Array.getElem!_Nat_set_eq r j j.val z ⟨rfl, by simpa [Array.length_eq] using hj⟩

theorem row_set_ne (r : Row) (j : Usize) (i : Nat) (z : F) (hi : i ≠ j.val) :
    (r.set j z).val[i]! = r.val[i]! := by
  simpa only [Array.getElem!_Nat_eq] using
    Array.getElem!_Nat_set_ne r j i z (Ne.symm hi)

/-- Exact source cell update, canonicality, and field multiplication. -/
theorem scale_cell (r : Row) (inverse : F) (j : Usize)
    (hr : RowCanonical r) (hi : Canonical inverse) (hj : j.val < 5) :
    ∃ out, prover.extra_mask_scale_cell r inverse j = ok out ∧ RowCanonical out ∧
      ∀ i, i < 5 → rowValue out i =
        if i = j.val then rowValue r i * decode inverse else rowValue r i := by
  obtain ⟨z, hz, hzc, hzd⟩ := mul_residue r.val[j.val]! inverse (hr j.val hj) hi
  refine ⟨r.set j z, ?_, ?_, ?_⟩
  · unfold prover.extra_mask_scale_cell
    rw [array_index_bang r j (by simpa [Array.length_eq] using hj), bind_ok,
      hz, bind_ok, array_update r j z (by simpa [Array.length_eq] using hj)]
  · intro i hbound
    by_cases he : i = j.val
    · subst i
      rw [row_set_at r j z hj]
      exact hzc
    · rw [row_set_ne r j i z he]
      exact hr i hbound
  · intro i hbound
    unfold rowValue
    by_cases he : i = j.val
    · subst i
      rw [row_set_at r j z hj]
      simpa only [ite_true] using hzd
    · rw [row_set_ne r j i z he]
      simp only [he, ite_false]

/-- Exact source cell update and the corresponding elementary row operation. -/
theorem subtract_cell (PlatformWord64 : Word64) (r pivot : Row) (factor : F) (j : Usize)
    (hr : RowCanonical r) (hp : RowCanonical pivot) (hf : Canonical factor)
    (hj : j.val < 5) :
    ∃ out, prover.extra_mask_subtract_cell r pivot factor j = ok out ∧ RowCanonical out ∧
      ∀ i, i < 5 → rowValue out i =
        if i = j.val then rowValue r i - decode factor * rowValue pivot i else rowValue r i := by
  obtain ⟨prod, hprod, hpc, hpd⟩ := mul_residue factor pivot.val[j.val]! hf (hp j.val hj)
  obtain ⟨z, hz, hzc, hzd⟩ := sub_residue PlatformWord64 r.val[j.val]! prod (hr j.val hj) hpc
  refine ⟨r.set j z, ?_, ?_, ?_⟩
  · unfold prover.extra_mask_subtract_cell
    rw [array_index_bang r j (by simpa [Array.length_eq] using hj), bind_ok,
      array_index_bang pivot j (by simpa [Array.length_eq] using hj), bind_ok,
      hprod, bind_ok, hz, bind_ok,
      array_update r j z (by simpa [Array.length_eq] using hj)]
  · intro i hbound
    by_cases he : i = j.val
    · subst i
      rw [row_set_at r j z hj]
      exact hzc
    · rw [row_set_ne r j i z he]
      exact hr i hbound
  · intro i hbound
    unfold rowValue
    by_cases he : i = j.val
    · subst i
      rw [row_set_at r j z hj]
      simpa only [ite_true, hpd] using hzd
    · rw [row_set_ne r j i z he]
      simp only [he, ite_false]

#print axioms row_set_at
#print axioms row_set_ne
#print axioms scale_cell
#print axioms subtract_cell
end PVGuard
