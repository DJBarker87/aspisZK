import RegistryStages10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false

theorem legacy_prefix_push10 (n : Nat) (hn : n < 127) :
    alloc.vec.Vec.push (legacyPrefixVec10 n) (legacyRows10[n]'(by rw [legacy_rows_length10]; exact hn)) =
      ok (legacyPrefixVec10 (n+1)) := by
  have len : (legacyPrefixVec10 n).val.length ≤ 127 := by
    simp only [legacyPrefixVec10,alloc.vec.Vec.from_val,List.length_take,legacy_rows_length10]
    omega
  have cap : (legacyPrefixVec10 n).val.length < Usize.max := by scalar_tac
  obtain ⟨out,h,vals⟩ := spec_return7 _ _ (alloc.vec.Vec.push_spec (legacyPrefixVec10 n)
    (legacyRows10[n]'(by rw [legacy_rows_length10]; exact hn)) cap)
  have eq : out = legacyPrefixVec10 (n+1) := by
    apply alloc.vec.Vec.ext
    rw [vals]
    simp only [legacyPrefixVec10,alloc.vec.Vec.from_val]
    exact (List.take_succ_eq_append_getElem (by rw [legacy_rows_length10]; exact hn)).symm
  simpa only [eq] using h

#print axioms legacy_prefix_push10
end I2
