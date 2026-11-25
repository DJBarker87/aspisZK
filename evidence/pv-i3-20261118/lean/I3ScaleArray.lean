import I3ScaleLoop
import I3InternalMapCanonical
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def nativeScaleArray (factor : aspis_core.field.QM31) (before : Array aspis_core.field.QM31 33#usize) : Result (Array aspis_core.field.QM31 33#usize) := do
  let pair ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter before
  let result ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3 pair.1 (fun im => im) factor
  ok (pair.2 (result.2 result.1))

theorem scale_array_polynomial (factor : aspis_core.field.QM31) (before out : Array aspis_core.field.QM31 33#usize)
    (cf : CanonQM31 factor) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (pf : Polynomial QM31Exact) (x : QM31Exact)
    (ef : absQM31 factor=pf.eval x) (ep : ∀ j, j < 33 → (p j).eval x=absQM31 before[j]!)
    (success : nativeScaleArray factor before=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 33 → (pf*p j).eval x=absQM31 out[j]! := by
  unfold nativeScaleArray at success
  simp only [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,bind_ok] at success
  obtain ⟨⟨im,back⟩,hloop,success⟩ := I1.bind_returns _ _ _ success
  have h := scale_loop_readback (Array.to_slice before) factor cf (by simpa only [Array.val_to_slice] using cb)
    p pf x ef (by
      intro j hj
      rw [Array.val_to_slice] at hj
      have hj33 : j < 33 := by simpa only [Array.property,show (33#usize).val=33 from rfl] using hj
      simpa only [Array.val_to_slice,Array.getElem!_Nat_eq] using ep j hj33)
    _ im (fun im => im) back rfl (by simp) (by intro im h; exact h) hloop
  have len : (back im).slice.val.length=33 := by
    have he := h.1
    rw [Array.val_to_slice] at he
    simpa only [Array.property,show (33#usize).val=33 from rfl] using he
  have eo := Result.ok_injective success
  have er : out.val=(back im).slice.val := by
    rw [←eo]
    simp [Array.from_slice,len]
  refine ⟨array_all_from_read out CanonQM31 (fun j => ?_),?_⟩
  · simp only [Array.getElem!_Nat_eq,er]
    exact (h.2 j.val (by omega) (by simpa [Array.to_slice,Array.property] using j.isLt)).1
  · intro j hj
    simp only [Array.getElem!_Nat_eq,er]
    exact (h.2 j (by omega) (by simpa [Array.to_slice,Array.property] using hj)).2.symm

#print axioms scale_array_polynomial
end I3
