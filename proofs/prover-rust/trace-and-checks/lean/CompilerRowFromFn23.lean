import CompilerRowSemanticColumns23
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem vec_clone_m31_23 (v : alloc.vec.Vec aspis_core.field.M31) (v1 : alloc.vec.Vec aspis_core.field.M31)
    (h : alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v=ok v1) : v1.val=v.val := by
  unfold alloc.vec.CloneVec.clone at h
  obtain ⟨s,hs,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨out,hout,hv⟩ := I2.spec_return7 _ _
    (Slice.clone_spec (clone := aspis_core.field.M31.Insts.CoreCloneClone.clone) (s := v.slice)
      (by intro x _; rfl))
  have e : out=s := Result.ok_injective (hout.symm.trans hs)
  subst e
  rw [← hv]

/-- The first 16 lanes of the merged c1 input are the (masked) semantic c1 columns. -/
theorem c1_from_fn_lanes23 {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised,mask_only)=ok c1) :
    ∀ j, j<16 → (c1[j]!).val=(noised.c1[j]!).val := by
  have key := I2.from_fn_indexed 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci)
    (fun j v => j<16 → v.val=(noised.c1[j]!).val)
    (fun c => c=(noised,mask_only)) (noised,mask_only) c1 rfl ?_ h
  · intro j hj; exact key j (by have : (26#usize).val=26 := rfl; omega) hj
  · intro c i x c' hc hi hcall
    subst hc
    simp only [host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
      host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut] at hcall
    split at hcall
    · rename_i hlt
      obtain ⟨v,hv,hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1,hv1,hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      refine ⟨?_,rfl⟩
      intro _
      rw [vec_clone_m31_23 v x hv1,I2.index_read _ _ _ hv]
    · rename_i hlt
      obtain ⟨i2,hi2,hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v,hv,hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1,hv1,hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      refine ⟨?_,rfl⟩
      intro hj
      exfalso
      have : ¬ i.val<16 := hlt
      omega

#print axioms vec_clone_m31_23
#print axioms c1_from_fn_lanes23
end I3
