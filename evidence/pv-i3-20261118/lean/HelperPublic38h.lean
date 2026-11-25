import Prefix38g
import CompilerRowFromFn23
import ColumnShape36o
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000



/-- Lanes of the merged `c1` input: the first 16 are the masked trace columns, the last ten the mask-only columns. -/
theorem c1_from_fn_all38 {H T1 : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised, mask_only) = ok c1) :
    ∀ j, j < 26 → (j < 16 → (c1[j]!).val = (noised.c1[j]!).val) ∧ (16 ≤ j → (c1[j]!).val = (mask_only.val[j - 16]!).val) := by
  have key := I2.from_fn_indexed 26#usize
    (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci)
    (fun j v => (j < 16 → v.val = (noised.c1[j]!).val) ∧ (16 ≤ j → v.val = (mask_only.val[j - 16]!).val))
    (fun c => c = (noised, mask_only)) (noised, mask_only) c1 rfl ?_ h
  · intro j hj; exact key j (by have : (26#usize).val = 26 := rfl; omega)
  · intro c i x c' hc hi hcall
    subst hc
    simp only [host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31,
      host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31.call_mut] at hcall
    split at hcall
    · rename_i hlt
      obtain ⟨v, hv, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1, hv1, hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro _
        rw [vec_clone_m31_23 v x hv1, I2.index_read _ _ _ hv]
      · intro h16
        exfalso
        have : i.val < 16 := hlt
        omega
    · rename_i hlt
      obtain ⟨i2, hi2, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v, hv, hcall⟩ := I1.bind_returns _ _ _ hcall
      obtain ⟨v1, hv1, hcall⟩ := I1.bind_returns _ _ _ hcall
      cases Result.ok_injective hcall
      have hge : 16 ≤ i.val := by
        have : ¬ i.val < 16 := hlt
        omega
      have e2 : Usize.wrapping_sub i 16#usize = i2 := Result.ok_injective hi2
      have hv2 : i2.val = i.val - 16 := by
        rw [← e2]; exact I2.wrap_sub_small platform i 16#usize (by simpa using hge)
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro h16
        exfalso
        have : ¬ i.val < 16 := hlt
        omega
      · intro _
        rw [vec_clone_m31_23 v x hv1, I2.index_read _ _ _ hv, Array.getElem!_Nat_eq, hv2]

/-- HELPER PUBLIC SITE (`Err Public` of `noncanonical_inputs` in `build_with_helper_mode`) on every randomness that
reaches it: the merged `c1` columns (masked trace columns `noised`, mask-only columns), `d` and `g` are canonical, so the
emitted `noncanonical_inputs` returns `false`. -/
theorem helper_public_site38 {H T1 : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (ci : host_semantic.Commitments T1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize) (d g : Array aspis_core.field.QM31 1024#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised, mask_only) = ok c1)
    (hn : Inv37 noised)
    (hmo : ∀ i, i < 10 → (mask_only.val[i]!).val.length = 1024 ∧ ∀ y ∈ (mask_only.val[i]!).val, CanonM31 y)
    (hd : ∀ q ∈ d.val, CanonQM31 q) (hg : ∀ q ∈ g.val, CanonQM31 q) :
    host_semantic.noncanonical_inputs c1 d g = ok false := by
  have hc := c1_from_fn_all38 platform dg ci noised mask_only c1 hfrom
  apply noncanonical_inputs_of_canon36 platform c1 d g _ hd hg
  intro j hj
  obtain ⟨h1, h2⟩ := hc j hj
  by_cases hj16 : j < 16
  · rw [h1 hj16]; exact hn j hj16
  · have := h2 (by omega)
    rw [this]
    exact hmo (j - 16) (by omega)

#print axioms helper_public_site38
end I3
