import CompilerRowMaskFrame24
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

open aspis_prover.state_only_hiding in
/-- `columns_agree23` with the retained masking frame discharged: the same execution's clone of the
compiler's semantic c1 and the successful `apply_pool_v1_pair_forest_mask_material_v1` that produced
`noised` give `MaskFrame23`, hence `ColumnsAgree23`. -/
theorem columns_agree24 (platform : I1.PlatformWord64) (c : I1.Compilation) (hst : I2.CompilationStorage c)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci) (noised,mask_only)=ok c1)
    (hl : ∀ i, i<26 → (c1[i]!).val.length ≤ 1024)
    (hsem : host_semantic.semantic_columns c1 h1 g d=ok columns)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone c.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised)) :
    ColumnsAgree23 columns c :=
  columns_agree23 platform c hst dg ci noised mask_only c1 h1 g d columns hfrom hl hsem
    (mask_frame24 platform c noised_c1 noised material applied hcl hap)

#print axioms columns_agree24
end I3
