import CompilerRowPadCanon33a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- `build_mask_material_for_layout` returning `Ok material`: the padding vector of `material` is canonical.  The
padding is exactly the `Ok` value of the emitted `sample_mask_h1_padding` on the expander left by the earlier
sampling steps. -/
theorem material_layout_canon33 {H T1 : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (store : StateOnlyMaskNonceStore T1) (hash : H)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Array U8 32#usize) (ns0 : T1) (cells : Slice aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize) (material : StateOnlyMaskMaterial) (ns : T1)
    (h : build_mask_material_for_layout dg store hash binding context entropy ns0 cells active
      = ok (core.result.Result.Ok material, ns)) :
    ∀ x ∈ material.h1_padding.val, CanonQM31 x := by
  unfold build_mask_material_for_layout at h
  obtain ⟨⟨b, ns1⟩, hres, h⟩ := I1.bind_returns _ _ _ h
  change (if b = true then _ else _) = _ at h
  split at h
  · bt r hr val
    bn expander he
    bn dep hd
    bt2 r1 hr1 val1
    bt2 r2 hr2 val2
    bt2 r3 hr3 val3
    obtain ⟨⟨r4, e4⟩, hr4, h⟩ := I1.bind_returns _ _ _ h
    tryc r4 val4
    have e := Result.ok_injective h
    have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
    subst e1
    exact sample_padding_canon33 platform dg _ _ _ _ _ hr4
  · have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    cases e1

/-- `build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref` returning `Ok material`. -/
theorem material_entropy_canon33 {H T1 : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (store : StateOnlyMaskNonceStore T1) (hash : H)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Array U8 32#usize) (ns0 : T1) (material : StateOnlyMaskMaterial) (ns : T1)
    (h : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref dg store hash binding context entropy ns0
      = ok (core.result.Result.Ok material, ns)) :
    ∀ x ∈ material.h1_padding.val, CanonQM31 x := by
  unfold build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref at h
  split at h
  · have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    cases e1
  · split at h
    · have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      cases e1
    · bn r hr
      bt r1 hr1 val
      bt r2 hr2 val1
      exact material_layout_canon33 platform dg store hash binding context entropy ns0 _ _ material ns h

#print axioms material_layout_canon33
#print axioms material_entropy_canon33
end I3
