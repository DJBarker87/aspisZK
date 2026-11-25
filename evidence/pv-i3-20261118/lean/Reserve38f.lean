import Pad38e
import Reserve37l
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


def MaterialPad38 (active : Array Bool 1024#usize) (m : StateOnlyMaskMaterial) : Prop :=
  ∀ r, r < 1024 → active.val[r]! = true → m.h1_padding.val[r]! = aspis_core.field.QM31.ZERO

theorem build_material_38 {H T1 : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (st : StateOnlyMaskNonceStore T1) (hash : H) (binding : Array U8 32#usize)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (entropy : Array U8 32#usize) (store store' : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (material : StateOnlyMaskMaterial)
    (h : build_mask_material_for_layout dg st hash binding ctx entropy store cells active
      = ok (core.result.Result.Ok material, store')) :
    MaterialFacts37 active cells material ∧ MaterialPad38 active material := by
  unfold build_mask_material_for_layout at h
  obtain ⟨⟨b, ns1⟩, hres, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    simp at e
  · simp only [ite_true] at h
    bt r hr val
    ba
    bn dep hdep
    bt2 r1 hr1 val1
    bt2 r2 hr2 val2
    bt2 r3 hr3 val3
    bt2 r4 hr4 val4
    have e := Result.ok_injective h
    have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
    subst e1
    obtain ⟨hl1, hc1⟩ := sample_mask_cells_37 platform dg _ _ _ _ hr1
    have k2 := sample_mask_columns_37 platform dg _ _ _ _ _ hr2
    have k3 := sample_mask_g_37 platform dg _ _ _ _ _ hr3
    have k4 := sample_padding_37 platform dg _ _ _ _ _ hr4
    refine ⟨⟨?_, hc1, k2, k3, k4⟩, sample_padding_zero38 platform dg _ _ _ _ _ hr4⟩
    rw [hl1]
    simp [Slice.len_val]


/-- The layout the material was built for. -/
def LayoutFacts38 (material : StateOnlyMaskMaterial) : Prop :=
  ∃ (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize),
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
      = ok (core.result.Result.Ok cellsV) ∧
    pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active) ∧
    MaterialFacts37 active (alloc.vec.Vec.deref cellsV) material ∧ MaterialPad38 active material

theorem material_entropy_38 {H T1 : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (store : StateOnlyMaskNonceStore T1) (hash : H)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (entropy : Array U8 32#usize) (ns0 : T1) (material : StateOnlyMaskMaterial) (ns : T1)
    (h : build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref dg store hash binding context entropy ns0
      = ok (core.result.Result.Ok material, ns)) : LayoutFacts38 material := by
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
      have hrv : r = core.result.Result.Ok val := by
        cases r with
        | Ok x =>
          simp [core.result.Result.map_err] at hr1
          rw [hr1]
        | Err e =>
          exfalso
          unfold core.result.Result.map_err at hr1
          obtain ⟨x, hx, hr1⟩ := I1.bind_returns _ _ _ hr1
          have := Result.ok_injective hr1
          cases this
      rw [hrv] at hr
      exact ⟨val, val1, hr, hr2, build_material_38 platform dg store hash binding context entropy ns0 ns _ _ material h⟩


theorem reserve_build_38 {H T1 : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (store : StateOnlyMaskNonceStore T1)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (hash : H)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (ns0 : T1) (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (material : StateOnlyMaskMaterial) (ns : T1)
    (h : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg store attempt hash binding context ns0 = ok (core.result.Result.Ok (reserved, material), ns)) :
    LayoutFacts38 material := by
  unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest at h
  obtain ⟨bne, hbne, h⟩ := I1.bind_returns _ _ _ h
  split at h
  · have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    cases e1
  · split at h
    · have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      cases e1
    · split at h
      · have e := Result.ok_injective h
        have e1 := (Prod.mk.inj e).1
        cases e1
      · obtain ⟨⟨b1, ns1⟩, hres, h⟩ := I1.bind_returns _ _ _ h
        change (if b1 = true then _ else _) = _ at h
        split at h
        · obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨r, pre⟩, hr, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
          rcases r with val | err
          · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            have e2 := Result.ok_injective hcf
            subst e2
            dsimp only at h
            split at h
            · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              have e := Result.ok_injective h
              have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
              have e3 := (Prod.mk.inj e1).2
              subst e3
              exact material_entropy_38 platform _ _ _ _ _ _ _ _ _ hr
            · have e := Result.ok_injective h
              have e1 := (Prod.mk.inj e).1
              cases e1
          · exfalso
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            have e2 := Result.ok_injective hcf
            subst e2
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_ok, bind_tc_ok] at h
            have e := Result.ok_injective h
            have e1 := (Prod.mk.inj e).1
            simp at e1
        · have e := Result.ok_injective h
          have e1 := (Prod.mk.inj e).1
          cases e1


#print axioms reserve_build_38
end I3
