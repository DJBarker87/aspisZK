import Mask37b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The facts the check sites need about one built mask material, for the layout's `active` array. -/
def MaterialFacts37 (active : Array Bool 1024#usize) (cells : Slice aspis_statement.trace_v4.TraceCell)
    (m : StateOnlyMaskMaterial) : Prop :=
  m.c1.val.length = cells.val.length ∧ (∀ x ∈ m.c1.val, CanonM31 x) ∧
  (∀ i, i < 10 → BalM37 active ((m.mask_only_c1.val[i]!).val)) ∧
  BalQ37 active m.g.val ∧ BalQ37 active m.h1_padding.val

/-- `build_mask_material_for_layout` returning `Ok`, for every seed, entropy, context, cells and nonce store: the built
material has canonical cell masks of the cell count, and balanced (zero-sum over the inactive rows of `active`)
mask-only columns, `g` and `h1_padding`, all canonical and of length 1024. -/
theorem build_material_37 {H T1 : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (st : StateOnlyMaskNonceStore T1) (hash : H) (binding : Array U8 32#usize)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (entropy : Array U8 32#usize) (store store' : T1)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (material : StateOnlyMaskMaterial)
    (h : build_mask_material_for_layout dg st hash binding ctx entropy store cells active
      = ok (core.result.Result.Ok material, store')) :
    MaterialFacts37 active cells material := by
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
    refine ⟨?_, hc1, k2, k3, k4⟩
    rw [hl1]
    simp [Slice.len_val]

#print axioms build_material_37
end I3
