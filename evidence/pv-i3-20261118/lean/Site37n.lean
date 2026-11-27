import FromFn37m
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

/-- NAMED DRAFT (not adopted): `Vec<T> -> [T; N]` `TryFrom` returning `Ok a` hands the contents on unchanged. The emitted
`Array.Insts.CoreConvertTryFromVecVec.try_from` is an extern with no specification. Projection form, implication only. -/
def StdArrayTryFromVecContentsDraft : Prop :=
  ∀ (n : Usize) (v : alloc.vec.Vec aspis_core.field.QM31) (a : Array aspis_core.field.QM31 n),
    Array.Insts.CoreConvertTryFromVecVec.try_from alloc.alloc.Global n v = ok (core.result.Result.Ok a) → a.val = v.val

/-- NAMED DRAFT (not adopted): the same conversion is total on a vector of length exactly `N` (returns `Ok`). -/
def StdArrayTryFromVecTotalDraft : Prop :=
  ∀ (n : Usize) (v : alloc.vec.Vec aspis_core.field.QM31), v.val.length = n.val →
    ∃ a, Array.Insts.CoreConvertTryFromVecVec.try_from alloc.alloc.Global n v = ok (core.result.Result.Ok a)

/-- `apply_pool_v1_pair_forest_mask_material_v1` returning `Ok`, for the same layout the material was built for, is the layout
function. -/
theorem apply_entry_37 (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (hcells : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1
      = ok (core.result.Result.Ok cellsV))
    (hact : pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active))
    (h : apply_pool_v1_pair_forest_mask_material_v1 trace material = ok (core.result.Result.Ok applied, noised)) :
    apply_mask_material_for_layout trace material (alloc.vec.Vec.deref cellsV) active
      = ok (core.result.Result.Ok applied, noised) := by
  unfold apply_pool_v1_pair_forest_mask_material_v1 at h
  rw [hcells] at h
  simp only [bind_ok] at h
  simp [core.result.Result.map_err, apply_pool_v1_pair_forest_mask_material_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch, hact] at h
  exact h



/-- `derive_pool_v1_pair_forest_zero_factor_d_with_digest` returning `Ok d`: `d` is balanced over the rows whose mask bit is clear
in the constant `u16` masks. -/
theorem derive_d_37 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld) {H : Type}
    (dg : aspis_core.digest.Digest32 H) (self : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets) (hash : H)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (m : Array U16 64#usize)
    (d : alloc.vec.Vec aspis_core.field.QM31)
    (hm : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      = ok (core.result.Result.Ok m))
    (h : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest dg self hash ctx
      = ok (core.result.Result.Ok d)) : BalMaskQ37 m d.val := by
  unfold aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest at h
  bn r hr
  bt r1 hr1 val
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
  have hvm : val = m := core.result.Result.Ok.inj (Result.ok_injective (hr.symm.trans hm))
  rw [hvm] at h
  exact derive_d_core_37 platform takeRow dg self hash ctx _ m d h

/-- THE PADDING SITE OF `prove_masked_with_attempt`, on every randomness: once the run has reached the five padding tests
(material built and applied, `d` derived and converted), none of them fires.  Premises: the compile return's columns are
canonical of length 1024 (`hinvc`, the `I1.i1_target` content), the two instances of the ADOPTED `core::mem::take` row for
`Vec<M31>` and `[Vec<M31>;10]`, and the two NAMED DRAFTS `StdArrayTryFromVecContentsDraft` / `StdArrayTryFromVecTotalDraft`
for the `Vec -> [T;1024]` conversion of `d`. -/
theorem padding_site_37 (platform : I1.PlatformWord64) (t1 : StdMemTakeVecM31ReturnsOld)
    (t2 : StdMemTakeArrVecM31ReturnsOld) (t3 : StdMemTakeVecQM31ReturnsOld) (tf : StdArrayTryFromVecContentsDraft)
    {H C T2 T1 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) (store : StateOnlyMaskNonceStore T1)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (hinvc : Inv37 compiled.semantic_c1)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (hash : H)
    (binding : Array U8 32#usize) (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (ns0 ns1 : T1)
    (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets) (material : StateOnlyMaskMaterial)
    (noised_c1 noised_c11 : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (val1 : AppliedStateOnlyMasks)
    (val2 : Array U16 64#usize) (val3 : alloc.vec.Vec aspis_core.field.QM31) (val4 g h1p : Array aspis_core.field.QM31 1024#usize)
    (hres : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg store attempt hash binding ctx ns0 = ok (core.result.Result.Ok (reserved, material), ns1))
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1 = ok noised_c1)
    (happ : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok val1, noised_c11))
    (hmask : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      = ok (core.result.Result.Ok val2))
    (hd : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_pair_forest_zero_factor_d_with_digest dg reserved hash ctx
      = ok (core.result.Result.Ok val3))
    (htf : Array.Insts.CoreConvertTryFromVecVec.try_from alloc.alloc.Global 1024#usize val3 = ok (core.result.Result.Ok val4))
    (hg : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.g = ok g)
    (hh : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.h1_padding = ok h1p) :
    alloc.vec.Vec.len val1.g = 1024#usize ∧ alloc.vec.Vec.len val1.h1_padding = 1024#usize ∧
    prover.count_inactive_balanced (Array.to_slice noised_c11.c1) val2 = ok 16#usize ∧
    prover.count_inactive_balanced (Array.to_slice val1.mask_only_c1) val2 = ok 10#usize ∧
    prover.inactive_sum_k (Array.to_slice val4) val2 = ok aspis_core.field.QM31.ZERO ∧
    prover.inactive_sum_k (Array.to_slice g) val2 = ok aspis_core.field.QM31.ZERO ∧
    prover.inactive_sum_k (Array.to_slice h1p) val2 = ok aspis_core.field.QM31.ZERO := by
  obtain ⟨cellsV, active, hcells, hact, hmf⟩ := reserve_build_37 platform dg store attempt hash binding ctx ns0 reserved material ns1 hres
  have hlay := apply_entry_37 noised_c1 noised_c11 material val1 cellsV active hcells hact happ
  have hinv1 : Inv37 noised_c1 := by
    have e := I2.clone_trace24 _ _ hcl
    unfold Inv37 at hinvc ⊢
    rw [e]; exact hinvc
  obtain ⟨hI, hbal, hmo, hgm, hhm⟩ := apply_layout_37 platform t1 t2 t3 noised_c1 noised_c11 material _ active val1 hinv1 hmf.2.1 hlay
  have hlink := active_masks_link_37 platform active val2 hact hmask
  obtain ⟨_, _, hmoB, hgB, hhB⟩ := hmf
  have hdB := derive_d_37 platform t3 dg reserved hash ctx val2 val3 hmask hd
  have hv4 : val4.val = val3.val := tf _ _ _ htf
  have hlen1024 : (1024#usize).val = 1024 := by simp
  have hlg : val1.g.val.length = 1024 := by rw [hgm]; exact hgB.1
  have hlh : val1.h1_padding.val.length = 1024 := by rw [hhm]; exact hhB.1
  -- the arrays g, h1p have the lists of the vectors
  have hlist : ∀ (a : Array aspis_core.field.QM31 1024#usize) (v : alloc.vec.Vec aspis_core.field.QM31),
      v.val.length = 1024 → (∀ (i : Nat) (y : aspis_core.field.QM31), a.val[i]? = some y → v.val[i]? = some y) → a.val = v.val := by
    intro a v hl hi
    apply List.ext_getElem?
    intro i
    by_cases hi' : i < 1024
    · have hal : a.val.length = 1024 := by rw [a.property]; exact hlen1024
      rw [List.getElem?_eq_getElem (by omega : i < a.val.length)]
      exact (hi i _ (List.getElem?_eq_getElem (by omega))).symm
    · have hal : a.val.length = 1024 := by rw [a.property]; exact hlen1024
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hgl : g.val = val1.g.val := hlist g val1.g hlg (from_fn_vec_index37 dg chk st _ _ hg)
  have hhl : h1p.val = val1.h1_padding.val := hlist h1p val1.h1_padding hlh (from_fn_vec_index37b dg chk st _ _ hh)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UScalar.eq_of_val_eq; rw [vec_len_val26, hlen1024]; exact hlg
  · apply UScalar.eq_of_val_eq; rw [vec_len_val26, hlen1024]; exact hlh
  · have hall : ∀ v ∈ (Array.to_slice noised_c11.c1).val, BalMaskM37 val2 v.val := by
      intro v hv
      have hv' : v ∈ noised_c11.c1.val := by simpa [Array.to_slice, Slice.from_val] using hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
      have hc16 : noised_c11.c1.val.length = 16 := noised_c11.c1.property
      have := hbal j (by omega)
      have hh : noised_c11.c1[j]! = noised_c11.c1.val[j] := by
        rw [Array.getElem!_Nat_eq]; exact getElem!_pos _ j hj
      rw [hh] at this
      exact bal_mask_m37 active val2 _ hlink this
    rw [count_inactive_37 platform _ val2 hall]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [slice_len_val26]
    simp [Array.to_slice, Slice.from_val, noised_c11.c1.property]
  · have hall : ∀ v ∈ (Array.to_slice val1.mask_only_c1).val, BalMaskM37 val2 v.val := by
      intro v hv
      have hv' : v ∈ val1.mask_only_c1.val := by simpa [Array.to_slice, Slice.from_val] using hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv'
      have hc10 : val1.mask_only_c1.val.length = 10 := val1.mask_only_c1.property
      have hm10 : material.mask_only_c1.val.length = 10 := material.mask_only_c1.property
      have hj' : val1.mask_only_c1.val[j] = material.mask_only_c1.val[j]! := by
        rw [getElem!_pos _ j (by omega)]
        have : val1.mask_only_c1.val = material.mask_only_c1.val := by rw [hmo]
        simp [this]
      exact bal_mask_m37 active val2 _ hlink (by rw [hj']; exact hmoB j (by omega))
    rw [count_inactive_37 platform _ val2 hall]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [slice_len_val26]
    simp [Array.to_slice, Slice.from_val, val1.mask_only_c1.property]
  · exact inactive_sum_k_zero_37 platform val2 val3.val _ (by simp [Array.to_slice, Slice.from_val, hv4]) hdB
  · exact inactive_sum_k_zero_37 platform val2 val1.g.val _ (by simp [Array.to_slice, Slice.from_val, hgl])
      (bal_mask_q37 active val2 _ hlink (by rw [hgm]; exact hgB))
  · exact inactive_sum_k_zero_37 platform val2 val1.h1_padding.val _ (by simp [Array.to_slice, Slice.from_val, hhl])
      (bal_mask_q37 active val2 _ hlink (by rw [hhm]; exact hhB))

#print axioms padding_site_37
end I3
