import Reserve38f
import Site37n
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

theorem array_list_of_index38 (a : Array aspis_core.field.QM31 1024#usize) (v : alloc.vec.Vec aspis_core.field.QM31)
    (hl : v.val.length = 1024) (hi : ∀ (i : Nat) (y : aspis_core.field.QM31), a.val[i]? = some y → v.val[i]? = some y) :
    a.val = v.val := by
  have hlen1024 : (1024#usize).val = 1024 := by simp
  apply List.ext_getElem?
  intro i
  have hal : a.val.length = 1024 := by rw [a.property]; exact hlen1024
  by_cases hi' : i < 1024
  · rw [List.getElem?_eq_getElem (by omega : i < a.val.length)]
    exact (hi i _ (List.getElem?_eq_getElem (by omega))).symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- EVERY-RANDOMNESS FACTS of the prefix of `prove_masked_with_attempt` up to the `from_fn` conversions. -/
theorem prefix_facts_38 (platform : I1.PlatformWord64) (t1 : StdMemTakeVecM31ReturnsOld)
    (t2 : StdMemTakeArrVecM31ReturnsOld) (t3 : StdMemTakeVecQM31ReturnsOld)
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
    (htf : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val3 = ok val4)
    (hg : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.g = ok g)
    (hh : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) val1.h1_padding = ok h1p) :
    ∃ (active : Array Bool 1024#usize),
      pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok active) ∧
      Inv37 noised_c11 ∧
      (∀ i, i < 10 → (val1.mask_only_c1.val[i]!).val.length = 1024 ∧ ∀ y ∈ (val1.mask_only_c1.val[i]!).val, CanonM31 y) ∧
      (∀ q ∈ val4.val, CanonQM31 q) ∧ (∀ q ∈ g.val, CanonQM31 q) ∧
      (∀ r, r < 1024 → CanonQM31 (Array.to_slice h1p).val[r]!) ∧
      (∀ j, j < 1024 → active.val[j]! = true → (Array.to_slice h1p).val[j]! = aspis_core.field.QM31.ZERO) ∧
      ∑ r ∈ Finset.range 1024, (if active.val[r]! = true then 0 else absQM31 (Array.to_slice h1p).val[r]!) = 0 := by
  obtain ⟨cellsV, active, hcells, hact, hmf, hpad⟩ := reserve_build_38 platform dg store attempt hash binding ctx ns0 reserved material ns1 hres
  have hlay := apply_entry_37 noised_c1 noised_c11 material val1 cellsV active hcells hact happ
  have hinv1 : Inv37 noised_c1 := by
    have e := I2.clone_trace24 _ _ hcl
    unfold Inv37 at hinvc ⊢
    rw [e]; exact hinvc
  obtain ⟨hI, hbal, hmo, hgm, hhm⟩ := apply_layout_37 platform t1 t2 t3 noised_c1 noised_c11 material _ active val1 hinv1 hmf.2.1 hlay
  have hlink := active_masks_link_37 platform active val2 hact hmask
  obtain ⟨_, _, hmoB, hgB, hhB⟩ := hmf
  have hdB := derive_d_37 platform t3 dg reserved hash ctx val2 val3 hmask hd
  have hv4 : val4.val = val3.val := array_list_of_index38 val4 val3 hdB.1 (from_fn_vec_index37c dg chk st _ _ htf)
  have hlg : val1.g.val.length = 1024 := by rw [hgm]; exact hgB.1
  have hlh : val1.h1_padding.val.length = 1024 := by rw [hhm]; exact hhB.1
  have hgl : g.val = val1.g.val := array_list_of_index38 g val1.g hlg (from_fn_vec_index37 dg chk st _ _ hg)
  have hhl : h1p.val = val1.h1_padding.val := array_list_of_index38 h1p val1.h1_padding hlh (from_fn_vec_index37b dg chk st _ _ hh)
  have hh1B : BalQ37 active h1p.val := by rw [hhl, hhm]; exact hhB
  have hs : (Array.to_slice h1p).val = h1p.val := by simp [Array.to_slice]
  obtain ⟨hpc, hps⟩ := balq_rows38 active (Array.to_slice h1p) h1p.val hs hh1B
  refine ⟨active, hact, hI, ?_, ?_, ?_, hpc, ?_, hps⟩
  · intro i hi
    have := hmoB i hi
    rw [hmo]
    exact ⟨this.1, this.2.1⟩
  · intro q hq
    rw [hv4] at hq
    exact hdB.2.1 q hq
  · intro q hq
    rw [hgl, hgm] at hq
    exact hgB.2.1 q hq
  · intro j hj hact'
    rw [hs, hhl, hhm]
    exact hpad j hj hact'

#print axioms prefix_facts_38
end I3
