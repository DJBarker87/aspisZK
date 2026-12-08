import R2LGlueStage13Exit
import R2LS57Interface

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Model PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Exits

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-!
# Stage 1–4 Full Success Handoff & Emitted-Side `Stage5EntryRelation` Values
-/

/-- Allocation success hypotheses for Stage 4 (`Vec.try_reserve_exact` for `2^18` private salts
and `EncodingDomain.new` for S2). -/
structure Stage4AllocSuccess : Prop where
  salts_reserve : ∃ v : alloc.vec.Vec (Array U8 32#usize),
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array U8 32#usize)) 262144#usize = ok (.Ok (), v) ∧ v.val = []
  domain_new : ∃ domain : host_commitment.EncodingDomain,
    host_commitment.EncodingDomain.new = ok (.Ok domain) ∧ PTOP.R2L.X8.DomainLevelsOk domain

private theorem listN_heq {α : Type} :
    ∀ {n1 n2 : Nat} (v1 : Data.ListN.ListN α n1) (v2 : Data.ListN.ListN α n2),
      v1.toList = v2.toList → n1 = n2 ∧ HEq v1 v2
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons a v1', .cons b v2', h => by
      simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      obtain ⟨hn, hv⟩ := listN_heq v1' v2' h'
      subst hn; cases eq_of_heq hv; exact ⟨rfl, HEq.rfl⟩

private theorem slice_eq_of_val_eq {α : Type} {s1 s2 : Slice α} (h : s1.val = s2.val) : s1 = s2 := by
  cases s1 with
  | mk l1 v1 b1 =>
    cases s2 with
    | mk l2 v2 b2 =>
      obtain ⟨hl, hv⟩ := listN_heq v1 v2 h
      subst hl; cases eq_of_heq hv; rfl

private theorem vec_from_elem_29_wide_exact_spec :
    ∃ messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize),
      alloc.vec.from_elem
        (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize = ok messages0 ∧
      messages0.val = List.replicate 29 (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
  have hcl :
      (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone).clone
        (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) =
        ok (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) := by
    have hsp := core.array.CloneArray.clone_spec
      aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone
      (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) (fun _ _ => rfl)
    obtain ⟨a, ha, heq⟩ := exists_of_wp_spec hsp
    change core.array.CloneArray.clone aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone
      (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) = _
    rw [ha, ← heq]
  have hsp := alloc.vec.from_elem_spec
    (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
    (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize hcl
  obtain ⟨m, hm, hval⟩ := exists_of_wp_spec hsp
  exact ⟨m, hm, hval.1⟩

/-- Complete Stages 1–4 success theorem: whenever Stage 2 (`21345` masks) and Stage 3 (`4096` `d`
samples) both succeed, constructs `w14 : Stage1To4SuccessWitness` unconditionally (discharging
all 14 Stage 1–4 exits) AND proves every emitted-side value property of
`PTOP.R2L.S57.Stage5EntryRelation`. -/
theorem stage14_success_to_stage5
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (halloc : Stage4AllocSuccess)
    (returned : I3.CompileReturn32 payment compiled)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (sec : Secrets) (hroot : nonzero sec.root) (ms ds : List Nat)
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds)
    (hmat_built : ∀ mat cellsV active,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV) →
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) →
      (let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let pf := ExtraFrame.statement pub.pubBytes
       let digest := answer H pf
       let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
       let binding := answer H bf
       let hctx := timedSourceContext (sourceState digest) (sourceState sec.nonce)
       ∃ reserved, (eval H (reserveAndBuildMaterialProgram st H attempt (sourceState binding)
         hctx store (fun out => .done (ok out)))).2 = ok (.Ok (reserved, mat), ns)) →
      GlueMaterialBuilt cellsV active mat)
    (hd_sampled_canon : ∀ sampled : alloc.vec.Vec aspis_core.field.QM31,
      sampled.val.length = 1024 →
      (let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let pf := ExtraFrame.statement pub.pubBytes
       let digest := answer H pf
       let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
       let ctx : Context := ⟨digest, answer H bf, sec.nonce⟩
       let hctx := timedSourceContext (sourceState digest) (sourceState sec.nonce)
       ∃ reserved, (eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out)))).2 =
         balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled) →
      ∀ q ∈ sampled.val, CanonQM31 q) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    ∃ w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      (∀ i, i < 16 → (w14.noised_c1'.c1[i]!).val.length = 1024) ∧
      (∀ i, i < 16 → ∀ r, r < 1024 → CanonM31 (w14.noised_c1'.c1[i]!).val[r]!) ∧
      I3.MaskFramePoseidon25 w14.noised_c1' compiled ∧
      (∀ i, i < 10 → (w14.val1.mask_only_c1[i]!).val.length = 1024) ∧
      (∀ i, i < 10 → ∀ r, r < 1024 → CanonM31 (w14.val1.mask_only_c1[i]!).val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.d_arr.val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.g_arr.val[r]!) ∧
      (∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]!) ∧
      w14.c1_salts.val.length = 2 ^ 18 ∧
      (∀ u, u < 2 ^ 18 → w14.c1_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0x71 u))) ∧
      w14.c2_salts.val.length = 2 ^ 18 ∧
      (∀ u, u < 2 ^ 18 → w14.c2_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0xf1 u))) ∧
      PTOP.R2L.X8.DomainLevelsOk w14.domain ∧
      w14.messages0.val.length = 29 ∧
      (∀ l, l < 29 → ∀ i, i < 1024 →
        (w14.messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO) := by
  intro pub pf bf ctx
  obtain ⟨hcells, hactive⟩ := pin3_mask_layout_counts platform contents reserve72 hrange hpair
    sortTotal sortPerm dedupTotal dedupMem
  obtain ⟨cellsV, hcellsV, hcells_len⟩ := hcells
  obtain ⟨active, hactiveV, ha0, hfirst0, hcnt809⟩ := hactive
  have hcells_ex : ∃ cells : alloc.vec.Vec aspis_statement.trace_v4.TraceCell,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 =
        ok (.Ok cells) ∧ cells.val.length = 3773 := ⟨cellsV, hcellsV, hcells_len⟩
  have hactive_ex : ∃ active : Array Bool 1024#usize,
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) ∧
      active.val[0]! = false ∧ first_inactive_row active = ok 0#usize ∧
      (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) = 809 :=
    ⟨active, hactiveV, ha0, hfirst0, hcnt809⟩
  let digest := answer H pf
  let binding := answer H bf
  let hctx := timedSourceContext (sourceState digest) (sourceState sec.nonce)
  obtain ⟨srcSeed, hsrc_new, _, hsrc_asref⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok attempt.field_mask_entropy
  obtain ⟨mat, h2⟩ := stage2_mask_success_21345_eq platform hcells_ex hactive_ex st H ctx sec.root hroot
    ms hm attempt store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  let reserved : ReservedStateOnlyAttemptSecrets :=
    { mask_nonce := attempt.mask_nonce
      precommit_binding := sourceState binding
      reserved_context := hctx
      leaf_salt_seed := attempt.leaf_salt_seed
      source_mask_seed := srcSeed }
  have hmb : GlueMaterialBuilt cellsV active mat :=
    hmat_built mat cellsV active hcellsV hactiveV ⟨reserved, congrArg Prod.snd h2⟩
  obtain ⟨applied, noised, happ, hinv_noised, hpos_noised, hc1_bal_each, hmo_eq, hg_eq, hh1_eq⟩ :=
    apply_pool_v1_mask_material_total platform contents reserve72 hrange hpair
      mt1 mt2 mt3 payment compiled returned cellsV active mat hmb.shape
  have hclone := state_only_trace_foundation_clone_eq compiled.semantic_c1
  have hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
    dynamic_active_masks_match_pinned platform contents reserve72 sortTotal sortPerm dedupTotal dedupMem intoIter
  have hval_ctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved hctx = ok (.Ok ()) :=
    validate_pool_v1_context_timed reserved digest sec.nonce rfl hattempt_nonce
  let af := bindingFrame ctx
  let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx sec.root))
  obtain ⟨dseedZ, hdseed_new, hdseed_deref, _⟩ := zRow.new_ok (sourceState (answer H df))
  let exp0 : Profile21SourceExpander Hash :=
    { hash := H, seed := dseedZ, counter := 0#u64,
      block := Array.repeat 32#usize 0#u8, word := 8#usize }
  have hexp_new : Profile21SourceExpander.new oracleDigest H (sourceState (answer H df)) = ok exp0 := by
    unfold Profile21SourceExpander.new
    rw [hdseed_new]; simp only [bind_ok]; rfl
  obtain ⟨sampled, hsampled_len, h3_inner⟩ :=
    (zeroFactorDProgram_4096_eq platform H ctx sec.root reserved
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hval_ctx rfl hsrc_asref exp0 hexp_new hdseed_deref).2 ⟨ds, hd⟩
  have h3_pre : eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out))) =
      (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace),
       balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled) := by
    unfold zeroFactorDWithDigestProgram
    rw [hmasks, result_program_ok]
    simp only [core.result.Result.map_err, result_program_ok]
    exact h3_inner
  have hsampled_can : ∀ q ∈ sampled.val, CanonQM31 q :=
    hd_sampled_canon sampled hsampled_len ⟨reserved, congrArg Prod.snd h3_pre⟩
  obtain ⟨d_vec, hd_bal_ok, hd_vec_len, hd_vec_can, hd_vec_zero⟩ :=
    balanceZeroFactorD_ok_and_zero platform sampled hsampled_len hsampled_can mt3
  have h3_eval : eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out))) =
      (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace), ok (.Ok d_vec)) := by
    rw [h3_pre, hd_bal_ok]
  have h1024 : (1024#usize).val = 1024 := rfl
  have hd_len_val : d_vec.val.length = (1024#usize).val := by rw [hd_vec_len, h1024]
  let d_arr : Array aspis_core.field.QM31 1024#usize := Array.from d_vec.val hd_len_val
  have hd_arr_val : d_arr.val = d_vec.val := by simp [d_arr, Array.from_val]
  have hd_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) d_vec = ok d_arr :=
    fun AttemptCheckInst => from_fn_closure2_eq st d_vec hd_len_val AttemptCheckInst
  have hg_len_val : applied.g.val.length = (1024#usize).val := by rw [hg_eq, hmb.shape.hg_len, h1024]
  have hh1_len_val : applied.h1_padding.val.length = (1024#usize).val := by rw [hh1_eq, hmb.shape.hh1_len, h1024]
  let g_arr : Array aspis_core.field.QM31 1024#usize := Array.from applied.g.val hg_len_val
  let h1_pad_arr : Array aspis_core.field.QM31 1024#usize := Array.from applied.h1_padding.val hh1_len_val
  have hg_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) applied.g = ok g_arr :=
    fun AttemptCheckInst => from_fn_closure3_eq st applied.g hg_len_val AttemptCheckInst
  have hh1_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
      core.array.from_fn 1024#usize
        (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
          oracleDigest AttemptCheckInst st) applied.h1_padding = ok h1_pad_arr :=
    fun AttemptCheckInst => from_fn_closure4_eq st applied.h1_padding hh1_len_val AttemptCheckInst
  have hc1_bal : prover.count_inactive_balanced (Array.to_slice noised.c1)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok 16#usize := by
    apply count_inactive_balanced_c1_16 platform
    intro i hi
    have h := hc1_bal_each i hi
    rw [Array.getElem!_Nat_eq, getElem!_pos noised.c1.val i (by rw [noised.c1.property]; exact hi)] at h
    exact h
  have hmask_bal : prover.count_inactive_balanced (Array.to_slice applied.mask_only_c1)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok 10#usize := by
    apply count_inactive_balanced_mask_only_10 platform
    intro i hi
    have h := hmb.mo_bal i hi
    rw [getElem!_pos mat.mask_only_c1.val i (by rw [mat.mask_only_c1.property]; exact hi)] at h
    simpa [hmo_eq] using h
  have hd_bal : prover.inactive_sum_k (Array.to_slice d_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice d_arr = alloc.vec.Vec.deref d_vec :=
      slice_eq_of_val_eq (by simp [Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, hd_arr_val])
    rw [hseq]; exact hd_vec_zero
  have hg_bal : prover.inactive_sum_k (Array.to_slice g_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice g_arr = alloc.vec.Vec.deref mat.g :=
      slice_eq_of_val_eq (by simp [g_arr, Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, Array.from_val, hg_eq])
    rw [hseq]; exact hmb.g_bal
  have hh1_bal : prover.inactive_sum_k (Array.to_slice h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    have hseq : Array.to_slice h1_pad_arr = alloc.vec.Vec.deref mat.h1_padding :=
      slice_eq_of_val_eq (by simp [h1_pad_arr, Array.to_slice, alloc.vec.Vec.deref, Slice.from_val, Array.from_val, hh1_eq])
    rw [hseq]; exact hmb.h1_bal
  obtain ⟨c1_salts, hc1_len, hc1_eq, hc1_eval⟩ :=
    stage4_derive_private_salts_values platform H reserved ctx aspis_core.r0.merkle.C1_TAG sec.saltSeed
      rfl hattempt_nonce hval_ctx hsalt_asref halloc.salts_reserve (fun out => .done (ok out))
  obtain ⟨c2_salts, hc2_len, hc2_eq, hc2_eval⟩ :=
    stage4_derive_private_salts_values platform H reserved ctx aspis_core.r0.merkle.C2_TAG sec.saltSeed
      rfl hattempt_nonce hval_ctx hsalt_asref halloc.salts_reserve (fun out => .done (ok out))
  obtain ⟨domain, hdom, hdom_ok⟩ := halloc.domain_new
  obtain ⟨messages0, hmsgs, hmsgs_val⟩ := vec_from_elem_29_wide_exact_spec
  have h2_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => reserveAndBuildMaterialProgram st H attempt (sourceState binding) hctx store cont)
    (reserve_and_build_material_bind_law H st H attempt (sourceState binding) hctx store)
    _ (.Ok (reserved, mat), ns) h2
  have h3_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => zeroFactorDWithDigestProgram H reserved hctx cont)
    (zero_factor_d_with_digest_bind_law H H reserved hctx)
    _ (.Ok d_vec) h3_eval
  have hc1_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => derivePrivateSaltsProgram reserved hctx aspis_core.r0.merkle.C1_TAG cont)
    (derive_private_salts_bind_law H reserved hctx aspis_core.r0.merkle.C1_TAG)
    _ (.Ok c1_salts) (by simpa [eval] using hc1_eval)
  have hc2_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => derivePrivateSaltsProgram reserved hctx aspis_core.r0.merkle.C2_TAG cont)
    (derive_private_salts_bind_law H reserved hctx aspis_core.r0.merkle.C2_TAG)
    _ (.Ok c2_salts) (by simpa [eval] using hc2_eval)
  let w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store :=
    { store1 := ns
      reserved := reserved
      material := mat
      r2 := _
      hreserve := fun {_} k => h2_cps _ k
      noised_c1 := compiled.semantic_c1
      hclone := hclone
      val1 := applied
      noised_c1' := noised
      happly := happ
      active_masks := aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS
      hmasks := hmasks
      d_vec := d_vec
      r3 := _
      hd_prog := fun {_} k => h3_cps _ k
      d_arr := d_arr
      hd_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hd_len_val)
      hd_fn := fun {_} inst => hd_fn inst
      hg_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hg_len_val)
      hh1_len := UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len_val] using hh1_len_val)
      g_arr := g_arr
      h1_pad_arr := h1_pad_arr
      hg_fn := fun {_} inst => hg_fn inst
      hh1_fn := fun {_} inst => hh1_fn inst
      hc1_bal := hc1_bal
      hmask_bal := hmask_bal
      hd_bal := hd_bal
      hg_bal := hg_bal
      hh1_bal := hh1_bal
      hq_zero_eq := qm31_zero_eq_zero
      c1_salts := c1_salts
      c2_salts := c2_salts
      r4_c1 := _
      r4_c2 := _
      hc1_salts := fun {_} k => hc1_cps _ k
      hc2_salts := fun {_} k => hc2_cps _ k
      domain := domain
      hdom := hdom
      messages0 := messages0
      hmsgs := hmsgs }
  refine ⟨w14, rfl, ?_, ?_, hpos_noised, ?_, ?_, ?_, ?_, ?_, hc1_len, ?_, hc2_len, ?_, hdom_ok, ?_, ?_⟩
  · exact fun i hi => (hinv_noised i hi).1
  · intro i hi r hr
    have hlen_i := (hinv_noised i hi).1
    rw [getElem!_pos _ r (by rw [hlen_i]; exact hr)]
    exact (hinv_noised i hi).2 _ (List.getElem_mem _)
  · intro i hi
    change (applied.mask_only_c1[i]!).val.length = 1024
    rw [hmo_eq, Array.getElem!_Nat_eq]; exact hmb.shape.hmo_len i hi
  · intro i hi r hr
    change CanonM31 (applied.mask_only_c1[i]!).val[r]!
    rw [hmo_eq, Array.getElem!_Nat_eq]
    have hlen_i := hmb.shape.hmo_len i hi
    rw [getElem!_pos _ r (by rw [hlen_i]; exact hr)]
    exact hmb.mo_can i hi _ (List.getElem_mem _)
  · intro r hr
    change CanonQM31 d_arr.val[r]!
    rw [hd_arr_val, getElem!_pos d_vec.val r (by rw [hd_vec_len]; exact hr)]
    exact hd_vec_can _ (List.getElem_mem _)
  · intro r hr
    change CanonQM31 (Array.from applied.g.val hg_len_val).val[r]!
    rw [Array.from_val, hg_eq, getElem!_pos _ r (by rw [hmb.shape.hg_len]; exact hr)]
    exact hmb.g_can _ (List.getElem_mem _)
  · intro r hr
    change CanonQM31 (Array.from applied.h1_padding.val hh1_len_val).val[r]!
    rw [Array.from_val, hh1_eq, getElem!_pos _ r (by rw [hmb.shape.hh1_len]; exact hr)]
    exact hmb.h1_can _ (List.getElem_mem _)
  · intro u hu
    have htag : sourceByte aspis_core.r0.merkle.C1_TAG = 0x71 := by
      unfold sourceByte aspis_core.r0.merkle.C1_TAG; decide
    simpa [htag] using hc1_eq u hu
  · intro u hu
    have htag : sourceByte aspis_core.r0.merkle.C2_TAG = 0xf1 := by
      unfold sourceByte aspis_core.r0.merkle.C2_TAG; decide
    simpa [htag] using hc2_eq u hu
  · rw [hmsgs_val, List.length_replicate]
  · intro l hl i hi
    rw [hmsgs_val, getElem!_pos _ l (by rw [List.length_replicate]; exact hl), List.getElem_replicate]
    rw [Array.repeat_val, getElem!_pos _ i (by rw [List.length_replicate, h1024]; exact hi), List.getElem_replicate]

#print axioms stage14_success_to_stage5

end PTOP.R2L.Glue
