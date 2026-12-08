import PlatformWord
import R2LGlueStage5Aux
import R2LS57Stage5Exec

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open PTOP.R2L PTOP.R2L.S57 PTOP.R2L.Gm PTOP.R2L.Material PTOP.R2L.Stages
open PTOP.R2L.Model PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem getElem!_eq_getElem_any {α : Type} {I : Inhabited α} (l : List α) {i : Nat}
    (hi : i < l.length) :
    @getElem! (List α) Nat α (fun l i => i < l.length) List.instGetElem?NatLtLength I l i =
      l[i]'hi := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 2. Headline Theorem: `stage5_entry_relation_of_payment` -/

/-- **Complete Stage 5 Entry Relation & Model Alignment for a Compiled Payment**:
For every `(H, payment, compiled, store, sec)` with accepted streams `(ms, ds)`, constructs
`(ready, pad)` directly from the model prelude (`finiteReady`, `eraseEncoder`, `encoderC123`,
`padding23`) with **zero hypothesis about `ready` or `pad`**, and proves:
1. `PTOP.R2L.S57.Stage5EntryRelation` (including `h1_pad_matches`, `h1_pad_active_zero`,
   `h1_pad_inactive_sum_zero`, `c1_salts_eq`, `c2_salts_eq`, and `c1_payload_eq`);
2. Model alignment of `g_arr` (lane 27) and `d_arr` (lane 28) with `columnsAt23`;
3. Model alignment of `noised_c1'` (lanes 0..15) and `mask_only_c1` (lanes 16..25) with `columnsAt23`;
4. `Stage7To8Values` fields 1–5 (`reserved`). -/
theorem stage5_entry_relation_of_payment {E : Type} [Field E]
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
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
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : PTOP.R2L.C.GuardLibraryRows2)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (returned : I3.CompileReturn32 payment compiled)
    -- Model public/layout/pre data for this payment
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (hg_order : g.order = TracePhysP.coefficientChart)
    (hshape : TraceModelP.PublicShape modelPivot g)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10)
    (hpre : ∀ l : Fin 16, ∀ i : Fin 1024,
      pre ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) =
        (((compiled.semantic_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF))
    (index : Nat) (variant : R0P.Variant) (w : Witness)
    -- Attempt inputs and accepted streams
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (sec : Secrets) (hroot : nonzero sec.root) (ms ds : List Nat)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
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
      (stream H true (answer H df) 4096 initial).value = some ds) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let hctx := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let enc := encoderC123 modelPivot g MBase layout MWords MTower MRep pre index variant Native.domain
    let ready : Ready := finiteReady
      ⟨eraseEncoder enc w ⟨ms⟩ ds,
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)),
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)), ms, ds⟩
    let pad : Semantic.Padding :=
      padding23 modelPivot g MBase layout MWords MTower MRep (restrictReady21 ready)
    ∃ w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      Stage5EntryRelation payment compiled w14.noised_c1' w14.val1.mask_only_c1
        w14.d_arr w14.g_arr w14.h1_pad_arr w14.c1_salts w14.c2_salts
        w14.domain w14.messages0 ready pad ∧
      -- g_arr (lane 27) and d_arr (lane 28) model alignment for Stages 5–7
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi 27 (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi 28 (TracePhysP.physEquiv i)) ∧
      -- C1 base columns (lanes 0..25) model alignment
      (∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (c : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      -- Stage7To8Values fields 1–5
      w14.reserved.precommit_binding = sourceState ctx.binding ∧
      w14.reserved.mask_nonce = sourceState ctx.nonce ∧
      w14.reserved.reserved_context = hctx ∧
      w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
  intro pub pf bf ctx hctx enc ready pad
  have hms_len : ms.length = 21345 := stream_value_length H false _ 21345 initial ms hm
  have hms_lt : ∀ x ∈ ms, x < pM31 := stream_value_lt H false _ 21345 initial ms hm
  have hds_len : ds.length = 4096 := stream_value_length H true _ 4096 initial ds hd
  have hds_lt : ∀ x ∈ ds, x < pM31 := stream_value_lt H true _ 4096 initial ds hd
  -- Obtain Stage 1–4 emitted witness and its properties
  obtain ⟨w14, hst1, hnc_len, hnc_can, hnc_pos, hmo_len, hmo_can, hd_can, hg_can, hh1_can,
      hh1_actz, hh1_inact_sum, hc1_len, hc1_eq, hc2_len, hc2_eq, hdom_ok, hmsg_len, hmsg_zero,
      hbind_eq, hnonce_eq, hctx_eq, _, hsalt_eq⟩ :=
    stage14_success_to_stage5_clean st payment compiled platform guard2.toTryReserveContents reserve72
      hrange hpair sortTotal sortPerm dedupTotal dedupMem intoIter mt1 mt2 mt3 zRow
      halloc returned H attempt store ns sec hroot ms ds wrap32 hattempt_nonce hsalt_seed
      hderef hasref hsalt_asref hres_rust hm hd
  -- Step A: Recover MaskMaterialVals for w14.material via determinism of eval H
  obtain ⟨srcSeed, hsrc_new, _, hsrc_asref⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok attempt.field_mask_entropy
  obtain ⟨cellsV, active, mat, hcellsV, hactiveV, hmb, _, hvals_mat, h2_vals⟩ :=
    stage2_mask_success_21345_vals platform guard2.toTryReserveContents reserve72 hrange hpair
      sortTotal sortPerm dedupTotal dedupMem st H ctx sec.root hroot ms hm
      attempt store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  have hmat_res_eq : w14.reserved =
      { mask_nonce := attempt.mask_nonce
        precommit_binding := sourceState ctx.binding
        reserved_context := hctx
        leaf_salt_seed := attempt.leaf_salt_seed
        source_mask_seed := srcSeed } ∧
      w14.material = mat := by
    have hw2 := (w14.hreserve (fun out => .done (ok out))).2
    change (eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      hctx store (fun out => .done (ok out)))).2 = ok (.Ok (w14.reserved, w14.material), w14.store1) at hw2
    rw [h2_vals] at hw2
    have h1 := Result.ok_injective hw2
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h1
    exact ⟨h1.1.1.symm, h1.1.2.symm⟩
  -- Step B: Recover noised_c1', val1.mask_only_c1, val1.g, val1.h1_padding values
  have hclone_eq : w14.noised_c1 = compiled.semantic_c1 := by
    have hc := state_only_trace_foundation_clone_eq compiled.semantic_c1
    exact Result.ok_injective (w14.hclone.symm.trans hc)
  have happ_eq : apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 mat =
      ok (.Ok w14.val1, w14.noised_c1') := by
    rw [← hclone_eq, ← hmat_res_eq.2]; exact w14.happly
  obtain ⟨hunmasked, hmasked⟩ := apply_pool_v1_mask_material_vals platform guard2.toTryReserveContents reserve72
    hrange hpair mt1 mt2 mt3 payment compiled returned cellsV active mat hmb.shape
    w14.val1 w14.noised_c1' happ_eq
  obtain ⟨app0, noi0, happ0, _, _, hc1_bal_each, hmo_eq0, hg_eq0, hh1_eq0⟩ :=
    apply_pool_v1_mask_material_total platform guard2.toTryReserveContents reserve72 hrange hpair
      mt1 mt2 mt3 payment compiled returned cellsV active mat hmb.shape
  have happ_det : w14.val1 = app0 ∧ w14.noised_c1' = noi0 := by
    have h1 := Result.ok_injective (happ_eq.symm.trans happ0)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h1
    exact h1
  have hmo_eq : w14.val1.mask_only_c1 = mat.mask_only_c1 := by rw [happ_det.1]; exact hmo_eq0
  have hg_eq : w14.val1.g = mat.g := by rw [happ_det.1]; exact hg_eq0
  have hh1_eq : w14.val1.h1_padding = mat.h1_padding := by rw [happ_det.1]; exact hh1_eq0
  have h1024 : (1024#usize).val = 1024 := rfl
  let dummyCheck : prover.AttemptCheck Unit := ⟨fun _ _ => ok (true, ())⟩
  have hg_arr_val : w14.g_arr.val = mat.g.val := by
    have hlen_g : w14.val1.g.val.length = (1024#usize).val := by rw [hg_eq, hmb.shape.hg_len, h1024]
    have hfn := from_fn_closure3_eq st w14.val1.g hlen_g dummyCheck
    have heq := Result.ok_injective ((w14.hg_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val, hg_eq]
  have hh1_arr_val : w14.h1_pad_arr.val = mat.h1_padding.val := by
    have hlen_h1 : w14.val1.h1_padding.val.length = (1024#usize).val := by rw [hh1_eq, hmb.shape.hh1_len, h1024]
    have hfn := from_fn_closure4_eq st w14.val1.h1_padding hlen_h1 dummyCheck
    have heq := Result.ok_injective ((w14.hh1_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val, hh1_eq]
  -- Step C: Recover d_arr values for r ≠ 0 via zeroFactorDProgram_4096_vals
  have hmasks : pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
    dynamic_active_masks_match_pinned platform guard2.toTryReserveContents reserve72 sortTotal sortPerm dedupTotal dedupMem intoIter
  have hactive_masks_eq : w14.active_masks = aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS := by
    have h1 := Result.ok_injective (w14.hmasks.symm.trans hmasks); injection h1
  have hval_ctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context w14.reserved hctx = ok (.Ok ()) :=
    validate_pool_v1_context_timed w14.reserved (answer H pf) sec.nonce hctx_eq (hnonce_eq.trans rfl)
  let af := bindingFrame ctx
  let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx sec.root))
  obtain ⟨dseedZ, hdseed_new, hdseed_deref, _⟩ := zRow.new_ok (sourceState (answer H df))
  let exp0 : Profile21SourceExpander Hash :=
    { hash := H, seed := dseedZ, counter := 0#u64,
      block := Array.repeat 32#usize 0#u8, word := 8#usize }
  have hexp_new : Profile21SourceExpander.new oracleDigest H (sourceState (answer H df)) = ok exp0 := by
    unfold Profile21SourceExpander.new; rw [hdseed_new]; simp only [bind_ok]; rfl
  obtain ⟨sampled, hsampled_len, hsampled_can, hsampled_vals, h3_inner⟩ :=
    zeroFactorDProgram_4096_vals platform H ctx sec.root w14.reserved
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hval_ctx hbind_eq
      (by rw [hmat_res_eq.1]; exact hsrc_asref) exp0 hexp_new hdseed_deref ds hd
  have hbal_d : balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled = ok (.Ok w14.d_vec) := by
    have hw3 := (w14.hd_prog (fun out => .done (ok out))).2
    change (eval H (zeroFactorDWithDigestProgram H w14.reserved hctx (fun out => .done (ok out)))).2 =
      ok (.Ok w14.d_vec) at hw3
    unfold zeroFactorDWithDigestProgram at hw3
    rw [hmasks, result_program_ok] at hw3
    simp only [core.result.Result.map_err, result_program_ok] at hw3
    rw [h3_inner] at hw3
    exact hw3
  have hd_arr_val : w14.d_arr.val = w14.d_vec.val := by
    have hlen_d : w14.d_vec.val.length = (1024#usize).val := by
      have := congrArg UScalar.val w14.hd_len
      simpa [alloc.vec.Vec.len_val] using this
    have hfn := from_fn_closure2_eq st w14.d_vec hlen_d dummyCheck
    have heq := Result.ok_injective ((w14.hd_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val]
  have hd_vals_nz : ∀ r : Fin 1024, r.val ≠ 0 →
      (w14.d_arr.val[r.val]!).c0.a.val = ds[4 * r.val]! ∧
      (w14.d_arr.val[r.val]!).c0.b.val = ds[4 * r.val + 1]! ∧
      (w14.d_arr.val[r.val]!).c1.a.val = ds[4 * r.val + 2]! ∧
      (w14.d_arr.val[r.val]!).c1.b.val = ds[4 * r.val + 3]! := by
    intro r hr0
    have h1 := balanceZeroFactorD_preserves_nonzero platform sampled hsampled_len mt3 w14.d_vec hbal_d r.val r.isLt hr0
    rw [hd_arr_val, h1, hsampled_vals r.val r.isLt]
    have hlt0 : ds[4 * r.val]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt1 : ds[4 * r.val + 1]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt2 : ds[4 * r.val + 2]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt3 : ds[4 * r.val + 3]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hm31v : ∀ v, v < pM31 → (m31Of v).val = v := fun v hv => by
      unfold m31Of pM31 at *
      change (BitVec.ofNat 32 v).toNat = v
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hm31v _ hlt0, hm31v _ hlt1, hm31v _ hlt2, hm31v _ hlt3⟩
  -- Step D: Balance equalities for inactive sums
  have hd_sum0 : prover.inactive_sum_k (Array.to_slice w14.d_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hd_bal
  have hg_sum0 : prover.inactive_sum_k (Array.to_slice w14.g_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hg_bal
  have hh1_sum0 : prover.inactive_sum_k (Array.to_slice w14.h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hh1_bal
  -- Step E: Model alignment for H1 padding, g, d, mask_only_c1, noised_c1'
  have hpad_active : ∀ i : Fin 1024, pad.active i =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) :=
    model_pad_active_eq g hg layout hphys (restrictReady21 ready)
  have hpad_vals : ∀ i : Fin 1024, qm31ToQ4 w14.h1_pad_arr.val[i.val]! = pad.values i :=
    model_pad_values_eq platform g hg layout hphys (restrictReady21 ready) ms ds rfl rfl
      hms_len hms_lt hds_len hds_lt w14.h1_pad_arr hh1_can hh1_actz
      (fun j => by
        obtain ⟨hne0, hact_f, hcnt_j⟩ := emittedPaddingRow_props j
        have hact_r : active.val[(emittedPaddingRow j).val]! = false := by
          rw [hmb.shape.hmatch _ (emittedPaddingRow j).isLt]; exact hact_f
        have hk_eq : countInactiveFrom active 0#usize (emittedPaddingRow j).val 0 = j.val := by
          rw [countInactiveFrom_eq_range, ← List.range_eq_range', List.countP_eq_length_filter]
          have hcongr : (List.range (emittedPaddingRow j).val).filter (fun i => !active.val[i]! && decide (i ≠ (0#usize).val)) =
              (List.range (emittedPaddingRow j).val).filter (fun i => decide (i ≠ 0) && !maskBitAt i) := by
            apply List.filter_congr
            intro i hi
            have hilt : i < 1024 := lt_trans (List.mem_range.mp hi) (emittedPaddingRow j).isLt
            rw [hmb.shape.hmatch i hilt, Bool.and_comm]; rfl
          exact (congrArg List.length hcongr).trans hcnt_j
        have hv := hvals_mat.h1_pad_val (emittedPaddingRow j).val (emittedPaddingRow j).isLt hne0 hact_r
        dsimp only at hv
        rw [hk_eq] at hv
        change (w14.h1_pad_arr.val[(emittedPaddingRow j).val]!).c0.a.val = _ ∧ _
        rw [hh1_arr_val, hv]
        have hlt0 : ms[18109 + 4 * j.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt1 : ms[18109 + 4 * j.val + 1]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt2 : ms[18109 + 4 * j.val + 2]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt3 : ms[18109 + 4 * j.val + 3]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact ⟨m31Of_val_lt hlt0, m31Of_val_lt hlt1, m31Of_val_lt hlt2, m31Of_val_lt hlt3⟩)
      hh1_sum0
  have hg_model : ∀ lambda chi (i : Fin 1024),
      MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lambda chi 27 (TracePhysP.physEquiv i) := fun lambda chi =>
    model_g_col_eq platform g hg layout hphys pre index variant (restrictReady21 ready) ms ds
      rfl rfl hms_len hms_lt hds_len hds_lt w14.g_arr hg_can
      (fun r hr0 => by
        rw [hg_arr_val, hvals_mat.g_val r.val r.isLt hr0]
        have hlt0 : ms[14013 + 4 * r.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt1 : ms[14013 + 4 * r.val + 1]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt2 : ms[14013 + 4 * r.val + 2]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt3 : ms[14013 + 4 * r.val + 3]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact ⟨m31Of_val_lt hlt0, m31Of_val_lt hlt1, m31Of_val_lt hlt2, m31Of_val_lt hlt3⟩)
      hg_sum0 lambda chi
  have hd_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi 28 (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_d_col_eq platform g hg layout hphys pre index variant r21 ms ds
      hmr hdr hms_len hms_lt hds_len hds_lt w14.d_arr hd_can hd_vals_nz hd_sum0 lambda chi
  have hmo_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (c : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_mask_only_col_eq platform g hg layout hphys pre index variant r21 ms ds
      hmr hdr hms_len hms_lt hds_len hds_lt w14.val1.mask_only_c1 hmo_len hmo_can
      (fun c r hr0 => by
        rw [hmo_eq, Array.getElem!_Nat_eq, hvals_mat.mask_only_val c.val c.isLt r.val r.isLt hr0]
        have hlt : ms[3773 + 1024 * c.val + r.val]! < pM31 :=
          hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact m31Of_val_lt hlt)
      (fun c hc => by rw [hmo_eq, Array.getElem!_Nat_eq]; exact hmb.mo_bal c hc)
      lambda chi
  have hnc_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_noised_c1_col_eq platform g hg layout hphys hshape compiled pre hpre index variant
      r21 ms ds hmr hdr hms_len hms_lt hds_len hds_lt w14.noised_c1' hnc_len hnc_can
      hunmasked
      (fun j hj => by
        have h1 := hmasked j hj
        rw [hvals_mat.c1_val j.val j.isLt] at h1
        have hlt : ms[j.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        unfold PVQM31.absM31 at h1 ⊢
        rw [m31Of_val_lt hlt] at h1
        exact h1)
      (fun l hl => by rw [happ_det.2]; exact hc1_bal_each l hl)
      lambda chi
  -- Step F: DomainValuesOk, real Stage 5 C1 encoder existence, & unconditional `emittedC1FibreBytes`
  have hdom_vals : DomainValuesOk w14.domain :=
    domain_new_values_ok platform hrev contents_exact w14.domain w14.hdom
  have hc1_pay_cond :
      ∀ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
        (first : Array host_semantic.Column 27#usize)
        (s1 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (lanes : alloc.vec.Vec Usize)
        (words : alloc.vec.Vec host_commitment.Word)
        (msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)),
        core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
          (w14.noised_c1', w14.val1.mask_only_c1) = ok c1 →
        host_semantic.first_columns c1 w14.d_arr = ok first →
        prover.write_c1_columns (alloc.vec.Vec.deref_mut w14.messages0).1 first = ok s1 →
        host_commitment.commitment_lanes .C1 = ok (.Ok lanes) →
        host_commitment.encode_lanes w14.domain
          (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut w14.messages0).2 s1)) .S2
          (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
          (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) =
          ok (.Ok (), words, msgOut) →
        ∀ u, u < 2 ^ 18 →
          PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u =
            ready.payload u := by
    intro c1 first s1 lanes words msgOut hc1 hfirst hwrite hlanes henc u hu
    let r21_enc : Ready21 := ⟨fun _ => [], ms, ds⟩
    have hpay := c1_payload_eq_of_model_cols oracleDigest
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
      platform contents_exact htry_arr g hg_order layout pre index variant r21_enc
      w14.domain hdom_vals w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.messages0
      hmsg_len
      (fun l hl => by simpa [Array.getElem!_Nat_eq] using hnc_len l hl)
      (fun l hl r hr => by simpa [Array.getElem!_Nat_eq] using hnc_can l hl r hr)
      (fun l r => by
        rw [← natCast_m31_eq_embed_absM31]
        have h1 := hnc_model_all r21_enc rfl rfl 0 0 l r
        rw [Array.getElem!_Nat_eq] at h1
        exact h1)
      (fun c hc => by simpa [Array.getElem!_Nat_eq] using hmo_len c hc)
      (fun c hc r hr => by simpa [Array.getElem!_Nat_eq] using hmo_can c hc r hr)
      (fun c r => by
        rw [← natCast_m31_eq_embed_absM31]
        have h1 := hmo_model_all r21_enc rfl rfl 0 0 c r
        rw [Array.getElem!_Nat_eq] at h1
        exact h1)
      (fun r hr => ⟨⟨(hd_can r hr).1, (hd_can r hr).2.1⟩, ⟨(hd_can r hr).2.2.1, (hd_can r hr).2.2.2⟩⟩)
      (fun r => by
        rw [← mrep_qm31ToQ4_eq_absQM31 _ (hd_can r.val r.isLt)]
        exact hd_model_all r21_enc rfl rfl 0 0 r)
      c1 first s1 lanes words msgOut hc1 hfirst hwrite hlanes henc u hu
    exact hpay
  have hc1_pay : ∀ u, u < 2 ^ 18 →
      emittedC1FibreBytes w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.domain w14.messages0 u =
        ready.payload u := by
    obtain ⟨c1, hc1_from⟩ :=
      build_with_material_from_fn_total platform w14.noised_c1' w14.val1.mask_only_c1
    have h015 := I3.c1_from_fn_lanes23 oracleDigest realBackendCommitments
      w14.noised_c1' w14.val1.mask_only_c1 c1 hc1_from
    have h1625 := c1_from_fn_mask_only oracleDigest realBackendCommitments
      w14.noised_c1' w14.val1.mask_only_c1 c1 hc1_from
    have hc1_len' : ∀ i, i < 26 → (c1.val[i]!).val.length = 1024 := by
      intro i hi
      rw [← Array.getElem!_Nat_eq]
      by_cases hlt : i < 16
      · rw [h015 i hlt]; exact hnc_len i hlt
      · have hj : i - 16 < 10 := by omega
        have hi_eq : 16 + (i - 16) = i := by omega
        have hm := h1625 (i - 16) hj
        rw [hi_eq] at hm
        rw [hm]; exact hmo_len (i - 16) hj
    have hc1_canon' : ∀ i, i < 26 → ∀ r, r < 1024 → ((c1.val[i]!).val[r]!).val < 2147483647 := by
      intro i hi r hr
      have hlen_i : (c1.val[i]!).val.length = 1024 := hc1_len' i hi
      have h1 : PVQM31.CanonM31 (c1[i]!).val[r]! := by
        by_cases hlt : i < 16
        · rw [h015 i hlt]; exact hnc_can i hlt r hr
        · have hj : i - 16 < 10 := by omega
          have hi_eq : 16 + (i - 16) = i := by omega
          have hm := h1625 (i - 16) hj
          rw [hi_eq] at hm
          rw [hm]; exact hmo_can (i - 16) hj r hr
      simpa [Array.getElem!_Nat_eq, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P] using h1
    obtain ⟨first, hfirst_ok, hfirst_base, hfirst_ext⟩ :=
      PTOP.R2L.S57.first_columns_eq platform c1 w14.d_arr hc1_len'
    let dm0 := alloc.vec.Vec.deref_mut w14.messages0
    have hdm0_len : dm0.1.val.length = 29 := by
      simp only [dm0, alloc.vec.Vec.deref_mut]; exact hmsg_len
    obtain ⟨s1, hs1_ok, hs1_len, hs1_base, _, _, hs1_28⟩ :=
      write_c1_columns_total platform dm0.1 hdm0_len first w14.d_arr
        (fun i hi => by
          obtain ⟨a, ha_eq, ha_val⟩ := hfirst_base i hi
          refine ⟨a, ha_eq, fun r hr => ?_⟩
          have ha_len : a.val.length = 1024 := by
            have h1024 : (1024#usize).val = 1024 := rfl
            simpa [h1024] using a.property
          have hlt_a : r < a.val.length := by omega
          have hlt_c : r < (c1.val[i]!).val.length := by rw [hc1_len' i hi]; exact hr
          rw [getElem!_eq_getElem_any a.val hlt_a]
          have h1 := hc1_canon' i hi r hr
          rw [getElem!_eq_getElem_any (c1.val[i]!).val hlt_c] at h1
          have ha_el : a.val[r]'hlt_a = (c1.val[i]!).val[r]'hlt_c := by simp [ha_val]
          rw [ha_el]; exact h1)
        hfirst_ext
        (fun r hr => by
          have hd_len : w14.d_arr.val.length = 1024 := by
            have h1024 : (1024#usize).val = 1024 := rfl
            simpa [h1024] using w14.d_arr.property
          have hlt_d : r < w14.d_arr.val.length := by omega
          rw [getElem!_eq_getElem_any w14.d_arr.val hlt_d]
          have h := hd_can r hr
          rw [getElem!_eq_getElem_any w14.d_arr.val hlt_d] at h
          rcases h with ⟨h1, h2, h3, h4⟩
          exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    let v1 := dm0.2 s1
    have hv1_val : v1.val = s1.val := rfl
    have hdv1 : (alloc.vec.Vec.deref v1).val = s1.val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val]
    have hv1_len : (alloc.vec.Vec.deref v1).val.length = 29 := by
      rw [hdv1]; exact hs1_len
    obtain ⟨lanes1, hlanes1_ok, hlanes1_val⟩ := commitment_lanes_c1_ok guard2 hAlloc57
    have hlanes1_dlen : (alloc.vec.Vec.deref lanes1).val.length = 27 := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]; rfl
    have hlanes1_lt : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
        (alloc.vec.Vec.deref lanes1).val[j]!.val < 29 := by
      intro j hj
      have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
        simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
      rw [hv] at hj ⊢
      simp only [c1Lanes, List.length_cons, List.length_nil] at hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
      | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
        rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
      | n + 27 => omega
    have hclean1 : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
        let l := ((alloc.vec.Vec.deref lanes1).val[j]!).val
        let arr := (alloc.vec.Vec.deref v1).val[l]!
        (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
        (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
      intro j hj
      have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
        simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
      dsimp only
      rw [hv, hdv1]
      constructor
      · intro hl26 r hr
        have hlt26 : (c1Lanes[j]!).val < 26 := hl26
        obtain ⟨a, ha_eq, _⟩ := hfirst_base (c1Lanes[j]!).val hlt26
        rw [hs1_base (c1Lanes[j]!).val hlt26 a ha_eq, wideLaneOfM31_getElem! a hr]
        simp [BaseWideClean, wideExactOfM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
      · intro hge26 r hr
        have hl28 : (c1Lanes[j]!).val = 28 := by
          rw [hlanes1_dlen] at hj
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
          | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
            exfalso; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits] at hge26
          | 26 => rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
          | n + 27 => omega
        rw [hl28, hs1_28, wideLaneOfQM31_getElem! w14.d_arr hr]
        simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    obtain ⟨words1, saved1, henc1_ok, _, _, _⟩ :=
      encode_lanes_total guard2 hAlloc57 w14.domain hdom_ok hdom_vals.xy_len
        (alloc.vec.Vec.deref v1) hv1_len (alloc.vec.Vec.deref lanes1) (by omega) hlanes1_lt hclean1
        (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
    intro u hu
    have hres : emittedC1FibreResult w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u =
        ok (PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words1)
          (alloc.vec.Vec.deref lanes1) u) := by
      unfold emittedC1FibreResult
      rw [hc1_from]
      simp only [bind_tc_eq, bind_ok]
      rw [hfirst_ok]
      simp only [bind_tc_eq, bind_ok]
      change (do
        let s1' ← prover.write_c1_columns dm0.1 first
        let rlanes ← host_commitment.commitment_lanes .C1
        match rlanes with
        | .Err _ => fail .panic
        | .Ok lanes =>
          let r ← host_commitment.encode_lanes w14.domain
            (alloc.vec.Vec.deref (dm0.2 s1')) .S2
            (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
            (alloc.vec.Vec.new WideLane)
          match r.1 with
          | .Err _ => fail .panic
          | .Ok () => ok (PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref r.2.1) (alloc.vec.Vec.deref lanes) u)) = _
      rw [hs1_ok]
      simp only [bind_tc_eq, bind_ok]
      rw [hlanes1_ok]
      simp only [bind_tc_eq, bind_ok]
      rw [henc1_ok]
      simp only [bind_tc_eq, bind_ok]
    have hex : ∃ bs, emittedC1FibreResult w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u = ok bs := ⟨_, hres⟩
    have hval : emittedC1FibreBytes w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u =
        PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words1)
          (alloc.vec.Vec.deref lanes1) u := by
      unfold emittedC1FibreBytes
      dsimp only
      simp only [hex, ↓reduceDIte]
      have hch := hres.symm.trans (Classical.choose_spec hex)
      exact (Result.ok.injEq.mp hch).symm
    rw [hval]
    exact hc1_pay_cond c1 first s1 lanes1 words1 saved1
      hc1_from hfirst_ok hs1_ok hlanes1_ok henc1_ok u hu
  -- Step G: Assemble Stage5EntryRelation with ZERO hypothesis on ready or pad
  refine ⟨w14, hst1, ?_, hg_model, hd_model_all (restrictReady21 ready) rfl rfl,
    hnc_model_all (restrictReady21 ready) rfl rfl,
    hmo_model_all (restrictReady21 ready) rfl rfl,
    hbind_eq, hnonce_eq, hctx_eq, hsalt_eq⟩
  exact stage5_entry_relation_of_stage14 w14 ready pad
    hnc_len hnc_can hnc_pos hmo_len hmo_can hd_can hg_can hh1_can hh1_actz hh1_inact_sum
    hc1_len hc1_eq hc2_len hc2_eq hdom_ok hmsg_len hmsg_zero
    (fun u hu => finiteSalts_lookup _ (2 ^ 18) u hu)
    (fun u hu => finiteSalts_lookup _ (2 ^ 18) u hu)
    hpad_active hpad_vals hc1_pay

end PTOP.R2L.Glue
