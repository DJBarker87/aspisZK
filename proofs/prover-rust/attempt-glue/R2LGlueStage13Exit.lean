import R2LGlueStage12Target
import R2LGlueApplyTotal
import R2LGlueStage3Eq
import R2LGlueBalanceD
import R2LGlueStage4SaltsVal
import R2LGluePureHelpers14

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

/-!
# Stage 1–3 `d`-Exhaustion Target (`stage13_exit_d_exhausted_target`)

Discharges `validate_pool_v1_context` on the timed context and proves `AttemptOutcomeTarget`
on the Stage 3 `d`-exhaustion branch (`reserve = some ns`, `stream 21345 = some ms`,
`stream 4096 = none`) for arbitrary `(chk, dec)`.
-/

/-- `Zeroizing<[u8; 32]>` standard-library contract (`new`, `deref`, `as_ref`, `zeroize`),
adopted `zeroize::Zeroizing` row. -/
structure ZeroizingArray32Row : Prop where
  new_ok : ∀ a : Array U8 32#usize,
    ∃ z : zeroize.Zeroizing (Array U8 32#usize),
      zeroize.Zeroizing.new
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a = ok z ∧
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok a ∧
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok (Array.to_slice a)
  zeroize_ok : ∀ z : zeroize.Zeroizing (Array U8 32#usize),
    ∃ z0, zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z = ok z0

/-- Pure properties of a Stage-2-built `StateOnlyMaskMaterial` (length, canonicality, and
inactive-sum zero on `mask_only_c1`, `g`, `h1_padding`). -/
structure GlueMaterialBuilt
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize)
    (mat : StateOnlyMaskMaterial) : Prop where
  shape : GlueMaterialShape cellsV active mat
  mo_can : ∀ i < 10, ∀ x ∈ (mat.mask_only_c1.val[i]!).val, CanonM31 x
  mo_bal : ∀ i < 10, prover.inactive_sum_m31 (alloc.vec.Vec.deref (mat.mask_only_c1.val[i]!))
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO
  g_can : ∀ x ∈ mat.g.val, CanonQM31 x
  g_bal : prover.inactive_sum_k (alloc.vec.Vec.deref mat.g)
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO
  h1_can : ∀ x ∈ mat.h1_padding.val, CanonQM31 x
  h1_bal : prover.inactive_sum_k (alloc.vec.Vec.deref mat.h1_padding)
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO

private theorem list_allM_zip_self (l : List U8) :
    List.allM (fun x : U8 × U8 => (ok (decide (x.1.val = x.2.val)) : Result Bool)) (l.zip l) = ok true := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [List.zip_cons_cons, List.allM, bind_tc_eq, bind_ok, ih]

/-- `validate_pool_v1_context` succeeds on any `reserved` whose `reserved_context` and `mask_nonce`
match `timedSourceContext (sourceState digest) (sourceState nonce)`. -/
theorem validate_pool_v1_context_timed
    (reserved : ReservedStateOnlyAttemptSecrets) (digest nonce : State)
    (hctx : reserved.reserved_context = timedSourceContext (sourceState digest) (sourceState nonce))
    (hnonce : reserved.mask_nonce = sourceState nonce) :
    ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState digest) (sourceState nonce)) = ok (.Ok ()) := by
  unfold ReservedStateOnlyAttemptSecrets.validate_pool_v1_context
  rw [hctx, hnonce]
  have heq_ctx : core.cmp.PartialEq.ne.trait_default
      StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
      (timedSourceContext (sourceState digest) (sourceState nonce))
      (timedSourceContext (sourceState digest) (sourceState nonce)) = ok false := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
      StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext
      StateOnlyHidingContext.Insts.CoreCmpPartialEqStateOnlyHidingContext.eq
    simp [timedSourceContext, core.array.equality.PartialEqArray.eq,
      byte_array_eq, bind_tc_eq, bind_ok, list_allM_zip_self]
  have heq_nonce : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      (sourceState nonce) (sourceState nonce) = ok false := by
    simp [core.array.equality.PartialEqArray.ne, byte_array_eq]
  have hleg : ¬ (PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1 =
      PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT) := by
    unfold PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
      PINNED_POOL_V1_PAYMENT_RELATION_FREE_MASK_FINGERPRINT
    decide
  rw [heq_ctx]
  simp only [timedSourceContext, hleg, ↓reduceIte, bind_tc_eq, bind_ok, Bool.false_eq_true]
  rw [heq_nonce]
  simp only [bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte, decide_true]

theorem cps_bind_of_eval_eq' {Out : Type} (H : Hash)
    (P : ∀ {B : Type}, (Out → Program Bytes State (Result B)) → Program Bytes State (Result B))
    (hlaw : CpsBindLaw H P) (r : List (Bytes × State)) (v : Out)
    (heq : eval H (P (fun out => .done (ok out))) = (r, ok v)) :
    ∀ (A : Type) (k : Out → Program Bytes State (Result A)),
      (eval H (P k)).1 = r ++ (eval H (k v)).1 ∧
      (eval H (P k)).2 = (eval H (k v)).2 := by
  intro A k
  have hl := hlaw.law k
  dsimp only at hl
  have hex : ∃ out, (eval H (P (fun out => .done (ok out)))).2 = ok out :=
    ⟨v, congrArg Prod.snd heq⟩
  rw [dif_pos hex] at hl
  have hch : Classical.choose hex = v :=
    Result.ok_injective ((Classical.choose_spec hex).symm.trans (congrArg Prod.snd heq))
  rw [hch, congrArg Prod.fst heq] at hl
  exact hl

/-- Stage 1–3 `d`-exhaustion branch of `AttemptOutcomeTarget`, for arbitrary `(chk, dec)`.
Discharges Stage 1–2 reservation/masks, `StateOnlyTraceFoundation.clone`,
`apply_pool_v1_pair_forest_mask_material_v1` (#1), `copy_active_row_masks_v1` (#2), and
`zeroFactorDWithDigestProgram` exhaustion (#3a). -/
theorem stage13_exit_d_exhausted_target {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (chk : prover.AttemptCheck Unit)
    (dec : PublicChallenges7 → Bool)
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
    (returned : I3.CompileReturn32 payment compiled)
    (available : Fin 8 → Fin 16 → Bool)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (payload : Nat → Publication → AttemptValue) (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8) (sec : Secrets) (ms : List Nat)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : (s.data k.val).available = available k)
    (hsec : getSecrets (coinsOf50 pc k) (available k) = .ok sec)
    (hattempt_nonce : (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      (secret pc k.val).field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hres_model : reserve (answer H (ExtraFrame.statement
      (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)) sec.nonce store = some ns)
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
    (hmat_shape : ∀ mat cellsV active,
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV) →
      pool_v1_pair_forest_copy_active_rows = ok (.Ok active) →
      (let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let pf := ExtraFrame.statement pub.pubBytes
       let digest := answer H pf
       let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
       let binding := answer H bf
       let hctx := timedSourceContext (sourceState digest) (sourceState sec.nonce)
       ∃ reserved, (eval H (reserveAndBuildMaterialProgram st H (secret pc k.val) (sourceState binding)
         hctx store (fun out => .done (ok out)))).2 = ok (.Ok (reserved, mat), ns)) →
      GlueMaterialShape cellsV active mat)
    (hd_none :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = none) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
      (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
      attemptEncoding payload fatal k.val
        (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2 := by
  rw [emitted_timed_attempt_eq_eval st chk payment compiled platform returned
    H (secret pc k.val) sec.nonce hattempt_nonce store]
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
  have hroot : nonzero sec.root := (getSecrets_ok_props (coinsOf50 pc k) (available k) sec hsec).1
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
  let binding := answer H bf
  let ctx : Context := ⟨digest, binding, sec.nonce⟩
  let hctx := timedSourceContext (sourceState digest) (sourceState sec.nonce)
  obtain ⟨srcSeed, hsrc_new, _, hsrc_asref⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok (secret pc k.val).field_mask_entropy
  obtain ⟨mat, h2⟩ := stage2_mask_success_21345_eq platform hcells_ex hactive_ex st H ctx sec.root hroot
    ms hm (secret pc k.val) store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  let reserved : ReservedStateOnlyAttemptSecrets :=
    { mask_nonce := (secret pc k.val).mask_nonce
      precommit_binding := sourceState binding
      reserved_context := hctx
      leaf_salt_seed := (secret pc k.val).leaf_salt_seed
      source_mask_seed := srcSeed }
  have hshape : GlueMaterialShape cellsV active mat :=
    hmat_shape mat cellsV active hcellsV hactiveV ⟨reserved, congrArg Prod.snd h2⟩
  obtain ⟨applied, noised, happ, _, _, _, _, _, _⟩ :=
    apply_pool_v1_mask_material_total platform contents reserve72 hrange hpair
      mt1 mt2 mt3 payment compiled returned cellsV active mat hshape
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
  have h3_inner := (zeroFactorDProgram_4096_eq platform H ctx sec.root reserved
    aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hval_ctx rfl hsrc_asref exp0 hexp_new hdseed_deref).1 hd_none
  have h3_eval : eval H (zeroFactorDWithDigestProgram H reserved hctx (fun out => .done (ok out))) =
      (reads H ([af, df] ++ (stream H true (answer H df) 4096 initial).trace),
       ok (.Err .MaskSampleExhausted)) := by
    unfold zeroFactorDWithDigestProgram
    rw [hmasks, result_program_ok]
    simp only [core.result.Result.map_err, result_program_ok]
    exact h3_inner
  have h2_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => reserveAndBuildMaterialProgram st H (secret pc k.val) (sourceState binding) hctx store cont)
    (reserve_and_build_material_bind_law H st H (secret pc k.val) (sourceState binding) hctx store)
    _ (.Ok (reserved, mat), ns) h2
  have h3_cps := cps_bind_of_eval_eq' H
    (fun {B} cont => zeroFactorDWithDigestProgram H reserved hctx cont)
    (zero_factor_d_with_digest_bind_law H H reserved hctx)
    _ (.Err .MaskSampleExhausted) h3_eval
  have hem : (eval H (compiledSingleAttemptProgram st chk payment compiled H
      (secret pc k.val) sec.nonce store () (fun out => .done (ok out)))).2 =
      ok (.Err verifier.Error.Rejected, ns, ()) := by
    rw [(compiled_attempt_stage1_reduce st chk payment compiled H (secret pc k.val) sec.nonce store ()
      (fun out => .done (ok out))).2]
    unfold proveMaskedWithAttemptProgram
    rw [(h2_cps _ _).2]
    simp only [core.result.Result.map_err, result_program_ok, hclone, happ, hmasks]
    rw [(h3_cps _ _).2]
    simp only [P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError.call_once,
      prover.mask_error, StateOnlyMaskBuildError.Insts.CoreCmpPartialEqStateOnlyMaskBuildError.eq,
      decide_true, ↓reduceIte, bind_tc_eq, bind_ok, result_program_ok, eval]
  let s' := { s with publicCheck := dec }
  have hsec' : getSecrets (modelAttemptData (withCoins50 s' pc) k.val store).coins
      (modelAttemptData (withCoins50 s' pc) k.val store).available = .ok sec := by
    simp [modelAttemptData, attemptData7, backbone21, withCoins50, s', k.isLt, havail, hsec]
  have hres' : reserve (answer H (ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes))
      sec.nonce store = some ns := by
    change reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns
    rw [hpub]; exact hres_model
  have hm' :
      let pf' := ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes
      let bf' := ExtraFrame.precommit (withCoins50 s' pc).publicInput.pubBytes (withCoins50 s' pc).variant
        (answer H pf') sec.nonce
      let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
      (stream H false (answer H (maskFrame ctx' sec.root)) 21345 initial).value = some ms := by
    dsimp only
    change (stream H false (answer H (maskFrame ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
      answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
      sec.nonce⟩ sec.root)) 21345 initial).value = some ms
    rw [hpub, hvar]; exact hm
  have hd' :
      let pf' := ExtraFrame.statement (withCoins50 s' pc).publicInput.pubBytes
      let bf' := ExtraFrame.precommit (withCoins50 s' pc).publicInput.pubBytes (withCoins50 s' pc).variant
        (answer H pf') sec.nonce
      let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
      let sf' := sourceFrame ctx' sec.root
      let af' := bindingFrame ctx'
      let df' := ExtraFrame.dSeed (answer H af') (answer H sf')
      (stream H true (answer H df') 4096 initial).value = none := by
    dsimp only
    change (stream H true (answer H (ExtraFrame.dSeed
      (answer H (bindingFrame ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
        answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
          (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
        sec.nonce⟩))
      (answer H (sourceFrame ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
        answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
          (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
        sec.nonce⟩ sec.root)))) 4096 initial).value = none
    rw [hpub, hvar]; exact hd_none
  have hmod := attemptCode21_exit_d_exhausted (withCoins50 s' pc) H store ns k.val sec ms hsec' hres' hm' hd'
  rw [hem, hmod.2]
  rfl

#print axioms validate_pool_v1_context_timed
#print axioms stage13_exit_d_exhausted_target

end PTOP.R2L.Glue
