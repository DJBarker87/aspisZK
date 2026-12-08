import R2LGlueStage14Clean
import R2LS8Payload
import R2LS8Outcome
import QuickPin3RecordBridge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Model PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.S57 PTOP.R2L.S8

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩

/-!
# Clean `AttemptOutcomeTarget` Assembly (Zero `hmat_built`, Zero `hd_sampled_canon`)
  for Arbitrary `(chk, dec)` and QUICK (`nonDegenerateCheckInst`, `realModelNonDegenerateCheck`)

Directly targets `PTOP.R2L.Asm2.AttemptOutcomeTarget` on the emitted function
`prover.prove_masked_attempt_timed_with_digest` for ONE payment `(payment, compiled)` with
`s : CallInputs21 C D` built from THAT SAME payment (`s.publicInput = Compile.sourcePublic
(I3.publicOf32 payment compiled)`), instantiated with concrete attempt-independent
`PTOP.R2L.S8.compactPayloadFn`:

- Discharges `reserve = none` (`reservation`), `stream 21345 = none` (`maskExhausted`), and
  `stream 4096 = none` (`dExhausted`) with ZERO `hmat_built` and ZERO `hd_sampled_canon`.
- On `stream 4096 = some ds`: constructs `w14 : Stage1To4SuccessWitness` unconditionally via
  `stage14_success_to_stage5_clean` (discharging all 14/14 Stage 1–4 exits), supplying ALL
  emitted-side fields of `PTOP.R2L.S57.Stage5EntryRelation` (including `h1_pad_active_zero` and
  `h1_pad_inactive_sum_zero` on `COPY_ACTIVE_ROW_MASKS`) AND ALL 5 fields of
  `PTOP.R2L.S8.Stage7To8Values` assigned to `gm-r2lb4`.
- Instantiates the QUICK target (`nonDegenerateCheckInst`, `ManySpend.Quick.realModelNonDegenerateCheck`).
-/

/-- Generic `AttemptOutcomeTarget` reduction through Stages 1–4 with concrete `compactPayloadFn`,
ZERO `hmat_built`, and ZERO `hd_sampled_canon`, for arbitrary `(chk, dec)`. -/
theorem attempt_outcome_target_r8_generic {C D : Type}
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
    (halloc : Stage4AllocSuccess)
    (returned : I3.CompileReturn32 payment compiled)
    (available : Fin 8 → Fin 16 → Bool)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (fatal : Terminal21 → verifier.Error)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hattempt_nonce : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hsalt_seed : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      (secret pc k.val).leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hasref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hfatal_res : prover.mask_error .ReusedMaskNonce = ok (fatal .reservation))
    (hpost4 : ∀ (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8) (sec : Secrets)
      (ms ds : List Nat),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let hctx := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      reserve (answer H pf) sec.nonce store = some ns →
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms →
      (stream H true (answer H df) 4096 initial).value = some ds →
      ∀ w14 : Stage1To4SuccessWitness st payment compiled H (secret pc k.val) sec.nonce store,
        w14.store1 = ns →
        -- Stage5EntryRelation emitted-side fields
        (∀ i, i < 16 → (w14.noised_c1'.c1[i]!).val.length = 1024) →
        (∀ i, i < 16 → ∀ r, r < 1024 → CanonM31 (w14.noised_c1'.c1[i]!).val[r]!) →
        I3.MaskFramePoseidon25 w14.noised_c1' compiled →
        (∀ i, i < 10 → (w14.val1.mask_only_c1[i]!).val.length = 1024) →
        (∀ i, i < 10 → ∀ r, r < 1024 → CanonM31 (w14.val1.mask_only_c1[i]!).val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.d_arr.val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.g_arr.val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]!) →
        (∀ i : Fin 1024,
          Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
          w14.h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO) →
        Semantic.sum ((List.finRange 1024).filterMap (fun i =>
          if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
          then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!))) = Semantic.zero →
        w14.c1_salts.val.length = 2 ^ 18 →
        (∀ u, u < 2 ^ 18 → w14.c1_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0x71 u))) →
        w14.c2_salts.val.length = 2 ^ 18 →
        (∀ u, u < 2 ^ 18 → w14.c2_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0xf1 u))) →
        PTOP.R2L.X8.DomainLevelsOk w14.domain →
        w14.messages0.val.length = 29 →
        (∀ l, l < 29 → ∀ i, i < 1024 →
          (w14.messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO) →
        -- Stage7To8Values fields 1–5 (gm-r2lb4)
        w14.reserved.precommit_binding = sourceState ctx.binding →
        w14.reserved.mask_nonce = sourceState ctx.nonce →
        w14.reserved.reserved_context = hctx →
        hctx = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce) →
        w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) →
        prover.prove_masked_attempt_timed_with_digest oracleDigest st chk
          (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
          attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
            (eval H (attemptCode21 (withCoins50 { s with publicCheck := dec } pc) k.val store)).2) :
    AttemptOutcomeTarget s st chk dec (I3.publicOf32 payment compiled) compiled
      available secret PTOP.R2L.S8.compactPayloadFn fatal := by
  intro pc H store k sec hsec
  let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let pf := ExtraFrame.statement pub.pubBytes
  let digest := answer H pf
  let bf := ExtraFrame.precommit pub.pubBytes 2 digest sec.nonce
  let ctx : Context := ⟨digest, answer H bf, sec.nonce⟩
  cases hres : reserve digest sec.nonce store with
  | none =>
    have hres_rust : st.reserve store (sourceState digest) (sourceState sec.nonce) = ok (false, store) := by
      have h := hres_agree store digest sec.nonce
      rw [hres] at h; exact h
    exact stage12_exit_reservation_target s st chk dec payment compiled platform
      returned available secret PTOP.R2L.S8.compactPayloadFn fatal pc H store k sec hpub hvar (havail k) hsec
      (hattempt_nonce pc k sec hsec) (hderef pc k sec hsec) hres hres_rust hfatal_res
  | some ns =>
    have hres_rust : st.reserve store (sourceState digest) (sourceState sec.nonce) = ok (true, ns) := by
      have h := hres_agree store digest sec.nonce
      rw [hres] at h; exact h
    cases hm : (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value with
    | none =>
      exact stage12_exit_mask_exhausted_target s st chk dec payment compiled platform
        contents reserve72 hrange hpair sortTotal sortPerm dedupTotal dedupMem
        returned available secret PTOP.R2L.S8.compactPayloadFn fatal pc H store ns k sec hpub hvar (havail k) hsec
        (hattempt_nonce pc k sec hsec) (hderef pc k sec hsec) hres hres_rust hm
    | some ms =>
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      cases hd : (stream H true (answer H df) 4096 initial).value with
      | none =>
        exact stage13_exit_d_exhausted_target_clean s st chk dec payment compiled platform
          contents reserve72 hrange hpair sortTotal sortPerm dedupTotal dedupMem intoIter
          mt1 mt2 mt3 zRow returned available secret PTOP.R2L.S8.compactPayloadFn fatal pc H store ns k sec ms
          hpub hvar (havail k) hsec (hattempt_nonce pc k sec hsec) (hderef pc k sec hsec)
          (hasref pc k sec hsec) hres hres_rust hm hd
      | some ds =>
        have hroot : nonzero sec.root := (getSecrets_ok_props (coinsOf50 pc k) (available k) sec hsec).1
        obtain ⟨w14, hst1, hnc_len, hnc_can, hnc_pos, hmo_len, hmo_can, hd_can, hg_can, hh1_can,
            hh1_actz, hh1_inact_sum, hc1_len, hc1_eq, hc2_len, hc2_eq, hdom_ok, hmsg_len, hmsg_zero,
            hbind_eq, hnonce_eq, hrctx_eq, hctx_eq, hsalt_eq⟩ :=
          stage14_success_to_stage5_clean st payment compiled platform contents reserve72 hrange hpair
            sortTotal sortPerm dedupTotal dedupMem intoIter mt1 mt2 mt3 zRow halloc returned
            H (secret pc k.val) store ns sec hroot ms ds wrap32 (hattempt_nonce pc k sec hsec)
            (hsalt_seed pc k sec hsec) (hderef pc k sec hsec) (hasref pc k sec hsec)
            (hsalt_asref pc k sec hsec) hres_rust hm hd
        exact hpost4 pc H store ns k sec ms ds hsec hres hm hd w14 hst1 hnc_len hnc_can hnc_pos
          hmo_len hmo_can hd_can hg_can hh1_can hh1_actz hh1_inact_sum hc1_len hc1_eq hc2_len hc2_eq
          hdom_ok hmsg_len hmsg_zero hbind_eq hnonce_eq hrctx_eq hctx_eq hsalt_eq

/-- QUICK prover instantiation (`PTOP.R2L.S8.nonDegenerateCheckInst` paired with the model's
`NonDegenerate` decision `dec`, e.g. `decide (PTOP.GuardModel.NonDegenerate (sourceIssued ...))`),
with ZERO `hmat_built` and ZERO `hd_sampled_canon`. -/
theorem attempt_outcome_target_quick_r8 {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (nonDegModel : PublicChallenges7 → Bool)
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
    (available : Fin 8 → Fin 16 → Bool)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (fatal : Terminal21 → verifier.Error)
    (hpub : s.publicInput = Compile.sourcePublic (I3.publicOf32 payment compiled))
    (hvar : s.variant = 2)
    (havail : ∀ k : Fin 8, (s.data k.val).available = available k)
    (hattempt_nonce : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      (secret pc k.val).mask_nonce = sourceState sec.nonce)
    (hsalt_seed : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      (secret pc k.val).leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).field_mask_entropy = ok (sourceState sec.root))
    (hasref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (secret pc k.val).leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hfatal_res : prover.mask_error .ReusedMaskNonce = ok (fatal .reservation))
    (hpost4_quick : ∀ (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8) (sec : Secrets)
      (ms ds : List Nat),
      getSecrets (coinsOf50 pc k) (available k) = .ok sec →
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let hctx := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      reserve (answer H pf) sec.nonce store = some ns →
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms →
      (stream H true (answer H df) 4096 initial).value = some ds →
      ∀ w14 : Stage1To4SuccessWitness st payment compiled H (secret pc k.val) sec.nonce store,
        w14.store1 = ns →
        (∀ i, i < 16 → (w14.noised_c1'.c1[i]!).val.length = 1024) →
        (∀ i, i < 16 → ∀ r, r < 1024 → CanonM31 (w14.noised_c1'.c1[i]!).val[r]!) →
        I3.MaskFramePoseidon25 w14.noised_c1' compiled →
        (∀ i, i < 10 → (w14.val1.mask_only_c1[i]!).val.length = 1024) →
        (∀ i, i < 10 → ∀ r, r < 1024 → CanonM31 (w14.val1.mask_only_c1[i]!).val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.d_arr.val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.g_arr.val[r]!) →
        (∀ r, r < 1024 → CanonQM31 w14.h1_pad_arr.val[r]!) →
        (∀ i : Fin 1024,
          Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) = true →
          w14.h1_pad_arr.val[i.val]! = aspis_core.field.QM31.ZERO) →
        Semantic.sum ((List.finRange 1024).filterMap (fun i =>
          if Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16)
          then none else some (qm31ToQ4 w14.h1_pad_arr.val[i.val]!))) = Semantic.zero →
        w14.c1_salts.val.length = 2 ^ 18 →
        (∀ u, u < 2 ^ 18 → w14.c1_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0x71 u))) →
        w14.c2_salts.val.length = 2 ^ 18 →
        (∀ u, u < 2 ^ 18 → w14.c2_salts.val[u]! = sourceState (answer H (saltFrame H ctx sec.saltSeed 0xf1 u))) →
        PTOP.R2L.X8.DomainLevelsOk w14.domain →
        w14.messages0.val.length = 29 →
        (∀ l, l < 29 → ∀ i, i < 1024 →
          (w14.messages0.val[l]!).val[i]! = aspis_core.field.wide_exact.WideExact.ZERO) →
        w14.reserved.precommit_binding = sourceState ctx.binding →
        w14.reserved.mask_nonce = sourceState ctx.nonce →
        w14.reserved.reserved_context = hctx →
        hctx = timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce) →
        w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) →
        prover.prove_masked_attempt_timed_with_digest oracleDigest st PTOP.R2L.S8.nonDegenerateCheckInst
          (I3.publicOf32 payment compiled) compiled transport.Variant.S2 H (secret pc k.val) store () =
          attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
            (eval H (attemptCode21
              (withCoins50 { s with publicCheck := nonDegModel } pc)
              k.val store)).2) :
    AttemptOutcomeTarget s st PTOP.R2L.S8.nonDegenerateCheckInst
      nonDegModel (I3.publicOf32 payment compiled) compiled
      available secret PTOP.R2L.S8.compactPayloadFn fatal :=
  attempt_outcome_target_r8_generic s st PTOP.R2L.S8.nonDegenerateCheckInst
    nonDegModel payment compiled platform
    contents reserve72 hrange hpair sortTotal sortPerm dedupTotal dedupMem intoIter
    mt1 mt2 mt3 zRow halloc returned available wrap32 secret fatal
    hpub hvar havail hattempt_nonce hsalt_seed hderef hasref hsalt_asref hres_agree hfatal_res
    hpost4_quick

#print axioms attempt_outcome_target_r8_generic
#print axioms attempt_outcome_target_quick_r8

end PTOP.R2L.Glue
