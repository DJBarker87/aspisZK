import R2LRepairJoinBranches

/-!
# G6: Final All-Slots Join Theorems without `hatt` (`R2LRepairJoinTarget`)

Discharges `hatt` completely on the corrected all-slots model (`helperAllSlots23`,
`rowQuickInputAllSlots`, `realModelEarlyGuard`, `realModelTraceGuard`, `realModelGuard4`,
`realModelNonDegenerateCheck`) for the actual emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst`
and the SAME compiled payment `(c.payment, c.compiled)`:

1. `attempt_outcome_target_quick_allSlots`:
   `AttemptOutcomeTarget` for `prover.prove_masked_attempt_timed_with_digest` with
   `nonDegenerateCheckInst`, `rowOf c realModelGuard4`, `realModelNonDegenerateCheck`,
   `Asm.tapeSecret wrap32 available failure`, `compactPayloadFn`, `realFatal`, for every
   `(pc, H, store, k < 8, sec)` where `getSecrets` succeeds — WITHOUT `hatt`.
2. `emitted_retrying_equals_model_quick_allSlots`:
   `prover.prove_masked_retrying_from_timed_with_digest` with `PublicationSecrets` and
   `nonDegenerateCheckInst` equals `callEncoding` of `honestCallGuarded21` — WITHOUT `hatt`.
3. `emittedRetryReplyAndStore_eq_model_quick_allSlots`:
   `emittedRetryReplyAndStore` equals `(AttProvider.nativeReply ..., z.2.store)` — WITHOUT `hatt`.
4. `emitted_quick_campaign_obs_eq_real_allSlots`:
   `emittedQuickCampaignObs` equals `pobservation (pexecution RPqAllSlots env .real () C d)`
   against `quickProviderAllSlots` (running `rowQuickInputAllSlots`) — WITHOUT `hatt`.

Every hypothesis is listed explicitly by name (no opaque bundle, no `hatt`), and is strictly in
one of: platform (`PlatformWord64`), named Rust stdlib / `zeroize` / nonce-store trait rows,
finite host allocation success, and payment compilation (`CompileReturn32`) + real-model trace-guard
setting (`c.effects.traceGuard = realModelTraceGuard`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62 V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Concrete Fatal-Error Map, Concrete Model Nonce Store, and Discharged Helper Contracts -/

/-- Concrete terminal-error map matching emitted `prover.mask_error` (`prover.rs:388`) and
`PublicationSecrets::attempt_secrets` entropy errors. -/
def realFatal : Terminal21 → verifier.Error
  | .entropyOS => .Entropy
  | .entropyZero => .Entropy
  | _ => .Semantic

theorem realFatal_res :
    prover.mask_error .ReusedMaskNonce = ok (realFatal .reservation) := by
  simp [realFatal, prover.mask_error,
    StateOnlyMaskBuildError.Insts.CoreCmpPartialEqStateOnlyMaskBuildError.eq,
    StateOnlyMaskBuildError.read_discriminant]

theorem realFatal_ne_rejected (why : Terminal21) : realFatal why ≠ .Rejected := by
  cases why <;> intro h <;> cases h

theorem realFatal_os : realFatal .entropyOS = .Entropy := rfl

theorem realFatal_zero : realFatal .entropyZero = .Entropy := rfl

/-- Concrete `StateOnlyMaskNonceStore Store` directly implementing `PVSim.Prelude.reserve` via
`stateOfArray32` (exhibiting an explicit instance satisfying `hres_agree`). -/
def modelNonceStore : StateOnlyMaskNonceStore Store :=
  { reserve := fun store digest nonce =>
      match PVSim.Prelude.reserve (stateOfArray32 digest) (stateOfArray32 nonce) store with
      | none => ok (false, store)
      | some ns => ok (true, ns) }

theorem modelNonceStore_res_agree (store : Store) (digest nonce : State) :
    match PVSim.Prelude.reserve digest nonce store with
    | none => modelNonceStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
    | some ns => modelNonceStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns) := by
  dsimp only [modelNonceStore]
  have hss : ∀ s : State, stateOfArray32 (sourceState s) = s := stateOfArray32_sourceState
  rw [hss, hss]
  cases PVSim.Prelude.reserve digest nonce store <;> rfl

/-- Derive `ReverseBitsTotal` from `StdU32ReverseBitsRow`. -/
theorem reverseBitsTotal_of_hrev (hrev : StdU32ReverseBitsRow) : ReverseBitsTotal :=
  fun x => let ⟨y, hy, _⟩ := hrev x; ⟨y, hy⟩

/-- Derive `ActiveRowMasksReturned` from `dynamic_active_masks_match_pinned`. -/
theorem activeRowMasksReturned_of_rows
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16) :
    ActiveRowMasksReturned :=
  ⟨aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS,
    dynamic_active_masks_match_pinned platform contents reserve72 sortTotal
      (sortPerm_of_adopted sortAdopted) dedupTotal (dedupMem_of_adopted dedupAdopted) intoIter⟩

/-- When `getSecrets` succeeds at `(pc, k)`, `Asm.tapeSecret` equals `wrappedSecrets` at `sec`. -/
theorem tapeSecret_eq_wrappedSecrets
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (k : Fin 8) (sec : Secrets)
    (hsec : getSecrets (coinsOf50 pc k) (available k) = .ok sec) :
    Asm.tapeSecret wrap32 available failure pc k.val =
      Asm.wrappedSecrets wrap32 (sourceState sec.nonce) sec.root sec.saltSeed := by
  have hdet := Asm.getSecretsDetailed_result (coinsOf50 pc k) (available k) (failure k)
  cases hd : (Asm.getSecretsDetailed (coinsOf50 pc k) (available k) (failure k)).1 with
  | ok sec' =>
    rw [hd] at hdet
    simp only [Asm.eraseEntropyError] at hdet
    have hseceq : sec' = sec := by
      have := hdet.trans hsec
      injection this
    subst hseceq
    simp only [Asm.tapeSecret, k.isLt, ↓reduceDIte, hd]
    rfl
  | error err =>
    rw [hd] at hdet
    cases err <;> simp [Asm.eraseEntropyError] at hdet <;> rw [← hdet] at hsec <;> cases hsec

/-- Package the explicit named library/platform/allocation rows into internal `JoinRows`,
discharging `hRevTotal`, `hactive_masks`, and duplicate `hres`. -/
private theorem mkJoinRows
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements) : JoinRows := {
  platform := platform
  mapRow := mapRow
  contents_exact := contents_exact
  reserve72 := reserve72
  hco := hco
  htz := htz
  hrange := hrange
  hpair := hpair
  sortTotal := sortTotal
  sortAdopted := sortAdopted
  dedupTotal := dedupTotal
  dedupAdopted := dedupAdopted
  intoIter := intoIter
  mt1 := mt1
  mt2 := mt2
  mt3 := mt3
  zRow := zRow
  hrev := hrev
  htry_arr := htry_arr
  hmap := hmap
  hclone := hclone
  hopt64 := hopt64
  hunwrap := hunwrap
  guard2 := guard2
  hmapQ := hmapQ
  hRevSpec := hRevSpec
  hRevTotal := reverseBitsTotal_of_hrev hrev
  hres := contents_exact
  hAlloc57 := hAlloc57
  halloc := halloc
  havail8 := havail8
  hactive_masks := activeRowMasksReturned_of_rows platform guard2.toTryReserveContents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter
}

/-! ## 2. Headline Theorem 1: `attempt_outcome_target_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Single-Attempt Refinement on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c`, actual emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst`,
`rowOf c realModelGuard4`, `realModelNonDegenerateCheck`, every `(pc, H, store, k < 8, sec)`
where `getSecrets` succeeds, emitted `prover.prove_masked_attempt_timed_with_digest` equals
`attemptEncoding compactPayloadFn realFatal k.val` of `attemptCode21`. -/
theorem attempt_outcome_target_quick_allSlots
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) :
    AttemptOutcomeTarget (rowOf c realModelGuard4) st PTOP.R2L.Asm3.nonDegenerateCheckInst
      realModelNonDegenerateCheck (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available)
      (Asm.tapeSecret wrap32 (fun k : Fin 8 => (c.effects.data k.val).available) failure)
      PTOP.R2L.S8.compactPayloadFn realFatal := by
  let L := mkJoinRows platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    hAlloc57 halloc havail8
  let avail : Fin 8 → Fin 16 → Bool := fun k => (c.effects.data k.val).available
  have hts_nonce : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      (Asm.tapeSecret wrap32 avail failure pc k.val).mask_nonce = sourceState sec.nonce := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]; rfl
  have hts_salt : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      (Asm.tapeSecret wrap32 avail failure pc k.val).leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]; rfl
  have hts_deref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).field_mask_entropy = ok (sourceState sec.root) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact row32.deref_eq (sourceState sec.root)
  have hts_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).field_mask_entropy =
          ok (Array.to_slice (sourceState sec.root)) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact hasref32 (sourceState sec.root)
  have hts_salt_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).leaf_salt_seed =
          ok (Array.to_slice (sourceState sec.saltSeed)) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact hasref32 (sourceState sec.saltSeed)
  exact attempt_outcome_target_r8_generic (rowOf c realModelGuard4) st
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    c.payment c.compiled platform guard2.toTryReserveContents reserve72
    hrange hpair sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal
    (dedupMem_of_adopted dedupAdopted) intoIter mt1 mt2 mt3
    L.zRow halloc returned avail wrap32 (Asm.tapeSecret wrap32 avail failure) realFatal
    (rowOf_publicInput c realModelGuard4) (rowOf_variant c realModelGuard4)
    (fun k => rowOf_available c realModelGuard4 k.val)
    hts_nonce hts_salt hts_deref hts_asref hts_salt_asref
    hres_agree realFatal_res
    (fun pc H store ns k sec ms ds hsec hres hm hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      have hres_rust : st.reserve store
          (sourceState (answer H (ExtraFrame.statement
            (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
          (sourceState sec.nonce) = ok (true, ns) := by
        have h := hres_agree store (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce
        rw [hres] at h
        exact h
      exact post_stage4_join_quick_allSlots L c st returned htg haw hae wrap32 hasref32 realFatal
        pc H store ns k (Asm.tapeSecret wrap32 avail failure pc k.val) sec ms ds hsec
        (hts_nonce pc k sec hsec) (hts_salt pc k sec hsec) (hts_deref pc k sec hsec)
        (hts_asref pc k sec hsec) (hts_salt_asref pc k sec hsec) hres hres_rust hm hd)

/-! ## 3. Headline Theorem 2: `emitted_retrying_equals_model_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Retrying-Entry Refinement on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c` and every `(pc, H, store)`, emitted
`prover.prove_masked_retrying_from_timed_with_digest` with `PublicationSecrets` and
`nonDegenerateCheckInst` equals `callEncoding compactPayloadFn realFatal p'` of
`honestCallGuarded21`. -/
theorem emitted_retrying_equals_model_quick_allSlots
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (H : Hash) (store : Store) :
    ∃ p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState,
      prover.prove_masked_retrying_from_timed_with_digest oracleDigest
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun k : Fin 8 => (c.effects.data k.val).available) failure))
        st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
        transport.Variant.S2 H store (initPublicationSecrets pc) () =
      callEncoding PTOP.R2L.S8.compactPayloadFn realFatal p'
        (eval H (honestCallGuarded21 (withCoins50 { rowOf c realModelGuard4 with
          publicCheck := realModelNonDegenerateCheck } pc) store)).2 :=
  emitted_retrying_equals_model (rowOf c realModelGuard4) st
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    (I3.publicOf32 c.payment c.compiled) c.compiled platform
    (fun k : Fin 8 => (c.effects.data k.val).available) failure
    wrap32 wrap64 row32 row64 PTOP.R2L.S8.compactPayloadFn realFatal
    (attempt_outcome_target_quick_allSlots c st platform mapRow
      contents_exact reserve72 hco htz hrange hpair
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev
      htry_arr hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec wrap32
      row32 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure)
    (fun k => rowOf_available c realModelGuard4 k.val)
    (fun pc' => rowQuickInputAllSlots_publicPrecheck21 (fun _ : Fin 1 => compiledRow c)
      realModelGuard4 realModelNonDegenerateCheck 0
      (Compile.source_public_guard (I3.publicOf32 c.payment c.compiled)) pc')
    realFatal_ne_rejected realFatal_os realFatal_zero pc H store

/-! ## 4. Headline Theorem 3: `emittedRetryReplyAndStore_eq_model_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Provider-Free Per-Call Wire & Store Equality on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c` and every `(x, H, pc, store)`, `emittedRetryReplyAndStore` with
`nonDegenerateCheckInst` produces the exact wire reply and next `Store` of
`honestCallGuarded21` on `rowOf c realModelGuard4` + `realModelNonDegenerateCheck`. -/
theorem emittedRetryReplyAndStore_eq_model_quick_allSlots
    (c : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) failure x H pc store =
    let z := eval H (honestCallGuarded21 (withCoins50 { rowOf c realModelGuard4 with
      publicCheck := realModelNonDegenerateCheck } pc) store)
    (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store) := by
  have hcp : PTOP.R2L.S8.compactPayloadFn = fun _ p => (compactProofVecOfPublication p, canonicalAudit) := by
    funext _ p; unfold PTOP.R2L.S8.compactPayloadFn PTOP.R2L.S8.compactPayload; rfl
  have hatt := attempt_outcome_target_quick_allSlots c stStore platform mapRow
    contents_exact reserve72 hco htz hrange hpair
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev
    htry_arr hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec wrap32
    row32 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure
  rw [hcp] at hatt
  exact emittedRetryReplyAndStore_eq_model (rowOf c realModelGuard4) stStore
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    (I3.publicOf32 c.payment c.compiled) c.compiled platform
    (fun k : Fin 8 => (c.effects.data k.val).available) failure
    wrap32 wrap64 row32 row64 compactProofVecOfPublication (fun _ _ => canonicalAudit) realFatal
    x H pc store hatt
    (fun k => rowOf_available c realModelGuard4 k.val)
    (fun pc' => rowQuickInputAllSlots_publicPrecheck21 (fun _ : Fin 1 => compiledRow c)
      realModelGuard4 realModelNonDegenerateCheck 0
      (Compile.source_public_guard (I3.publicOf32 c.payment c.compiled)) pc')
    realFatal_ne_rejected realFatal_os realFatal_zero

/-! ## 5. All-Slots Quick Campaign Provider & Headline Theorem 4 (WITHOUT `hatt`) -/

/-- All-slots native code for `quickProviderAllSlots`: identical to `ManySpend.Quick.quickNativeCode`
except it uses `helperAllSlots23` and `realModelEarlyGuard` (matching `rowQuickInputAllSlots`). -/
def quickNativeCodeAllSlots {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (tower : PTOP.LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (_ : Nat) (_ : Unit) (_ : ManySpend.Request) (x : AspisRR.Public)
    (w : ManySpend.Witness F) (pc : PC50) (st : WalletStore)
    (_ : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Program Bytes State (Reply Wire × WalletStore) :=
  let baseInput := ManySpend.input pivot g base layout words tower ext terminal domain
    queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history
  let allSlotsInput :=
    { baseInput with
      helper := helperAllSlots23 pivot g layout (canonicalRep22 base words tower) w.pre w.index w.variant
      arith4 := arithmetic423 pivot g base layout words tower (canonicalRep22 base words tower)
        w.pre w.index w.variant terminal realModelEarlyGuard }
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50 (quickNDModel allSlotsInput ndCheck) pc) st.nonces))).bind fun z =>
    .done (attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store})

/-- All-slots quick campaign provider: identical to `ManySpend.Quick.quickProvider` except its
real-world honest-call code runs `quickNativeCodeAllSlots` (`rowQuickInputAllSlots`). -/
def quickProviderAllSlots {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) :=
  let baseRP := providerWithAG attAdapter rows fallback entry side rel initial simInitial
    A eg tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
  { baseRP with
    base := { baseRP.base with
      code := fun i c r x w pc st seed =>
        let j := Multi.lookup rows fallback x
        let row := rows j
        let P := row.protocol
        quickNativeCodeAllSlots pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4 ndCheck P.domain row.aw row.ae serialize
          i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }

/-- Generic real-world observation equality for `quickProviderAllSlots` against any per-row `callFn`
agreeing with `honestCallGuarded21` on `rowQuickInputAllSlots`. -/
theorem real_quickProviderAllSlots_obs_eq_with_call
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (callFn : Fin m → AspisRR.Public → Hash → PC50 → Store → Reply Wire × Store)
    (hcallEq : ∀ (idx : Fin m) (H : Hash) (pc : PC50) (store : Store),
      sourcePublicCheck (rows idx).publicInput = true →
      callFn idx (rows idx).publicInput H pc store =
        let z := eval H (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc) store)
        (AttProvider.nativeReply serialize (rows idx).publicInput pc z.2, z.2.store))
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 simInitial
      A eg tg g4 ndCheck cost charges serialize exposed
    campaignLoopGen
      (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
      (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
      rel.relation
      (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
      env d C () st0.nonces 0 0 0 =
    pobservation (pexecution RPq env .real () C d) := by
  intro RPq
  have hinit : RPq.base.initial = st0 := rfl
  have h0 := pobservation_pexecution_real_eq_gen RPq WalletStore.nonces
    (fun _ _ r => r.publicInput)
    (fun _ r => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun sc => sc.realCoins)
    (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl)
    (fun d' i c r st hallow => by
      cases c
      let idx := Multi.lookup rows fallback r.publicInput
      let pc := (d'.samplerCoins i).realCoins
      let w := Multi.scheduleFamily rows entry r.note
      have hidx : idx = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
      have hx : r.publicInput = (rows idx).publicInput := by
        rw [hallow.2, hidx]
      have hw : w = (rows idx).witness := by
        change (rows (entry r.note)).witness = (rows idx).witness
        rw [hidx]
      have hwf : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hallow.1
      let P := (rows idx).protocol
      let inp_w :=
        { ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
            P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4
            (rows idx).aw (rows idx).ae w r.publicInput st.history with
          helper := helperAllSlots23 pivot P.g (protocolLayout P)
            (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant
          arith4 := arithmetic423 pivot P.g P.base (protocolLayout P) P.words P.tower
            (canonicalRep22 P.base P.words P.tower) w.pre w.index w.variant P.terminal
            realModelEarlyGuard }
      have h1 := OperationalJoin.run_receipt (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Ctx := Unit)
        (honestCallGuarded21 (withCoins50 (quickNDModel inp_w ndCheck) pc) st.nonces)
        d'.oracle (.code i)
        (fun z => (attAdapter.nativeReply serialize r.publicInput pc z.2,
          {(retainReads st z.1) with nonces := z.2.store}))
      have hfst : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1 =
          let z := eval d'.oracle (honestCallGuarded21 (withCoins50 (quickNDModel inp_w ndCheck) pc) st.nonces)
          (AttProvider.nativeReply serialize r.publicInput pc z.2,
            {(retainReads st z.1) with nonces := z.2.store}) := by
        dsimp only [RPq, quickProviderAllSlots, quickNativeCodeAllSlots]
        exact congrArg Prod.fst h1
      have hhist :
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel
              { ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
                  P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4
                  (rows idx).aw (rows idx).ae (rows idx).witness (rows idx).publicInput st.history with
                helper := helperAllSlots23 pivot P.g (protocolLayout P)
                  (canonicalRep22 P.base P.words P.tower)
                  (rows idx).witness.pre (rows idx).witness.index (rows idx).witness.variant
                arith4 := arithmetic423 pivot P.g P.base (protocolLayout P) P.words P.tower
                  (canonicalRep22 P.base P.words P.tower)
                  (rows idx).witness.pre (rows idx).witness.index (rows idx).witness.variant
                  P.terminal realModelEarlyGuard }
              ndCheck) pc) st.nonces)).2 =
          (eval d'.oracle (honestCallGuarded21 (withCoins50
            (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc) st.nonces)).2 :=
        honestCallGuarded21_history_indep d'.oracle
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows g4 idx) ndCheck) pc)
          st.history st.nonces
      have hce := hcallEq idx d'.oracle pc st.nonces hwf
      change ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1.1 = _ ∧
        ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          (RPq.base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1.2.nonces = _
      rw [hfst]
      dsimp only [inp_w]
      rw [hx, hw, hhist, Multi.lookup_entry rows fallback distinct idx]
      change _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).1 ∧
        _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).2
      rw [hce]
      exact ⟨rfl, rfl⟩)
    env () C d
  rw [hinit] at h0
  exact h0

/-- **Final Quick Campaign Observation Equality on the Corrected All-Slots Model (NO `hatt`)**:
For any compiled payment list `U'`, actual emitted `emittedQuickCampaignObs` (using
`prover.prove_masked_retrying_from_timed_with_digest` with `nonDegenerateCheckInst`) equals
`pobservation (pexecution RPqAllSlots env .real () C d)` where `RPqAllSlots` runs
`rowQuickInputAllSlots` (`helperAllSlots23`, `realModelEarlyGuard`, `realModelTraceGuard`,
`realModelGuard4`, `realModelNonDegenerateCheck`), for EVERY `(env, C, d)`, WITHOUT `hatt`. -/
theorem emitted_quick_campaign_obs_eq_real_allSlots
    -- Campaign schedule & environment parameters
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U')) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (st0 simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t)
    (eg : List Q4 → Bool) (tg : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & per-payment compilation / allocation / trace-guard settings
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (returned : ∀ c ∈ U', I3.CompileReturn32 c.payment c.compiled)
    (htg : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ c ∈ U', ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ c ∈ U', ∀ q, c.effects.allocateEvaluation q = true)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    let rows := compiledRows (anyTable U')
    let RPqAllSlots := quickProviderAllSlots rows fallback entry side rel st0 simInitial
      A eg tg realModelGuard4 realModelNonDegenerateCheck cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    emittedQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d =
    pobservation (pexecution RPqAllSlots env .real () C d) :=
  let rows := compiledRows (anyTable U')
  real_quickProviderAllSlots_obs_eq_with_call rows fallback entry (anyTable_distinct U') side rel
    st0 simInitial A eg tg realModelGuard4 realModelNonDegenerateCheck cost charges
    (payloadSerializer compactProofVecOfPublication) exposed
    (fun idx x H pc store =>
      emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (compiledPubOf U' idx) (compiledOfTable U' idx)
        (fun k : Fin 8 => A k.val) failure x H pc store)
    (fun idx H pc store _hwf => by
      let c := (anyTable U')[idx]
      have hc : c ∈ U' := anyTable_mem U' idx
      have havail_eq : (fun k : Fin 8 => A k.val) = (fun k : Fin 8 => (c.effects.data k.val).available) := by
        funext k
        exact (hA' c hc k.val).symm
      have hrow_eq : rowQuickInputAllSlots rows realModelGuard4 idx = rowOf c realModelGuard4 := rfl
      have hqnd_eq : quickNDModel (rowOf c realModelGuard4) realModelNonDegenerateCheck =
          { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } := rfl
      rw [havail_eq, hrow_eq, hqnd_eq]
      exact emittedRetryReplyAndStore_eq_model_quick_allSlots c stStore platform
        mapRow contents_exact reserve72 hco htz
        hrange hpair sortTotal sortAdopted dedupTotal
        dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr hmap
        hclone hopt64 hunwrap guard2 hmapQ hRevSpec wrap32 wrap64 row32
        row64 hasref32 hres_agree hAlloc57 halloc havail8 (haw c hc) (hae c hc)
        (returned c hc) (htg c hc) failure (rows idx).publicInput H pc store)
    env C d

#print axioms attempt_outcome_target_quick_allSlots
#print axioms emitted_retrying_equals_model_quick_allSlots
#print axioms emittedRetryReplyAndStore_eq_model_quick_allSlots
#print axioms emitted_quick_campaign_obs_eq_real_allSlots

end PTOP.R2L.Repair
end
