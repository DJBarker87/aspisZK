import E2EExactAllocJoin
import FixStorePerCall
import AspisRREmitCallEq
import Fix32LivePerCall
import AspisRRPageOut3Call

/-!
# E2EExactAllocWallet — Exact-Size Wallet Per-Call Step (`Fwallet_fresh_nz_step_exact`)

Re-proves `emittedRetryReplyAndStoreGen_eq_modelStore_exact`, `Femitted_eq_FmodelAllSlots_exact`,
`oneCall_live_step_general_exact`, and `Fwallet_fresh_nz_step_exact` under
`NativeAllocationSuccess Stage57ExactAllocRequirements` and
`NativeAllocationSuccess Stage8ExactAllocRequirements`.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace AspisE2E.ExactAlloc

open scoped BigOperators Classical
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.Model
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Repair PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.R2L.WrapDCore PTOP.R2L.WrapDPostEq
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick PTOP.QuickObligations
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.MultiTable ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.PublicSampler ManySpend.PublicProvider
open AnyPayList HonestCall HonestCall.Rev2
open AspisRRIdxGame AspisRROwnFree AspisRREmit AspisRRPage AspisRRPageOut AspisRRPageOut3Call

private theorem rowQuickInputAllSlots_with_guard4
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m)
    (g4₁ g4₂ : PublicChallenges7 → Bool) :
    { rowQuickInputAllSlots rows g4₁ j with guard4 := g4₂ } =
      { ManySpend.input pivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
          (rows j).protocol.queryPoint (rows j).protocol.foldPoint
          (rows j).protocol.earlyGuard (rows j).protocol.traceGuard g4₂
          (rows j).aw (rows j).ae (rows j).witness (rows j).publicInput
          (rows j).wallet.history with
        helper := helperAllSlots23 pivot (rows j).protocol.g
          (protocolLayout (rows j).protocol)
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (rows j).witness.pre (rows j).witness.index (rows j).witness.variant
        arith4 := arithmetic423 pivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (rows j).witness.pre (rows j).witness.index (rows j).witness.variant
          (rows j).protocol.terminal realModelEarlyGuard } := rfl

private theorem emittedRetryReplyAndStoreGen_eq_old'
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (comp : I1.Compilation)
    (avail : Fin 8 → Fin 16 → Bool) (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedRetryReplyAndStoreGen modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub comp avail failure x H pc store =
    PTOP.R2L.Asm3.emittedRetryReplyAndStore modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub comp avail failure x H pc store := rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 compactProofVecOfPublication
  PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen

theorem emittedRetryReplyAndStoreGen_eq_modelStore_exact {S : Type}
    (c : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S)
    (htot : StoreTotal stStore)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true)
    (avail : Fin 8 → Fin 16 → Bool)
    (havail : ∀ k : Fin 8, (c.effects.data k.val).available = avail k)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : S) :
    emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 c.payment c.compiled) c.compiled avail failure x H pc store =
    let sModel := { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    let z := honestCallStore21 sModel htot.step avail H pc store
    (outcomeWireReply (payloadSerializer compactProofVecOfPublication) x pc z.1, z.2) := by
  have hattModel : AttemptOutcomeTarget (rowOf c realModelGuard4) modelNonceStore
      PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      avail (Asm.tapeSecret wrap32 avail failure)
      PTOP.R2L.S8.compactPayloadFn realFatal := by
    have h := attempt_outcome_target_quick_allSlots_exact c modelNonceStore
      platform contents_exact reserve72
      hco htz hrange sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter zRow hrev htry_arr
      guard2 hRevSpec
      wrap32 row32 hasref32 modelNonceStore_res_agree
      hAlloc57 halloc havail8 haw hae returned htg failure
    have hav_fun : (fun k : Fin 8 => (c.effects.data k.val).available) = avail := funext havail
    simpa only [hav_fun] using h
  exact emittedRetryReplyAndStoreGen_eq_modelStore_core (rowOf c realModelGuard4)
    realModelNonDegenerateCheck c.payment c.compiled stStore htot
    PTOP.R2L.Asm3.nonDegenerateCheckInst platform returned
    wrap32 wrap64 row32 row64 avail failure hattModel
    (rowOf_variant c realModelGuard4) (rowOf_publicInput c realModelGuard4)
    (fun k => (rowOf_available c realModelGuard4 k.val).trans (havail k)) hwf x H pc store


theorem Femitted_eq_FmodelAllSlots_exact
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (contents_exact : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (PTOP.R2L.sourceState digest) (PTOP.R2L.sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, schedule[i].effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, schedule[i].effects.allocateEvaluation q = true)
    -- Payment compilation & quick-check effect settings
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      schedule[i].effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Hash) (pc : PC50) (store : Store) :
    Femitted schedule fallback stStore failure r H pc store =
      FmodelAllSlots (compiledRows schedule) fallback entry
        (payloadSerializer compactProofVecOfPublication) r H pc store := by
  let rows := compiledRows schedule
  let j := Multi.lookup rows fallback r.publicInput
  let c := schedule[j]
  have hidx : j = entry r.note :=
    Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by
    rw [hallow.2, hidx]
  have hw : Multi.scheduleFamily rows entry r.note = (rows j).witness := by
    change (rows (entry r.note)).witness = (rows j).witness
    rw [hidx]
  have hemit := emittedRetryReplyAndStore_eq_model_quick_allSlots_exact c stStore platform
      (weakReserve_of_i2 contents_exact) reserve72 hco htz
      hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter
    zRow hrev htry_arr guard2
    hRevSpec wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc
    havail8 (haw j) (hae j) (returned j) (htg j) (failure j) r.publicInput H pc store
  have himp : ∀ ch,
      (rowOf c realModelGuard4).traceGuard ch = true →
      (rowOf c realModelGuard4).guard4 ch = true →
      realModelNonDegenerateCheck ch = true →
      (rowOf c realModelGuard4).publicCheck ch = true := by
    intro ch htgCh hg4Ch hndCh
    have htg' : realModelTraceGuard ch = true := by
      have htgEq : (rowOf c realModelGuard4).traceGuard = realModelTraceGuard :=
        (rowOf_traceGuard c realModelGuard4).trans (htg j)
      simpa [htgEq] using htgCh
    exact quickSufficient_real_uncond schedule c (List.getElem_mem j.isLt)
      (compiledRow c).witness (compiledRow c).publicInput (compiledRow c).wallet.history
      ch htg' hg4Ch hndCh
  have hquick := honestCallGuarded21_quick_nativeReply (rowOf c realModelGuard4)
    realModelNonDegenerateCheck himp (payloadSerializer compactProofVecOfPublication)
    r.publicInput H pc store
  change emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
    (I3.publicOf32 c.payment c.compiled) c.compiled
    (fun k : Fin 8 => (c.effects.data k.val).available) (failure j)
    r.publicInput H pc store = _
  rw [hemit, hquick]
  unfold FmodelAllSlots
  dsimp only
  change (let z := eval H (honestCallGuarded21 (withCoins50
      { rowOf c realModelGuard4 with
        guard4 := fun ch => (rowOf c realModelGuard4).guard4 ch && realModelNonDegenerateCheck ch } pc) store)
    (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.2, z.2.store)) = _
  have hrow_in :
      { rowOf c realModelGuard4 with
        guard4 := fun ch => (rowOf c realModelGuard4).guard4 ch && realModelNonDegenerateCheck ch } =
      { ManySpend.input Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
          (rows j).protocol.queryPoint (rows j).protocol.foldPoint
          (rows j).protocol.earlyGuard (rows j).protocol.traceGuard (rows j).protocol.guard4
          (rows j).aw (rows j).ae (Multi.scheduleFamily rows entry r.note) r.publicInput
          (rows j).wallet.history with
        helper := helperAllSlots23 Compile.maskPivot (rows j).protocol.g
          (protocolLayout (rows j).protocol)
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (Multi.scheduleFamily rows entry r.note).pre
          (Multi.scheduleFamily rows entry r.note).index
          (Multi.scheduleFamily rows entry r.note).variant
        arith4 := arithmetic423 Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
          (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
          (canonicalRep22 (rows j).protocol.base (rows j).protocol.words (rows j).protocol.tower)
          (Multi.scheduleFamily rows entry r.note).pre
          (Multi.scheduleFamily rows entry r.note).index
          (Multi.scheduleFamily rows entry r.note).variant
          (rows j).protocol.terminal realModelEarlyGuard } := by
    rw [hx, hw]
    have hg4j : (rows j).protocol.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch :=
      hg4 j
    rw [hg4j]
    exact rowQuickInputAllSlots_with_guard4 rows j realModelGuard4
      (fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
  rw [hrow_in]


theorem oneCall_live_step_general_exact {S U : Type}
    (cp : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → U) (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (A : Nat → Fin 16 → Bool)
    (haw : ∀ m k, cp.effects.allocateWeights m k = true)
    (hae : ∀ q, cp.effects.allocateEvaluation q = true)
    (hret : I3.CompileReturn32 cp.payment cp.compiled)
    (htg : cp.effects.traceGuard = realModelTraceGuard)
    (hA_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = A k.val)
    (hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true)
    (hvalid : WitnessValid Compile.maskPivot (compiledRow cp).protocol.g
      (compiledRow cp).protocol.base
      (protocolLayout (compiledRow cp).protocol)
      (compiledRow cp).protocol.words
      (compiledRow cp).protocol.tower
      (compiledRow cp).protocol.terminal
      (compiledRow cp).publicInput
      (compiledRow cp).witness)
    (rngCap : Nat)
    (avail : Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ k : Fin 8, k.val < rngCap → avail k 0 = A k.val 0)
    (havFail : ∀ h : rngCap < 8, avail ⟨rngCap, h⟩ 0 = false)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (st : S) (ms : Store)
    (hbf : BatchFresh (seen st ∪ pairStoreSeen ms) pc)
    (hnz : BatchNonZeroTape0 pc) :
    let rC := min rngCap (aCap A)
    let sC := storeCapFrom ioOk ioNext 8 (availState st)
    let zS := emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 cp.payment cp.compiled) cp.compiled avail failure x H pc st
    let zM :=
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) ms)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store)
    zS.1 = truncateReply (min rC sC) zM.1 ∧
    availState zS.2 = nextAvailState ioNext rC sC zM.1 (availState st) ∧
    seen zS.2 ⊆ seen st ∪ batchNonces pc ∧
    pairStoreSeen zM.2 ⊆ pairStoreSeen ms ∪ batchNonces pc := by
  let cpAv := withPaymentAvail cp avail
  have hav_cpAv : ∀ k : Fin 8, (cpAv.effects.data k.val).available = avail k := by
    intro k; simp only [cpAv, withPaymentAvail, k.isLt, ↓reduceDIte]
  have hperS := emittedRetryReplyAndStoreGen_eq_modelStore_exact cpAv stStore wc.total
    platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf avail hav_cpAv failure x H pc st
  have hperM := emittedRetryReplyAndStoreGen_eq_modelStore_exact cp modelNonceStore modelNonceStore_total
    platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf (fun k : Fin 8 => A k.val) hA_cp failure x H pc ms
  have hmod := emittedRetryReplyAndStore_eq_model_quick_allSlots_exact cp modelNonceStore
    platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 halloc havail8 haw hae hret htg failure x H pc ms
  have hav_fun : (fun k : Fin 8 => (cp.effects.data k.val).available) = (fun k : Fin 8 => A k.val) :=
    funext hA_cp
  have hM_eq :
      (let z := AspisV8R19.MemoizedProgramLaw.eval H
          (honestCallGuarded21
            (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) ms);
        (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store)) =
      emittedRetryReplyAndStoreGen modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (I3.publicOf32 cp.payment cp.compiled) cp.compiled (fun k : Fin 8 => A k.val) failure x H pc ms := by
    rw [emittedRetryReplyAndStoreGen_eq_old', ← hav_fun, hmod]
  have hpreS : publicPrecheck21 (withCoins50 { rowOf cpAv realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) = true := by
    simp only [publicPrecheck21, withCoins50, rowOf_variant, rowOf_publicInput, cpAv, withPaymentAvail,
      hwf, decide_true, Bool.true_and]
  have hpreM : publicPrecheck21 (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) = true := by
    simp only [publicPrecheck21, withCoins50, rowOf_variant, rowOf_publicInput,
      hwf, decide_true, Bool.true_and]
  have hvalidTotal := AllPay.witnessTotal_at_store cp.effects cp.payment cp.compiled platform htz hret
  have hnoTerm : ∀ (k : Fin 8) (sec : Secrets),
      k.val < min rngCap (aCap A) →
      getSecrets (coinsOf50 pc k) (A k.val) = .ok sec →
      ∀ tag : Terminal21,
        (eval H (attemptCode21 (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) k.val [])).2.outcome ≠ .terminal tag := by
    intro k sec _ hg tag
    exact attemptCode21_rowOf_ne_terminal cp A haw hae hA_cp hvalidTotal pc H k sec hg tag
  have htrunc := PTOP.R2L.Fix32.honestCallStore21_truncate_and_avail
    { rowOf cpAv realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    ((rowOf_publicInput cpAv realModelGuard4).trans (rowOf_publicInput cp realModelGuard4).symm)
    stStore seen availState ioOk ioNext wc A rngCap avail havBelow havFail
    (payloadSerializer compactProofVecOfPublication) x H pc st ms
    hpreS hpreM
    (fun k hk => by
      have hA0 : A k.val 0 = true := aCap_true A (lt_of_lt_of_le hk (Nat.min_le_right _ _))
      have hav0 : avail k 0 = true :=
        (havBelow k (lt_of_lt_of_le hk (Nat.min_le_left _ _))).trans hA0
      have hcp0 : (cp.effects.data k.val).available 0 = true := by
        rw [hA_cp k]; exact hA0
      exact attemptCode21_withPaymentAvail_eq_of_avail0 cp avail pc k hnz hav0 hcp0 [])
    hnoTerm hbf hnz
  have hperS' : emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 cp.payment cp.compiled) cp.compiled avail failure x H pc st =
      let sModel := { rowOf cpAv realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
      let z := honestCallStore21 sModel wc.total.step avail H pc st
      (outcomeWireReply (payloadSerializer compactProofVecOfPublication) x pc z.1, z.2) := hperS
  have hM1 := congrArg Prod.fst hM_eq
  have hM2 := congrArg Prod.snd hM_eq
  dsimp only at hM1 hM2 ⊢
  rw [hM1, hM2, hperS', hperM]
  dsimp only
  exact htrunc

theorem Fwallet_fresh_nz_step_exact {S UA : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (contents_exact : PTOP.R2L.C.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    
    
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (idx : Nat)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Bytes → State) (pc : PC50) (s : S) (stM : NonceStore)
    (hfresh : BatchFresh (seen s ∪ pairStoreSeen stM) pc)
    (hnz : BatchNonZeroTape0 pc) :
    let rows := compiledRows schedule
    let j := Multi.lookup rows fallback r.publicInput
    let c := schedule[j.val]'j.isLt
    let rC := min (rngCap idx) (aCap A)
    let sC := storeCapFrom ioOk ioNext 8 (availState s)
    let resP := Fwallet schedule fallback stStore avail failure dupAbort r H pc (idx, s)
    let resM := FmodelAllSlots rows fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM
    let visCore := truncateReply (min rC sC) resM.1
    resP.1 = (match visCore with | none => none | some w => walletPostReply c.payment c.compiled w H) ∧
    resP.2.1 = idx + 1 ∧
    availState resP.2.2 = nextAvailState ioNext rC sC resM.1 (availState s) ∧
    seen resP.2.2 ⊆ seen s ∪ batchNonces pc ∧
    pairStoreSeen resM.2 ⊆ pairStoreSeen stM ∪ batchNonces pc := by
  intro rows j c rC sC resP resM visCore
  have hkd : keysDistinct pc := keysDistinct_of_batchFresh hfresh
  have hdupF : (dupAbort && decide (¬ keysDistinct pc)) = false := by simp [hkd]
  have hj : j = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
  have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true := by
    have h1 : sourcePublicCheck (rows j).publicInput = true := hx ▸ hallow.1
    exact h1
  have hvalid : WitnessValid Compile.maskPivot (compiledRow c).protocol.g
      (compiledRow c).protocol.base (protocolLayout (compiledRow c).protocol)
      (compiledRow c).protocol.words (compiledRow c).protocol.tower
      (compiledRow c).protocol.terminal (compiledRow c).publicInput (compiledRow c).witness := by
    have hv := side.familyValid r hallow
    dsimp only [Multi.scheduleFamily] at hv
    rw [← hj] at hv
    change WitnessValid Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
      (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
      (rows j).protocol.terminal r.publicInput (rows j).witness at hv
    rw [hx] at hv
    exact hv
  have hcex := weakReserve_of_i2 (i2_tryReserveContents_of_c contents_exact)
  have hGlueAlloc : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platformWord_holds hrev hcex
  have hlive := oneCall_live_step_general_exact c stStore seen availState ioOk ioNext wc
    platformWord_holds  hcex reserve72 
    hco htz    hrange  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter  zRow hrev  htry_arr
     guard2 hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
    A (haw j) (hae j) (returned j) (htg j) (hA j) hwf hvalid
    (rngCap idx) (avail idx) (havBelow idx) (havFail idx) (failure idx)
    r.publicInput H pc s stM hfresh hnz
  have hfem := Femitted_eq_FmodelAllSlots_exact schedule fallback entry distinct modelNonceStore
    platformWord_holds  (i2_tryReserveContents_of_c contents_exact) reserve72 
    hco htz    hrange  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter  zRow hrev  htry_arr
     guard2 hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 haw hae returned htg hg4 (fun _ => failure idx) r hallow H pc stM
  have hmod := emittedRetryReplyAndStore_eq_model_quick_allSlots_exact c modelNonceStore
    platformWord_holds  hcex reserve72 
    hco htz    hrange  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter  zRow hrev  htry_arr
     guard2 hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 (haw j) (hae j) (returned j) (htg j) (failure idx)
    r.publicInput H pc stM
  have hresM_eq : resM =
      (let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) stM)
       (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.2, z.2.store)) := by
    change FmodelAllSlots rows fallback entry (payloadSerializer compactProofVecOfPublication) r H pc stM = _
    rw [← hfem]
    exact hmod
  have hcomp := Fwallet_eq_composed schedule fallback stStore avail failure dupAbort r H pc (idx, s)
  have hresP_eq : resP =
      (let coreRes := emittedRetryReplyAndStoreGen stStore
         prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
         (I3.publicOf32 c.payment c.compiled) c.compiled
         (avail idx) (failure idx) r.publicInput H pc s
       (match coreRes.1 with
        | none => none
        | some w => walletPostReply c.payment c.compiled w H,
        (idx + 1, coreRes.2))) := by
    dsimp only [resP]
    rw [hcomp]
    simp only [hdupF, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hchk :
      emittedRetryReplyAndStoreGen stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled (avail idx) (failure idx) r.publicInput H pc s =
      emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
        (I3.publicOf32 c.payment c.compiled) c.compiled (avail idx) (failure idx) r.publicInput H pc s := by
    unfold emittedRetryReplyAndStoreGen
    rw [emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst]
  rw [hresP_eq, hchk, hresM_eq]
  rcases hlive with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, rfl, h2, h3, h4⟩
  dsimp only [visCore]
  rw [hresM_eq, h1]
  rfl


#print axioms emittedRetryReplyAndStoreGen_eq_modelStore_exact
#print axioms Femitted_eq_FmodelAllSlots_exact
#print axioms oneCall_live_step_general_exact
#print axioms Fwallet_fresh_nz_step_exact

end AspisE2E.ExactAlloc
end
