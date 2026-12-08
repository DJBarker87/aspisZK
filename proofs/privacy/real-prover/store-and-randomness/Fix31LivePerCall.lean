import Fix31LiveNoTerm

/-!
# Fix31LivePerCall — Emitted Rust Per-Call Bridge (`oneCall_live_step_general`)

Lightweight bridge connecting `Fix31LiveNoTerm.honestCallStore21_truncate_and_avail` to the
emitted Rust retry entry `emittedRetryReplyAndStoreGen` on a compiled payment `cp` with
`withPaymentAvail cp avail`, with ZERO kernel unfolding of `Compile.unissuedPublic` or
`CompileB.sourceTerminal`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.Fix31Live

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.R2L.FixStore
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic Compile.publicTemplate CompileB.sourceTerminal
  compactProofVecOfPublication PVSim.Causal.materialCode PVSim.Causal.afterPrelude614m
  PVSim.Causal.honestCallGuarded21 PVSim.Causal.attemptCode21
  PVSim.Prelude.reserve PTOP.R2L.Repair.modelNonceStore PTOP.R2L.FixStore.honestCallStore21

private theorem emittedRetryReplyAndStoreGen_eq_old'
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (comp : I1.Compilation)
    (avail : Fin 8 → Fin 16 → Bool) (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedRetryReplyAndStoreGen modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub comp avail failure x H pc store =
    PTOP.R2L.Asm3.emittedRetryReplyAndStore modelNonceStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      pub comp avail failure x H pc store := rfl

attribute [local irreducible] PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen
  PTOP.R2L.Asm3.emittedRetryReplyAndStore

private theorem callInputs21_eq_update_data {C D : Type} (a b : CallInputs21 C D)
    (h1 : a.publicInput = b.publicInput) (h2 : a.history = b.history)
    (h3 : a.variant = b.variant) (h4 : a.helper = b.helper)
    (h5 : a.padding = b.padding) (h6 : a.fallbackPadding = b.fallbackPadding)
    (h7 : a.encodeC2 = b.encodeC2) (h8 : a.maskSum = b.maskSum)
    (h9 : a.arith4 = b.arith4) (h10 : a.arith5 = b.arith5)
    (h11 : a.traceGuard = b.traceGuard) (h12 : a.guard4 = b.guard4)
    (h13 : a.publicCheck = b.publicCheck) :
    a = { b with data := a.data } := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rfl

/-- Explicit zero-unfolding field equality: `rowOf (withPaymentAvail cp avail) realModelGuard4`
equals `rowOf cp realModelGuard4` with only `.data` replaced. -/
theorem rowOf_withPaymentAvail_eq_update (cp : CompiledPayment) (avail : Fin 8 → Fin 16 → Bool) :
    rowOf (withPaymentAvail cp avail) realModelGuard4 =
    { rowOf cp realModelGuard4 with data := (rowOf (withPaymentAvail cp avail) realModelGuard4).data } := by
  apply callInputs21_eq_update_data <;>
    (dsimp only [rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, compiledRow,
      AllPay.protocol, AllPayModel.protocol, AllPay.witness, AllPayModel.witness, AllPay.wallet,
      Compile.compiledSourceModel, CompileB.terminalModel, CompileB.terminalInputs,
      Compile.sourceModel, Compile.model, Compile.sourceInputs, withPaymentAvail];
     try rfl)

/-- Replacing only `cp.effects.data`'s `.available` field via `withPaymentAvail cp avail` preserves
`attemptCode21` at attempt `k` whenever `avail k = (cp.effects.data k.val).available`. -/
theorem attemptCode21_withPaymentAvail_eq (cp : CompiledPayment)
    (avail : Fin 8 → Fin 16 → Bool) (pc : PC50) (k : Fin 8)
    (hav_k : avail k = (cp.effects.data k.val).available) (store : Store) :
    let s1 := { rowOf (withPaymentAvail cp avail) realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    let s2 := { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    attemptCode21 (withCoins50 s1 pc) k.val store =
    attemptCode21 (withCoins50 s2 pc) k.val store := by
  intro s1 s2
  have hs1_eq : withCoins50 s1 pc = { withCoins50 s2 pc with data := (withCoins50 s1 pc).data } := by
    dsimp only [s1, s2, withCoins50]
    conv_lhs => rw [rowOf_withPaymentAvail_eq_update cp avail]
  rw [hs1_eq]
  apply attemptCode21_congr_data
  simp only [withCoins50, k.isLt, ↓reduceDIte]
  have h1 : (s1.data k.val).available = avail k := by
    have h := rowOf_available (withPaymentAvail cp avail) realModelGuard4 k.val
    simp only [withPaymentAvail, k.isLt, ↓reduceDIte] at h
    exact h
  have h2 : (s2.data k.val).available = (cp.effects.data k.val).available :=
    rowOf_available cp realModelGuard4 k.val
  have hw : (s1.data k.val).witness = (s2.data k.val).witness := by
    dsimp only [s1, s2, rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, compiledRow,
      AllPay.witness, AllPayModel.witness, Compile.compiledSourceModel,
      CompileB.terminalModel, CompileB.terminalInputs, Compile.sourceModel, Compile.model,
      Compile.sourceInputs, withPaymentAvail]
  have he : (s1.data k.val).encoder = (s2.data k.val).encoder := by
    dsimp only [s1, s2, rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, compiledRow,
      AllPay.witness, AllPayModel.witness, Compile.compiledSourceModel,
      CompileB.terminalModel, CompileB.terminalInputs, Compile.sourceModel, Compile.model,
      Compile.sourceInputs, withPaymentAvail]
    rfl
  have hvar : (s1.data k.val).variant = (s2.data k.val).variant := by
    dsimp only [s1, s2, rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, compiledRow,
      AllPay.witness, AllPayModel.witness, Compile.compiledSourceModel,
      CompileB.terminalModel, CompileB.terminalInputs, Compile.sourceModel, Compile.model,
      Compile.sourceInputs, withPaymentAvail]
  have hst : (s1.data k.val).store = (s2.data k.val).store := by
    dsimp only [s1, s2, rowOf, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, compiledRow,
      AllPay.witness, AllPayModel.witness, Compile.compiledSourceModel,
      CompileB.terminalModel, CompileB.terminalInputs, Compile.sourceModel, Compile.model,
      Compile.sourceInputs, withPaymentAvail]
  cases hd1 : s1.data k.val
  cases hd2 : s2.data k.val
  simp only [hd1, hd2] at h1 h2 hw he hvar hst
  simp only [h1, h2, hav_k, hw, he, hvar, hst]

/-- Standalone no-terminal lemma for a single compiled payment `cp` via `rowOf`. -/
theorem attemptCode21_rowOf_ne_terminal (cp : CompiledPayment)
    (A : Nat → Fin 16 → Bool)
    (haw : ∀ m k, cp.effects.allocateWeights m k = true)
    (hae : ∀ q, cp.effects.allocateEvaluation q = true)
    (hA_cp : ∀ k : Fin 8, (cp.effects.data k.val).available = A k.val)
    (hvalid : WitnessValid Compile.maskPivot (compiledRow cp).protocol.g
      (compiledRow cp).protocol.base
      (protocolLayout (compiledRow cp).protocol)
      (compiledRow cp).protocol.words
      (compiledRow cp).protocol.tower
      (compiledRow cp).protocol.terminal
      (compiledRow cp).publicInput
      (compiledRow cp).witness)
    (pc : PC50) (H : Hash) (k : Fin 8) (sec : Secrets)
    (hg : getSecrets (coinsOf50 pc k) (A k.val) = .ok sec)
    (tag : Terminal21) :
    (eval H (attemptCode21 (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) k.val [])).2.outcome ≠ .terminal tag := by
  have hhav : ({ rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }.data k.val).available = A k.val :=
    (rowOf_available cp realModelGuard4 k.val).trans (hA_cp k)
  have hcoins : ((withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc).data k.val).coins = coinsOf50 pc k := by
    simp only [withCoins50, k.isLt, ↓reduceDIte]
  have hav_w : ((withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc).data k.val).available = A k.val := by
    simp only [withCoins50, k.isLt, ↓reduceDIte]
    exact hhav
  have hg1 : getSecrets ((withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc).data k.val).coins
      ((withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc).data k.val).available = .ok sec := by
    rw [hcoins, hav_w]; exact hg
  have hrow_eq : rowOf cp realModelGuard4 =
      rowQuickInputAllSlots (fun _ : Fin 1 => compiledRow cp) realModelGuard4 0 := rfl
  rw [hrow_eq] at hg1 ⊢
  exact attemptCode21_allSlots_ne_terminal (fun _ : Fin 1 => compiledRow cp) realModelGuard4
    realModelNonDegenerateCheck 0 hvalid ⟨haw, hae⟩ pc H k.val sec hg1 tag

/-- **Emitted Rust Per-Call Truncation & Availability-State Step**:
Bridges emitted `prover.prove_masked_retrying_from_timed_with_digest` (with `nonDegenerateCheckInst`,
arbitrary `WalletStoreContractLive` store, and arbitrary per-call mid-retry RNG schedule `avail`)
directly to the live reference model `honestCallGuarded21` (with `modelNonceStore` and `A`). -/
theorem oneCall_live_step_general {S U : Type}
    (cp : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → U) (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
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
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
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
    (havBelow : ∀ k : Fin 8, k.val < rngCap → avail k = A k.val)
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
  have hperS := emittedRetryReplyAndStoreGen_eq_modelStore cpAv stStore wc.total
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf avail hav_cpAv failure x H pc st
  have hperM := emittedRetryReplyAndStoreGen_eq_modelStore cp modelNonceStore modelNonceStore_total
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae hret htg hwf (fun k : Fin 8 => A k.val) hA_cp failure x H pc ms
  have hmod := emittedRetryReplyAndStore_eq_model_quick_allSlots cp modelNonceStore
    platform mapRow contents_exact reserve72
    hco htz hrange hpair sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
    hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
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
  have hnoTerm : ∀ (k : Fin 8) (sec : Secrets),
      k.val < min rngCap (aCap A) →
      getSecrets (coinsOf50 pc k) (A k.val) = .ok sec →
      ∀ tag : Terminal21,
        (eval H (attemptCode21 (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc) k.val [])).2.outcome ≠ .terminal tag := by
    intro k sec _ hg tag
    exact attemptCode21_rowOf_ne_terminal cp A haw hae hA_cp hvalid pc H k sec hg tag
  have htrunc := honestCallStore21_truncate_and_avail
    { rowOf cpAv realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    ((rowOf_publicInput cpAv realModelGuard4).trans (rowOf_publicInput cp realModelGuard4).symm)
    stStore seen availState ioOk ioNext wc A rngCap avail havBelow havFail
    (payloadSerializer compactProofVecOfPublication) x H pc st ms
    hpreS hpreM
    (fun k hk => attemptCode21_withPaymentAvail_eq cp avail pc k
      ((havBelow k (lt_of_lt_of_le hk (Nat.min_le_left _ _))).trans (hA_cp k).symm) [])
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

#print axioms rowOf_withPaymentAvail_eq_update
#print axioms attemptCode21_withPaymentAvail_eq
#print axioms oneCall_live_step_general

end PTOP.R2L.Fix31Live
end
