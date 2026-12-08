import AspisRRPageDom
import AspisRREmitFinal

/-!
# AspisRRPageFinal — Final Redirect-Resistance Theorems for the Page's Rust Prover

Proves the three headline redirect-resistance theorems for the page's emitted `client-quick`
Rust prover (`AspisRRPage.Fpage`) on the rebased root:
1. `AspisRRPage.redirect_resistance_page_table` — closed-form abstract-table theorem
   (`errIdx b.calls ≤ b.calls / 2^190`, `pageKeyHopBound b` with `Q_cws ≤ realNtot b`,
   and `pageStoreFreshBound b (seen s0).card` as separate additive terms).
2. `AspisRRPage.redirect_resistance_page_compiled` — compiled-schedule theorem
   discharging `side`, `hrowsTag`, and `hsuff` from `finite_compiled_schedule_side`.
3. `AspisRRPage.redirect_resistance_page_averaged_public_aux` — averaged-public theorem
   over an arbitrary schedule distribution `Phi` with public side data `aux : I → Aux`,
   where the attacker sees only `publicSchedule (sched i)` and `aux i`.

All three theorems:
- use the `client-quick` emitted prover (`Fpage`),
- quantify over any store `(S, s0, stStore, seen, ioOk)` with `WalletStoreContract`,
  `(seen s0).card ≤ 2^80`, and `callLive`,
- use the real upload-key law `uploadLawInd` (SHA-256 `create_with_seed` in the shared ROM,
  with `dupAbort`),
- use `PTOP.R2L.FixClosure.Stage4AllocSuccess`,
- forward `platform : I1.PlatformWord64` without unfolding or assuming 64-bit `numBits`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPage

open Classical V1Close
open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisV8R19.OracleResampling (mean)
open PVSim PVSim.Prelude PVSim.Causal
open CompPoly CompPoly.GuruswamiSudan
open AspisWideTower
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.Satisfier PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl
open ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card

private theorem rat_close_errIdx {lhs u v e e' p kh sf m : ℚ}
    (h1 : lhs ≤ u + v + e + p + kh + sf + m) (h2 : v + e ≤ v + e') :
    lhs ≤ u + v + e' + p + kh + sf + m := by
  linarith

private theorem rat_le_add_comm {lhs c m : ℚ} (h : lhs ≤ c + m) :
    lhs ≤ m + c := by
  linarith

private theorem mean_mul {α : Type} [Fintype α] [Nonempty α] (w : ℚ) (f : α → ℚ) :
    mean (fun x => w * f x) = w * mean f := by
  unfold mean
  rw [← Finset.mul_sum, mul_div_assoc]

private theorem mean_add {α : Type} [Fintype α] [Nonempty α] (f g : α → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_zero {α : Type} [Fintype α] [Nonempty α] :
    mean (fun _ : α => (0 : ℚ)) = 0 := by
  unfold mean
  simp

private theorem list_sum_map_mean {T α : Type} [Fintype α] [Nonempty α] :
    ∀ (l : List (T × ℚ)) (F : T → α → ℚ),
      (l.map (fun p => p.2 * mean (F p.1))).sum =
      mean (fun c => (l.map (fun p => p.2 * F p.1 c)).sum)
  | [], _ => by
      simp only [List.map_nil, List.sum_nil]
      exact mean_zero.symm
  | (a, w) :: tl, F => by
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_map_mean tl F, ← mean_mul, ← mean_add]

private theorem tableLawExp_mean_comm {T α : Type} [Fintype α] [Nonempty α]
    (Phi : HonestCall.Law T) (F : T → α → ℚ) :
    tableLawExp Phi (fun i => mean (F i)) =
    mean (fun c => tableLawExp Phi (fun i => F i c)) :=
  list_sum_map_mean Phi.weights F

private theorem page_compiledRows_hsuff
    (schedule : List CompiledPayment)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch) :
    ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g
        (compiledRows schedule j).protocol.base (protocolLayout (compiledRows schedule j).protocol)
        (compiledRows schedule j).protocol.words (compiledRows schedule j).protocol.tower
        (compiledRows schedule j).protocol.ext (compiledRows schedule j).protocol.terminal
        (compiledRows schedule j).protocol.domain (compiledRows schedule j).protocol.queryPoint
        (compiledRows schedule j).protocol.foldPoint (compiledRows schedule j).protocol.earlyGuard
        (compiledRows schedule j).protocol.traceGuard (compiledRows schedule j).protocol.guard4
        (compiledRows schedule j).aw (compiledRows schedule j).ae
        (compiledRows schedule j).witness (compiledRows schedule j).publicInput
        (compiledRows schedule j).wallet.history).publicCheck ch = true := by
  intro j ch htgCh hg4Ch
  have htg' : realModelTraceGuard ch = true := by
    have hEq : (compiledRows schedule j).protocol.traceGuard = realModelTraceGuard := htg j
    simpa [hEq] using htgCh
  have hg4' : realModelGuard4 ch = true ∧ realModelNonDegenerateCheck ch = true := by
    have hEq : (compiledRows schedule j).protocol.guard4 =
        fun c => realModelGuard4 c && realModelNonDegenerateCheck c := hg4 j
    have hboth : (realModelGuard4 ch && realModelNonDegenerateCheck ch) = true := by
      simpa [hEq] using hg4Ch
    exact Bool.and_eq_true_iff.mp hboth
  exact quickSufficient_real_uncond schedule (schedule[j.val]'j.isLt) (List.getElem_mem j.isLt)
    (compiledRows schedule j).witness (compiledRows schedule j).publicInput
    (compiledRows schedule j).wallet.history ch htg' hg4'.1 hg4'.2

/-! ## 1. Abstract-Table Page Redirect-Resistance Theorem -/

/-- **Headline 1 (`redirect_resistance_page_table`)**:
Closed-form abstract-table redirect-resistance theorem for the page's emitted `client-quick`
Rust prover (`Fpage`) over any store `(S, s0, stStore, seen, ioOk)` with `WalletStoreContract`,
`(seen s0).card ≤ 2^80`, `callLive`, `dupAbort`, `uploadLawInd`, and
`FixClosure.Stage4AllocSuccess`.
Error bound = exact `AspisRREmit` closed bound + `pageKeyHopBound b` (`Q_cws ≤ realNtot b`) +
`pageStoreFreshBound b (seen s0).card`, all as separate additive terms. -/
theorem redirect_resistance_page_table {S W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Platform (forwarded only; never unfolded)
    (platform : I1.PlatformWord64)
    -- Adopted prover stdlib contracts
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    -- Per-call availability, liveness, RNG failure, and upload.rs:66 duplicate-key abort
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ idx, callLive idx = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      ((schedule[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Schedule / verifier / campaign parameters
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    -- Adopted verifier stdlib contracts
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    -- Schedule tags & guards & budget bounds
    (hrowsTag : ∀ j : Fin schedule.length, (compiledRows schedule j).publicInput.tag = 2)
    (hearly : ∀ j : Fin schedule.length, (compiledRows schedule j).protocol.earlyGuard = realModelEarlyGuard)
    (hsuff : ∀ (j : Fin schedule.length) (ch : PublicChallenges7),
      (compiledRows schedule j).protocol.traceGuard ch = true →
      (compiledRows schedule j).protocol.guard4 ch = true →
      (ManySpend.input Compile.maskPivot (compiledRows schedule j).protocol.g (compiledRows schedule j).protocol.base
        (protocolLayout (compiledRows schedule j).protocol) (compiledRows schedule j).protocol.words
        (compiledRows schedule j).protocol.tower (compiledRows schedule j).protocol.ext
        (compiledRows schedule j).protocol.terminal (compiledRows schedule j).protocol.domain
        (compiledRows schedule j).protocol.queryPoint (compiledRows schedule j).protocol.foldPoint
        (compiledRows schedule j).protocol.earlyGuard (compiledRows schedule j).protocol.traceGuard
        (compiledRows schedule j).protocol.guard4 (compiledRows schedule j).aw (compiledRows schedule j).ae
        (compiledRows schedule j).witness (compiledRows schedule j).publicInput
        (compiledRows schedule j).wallet.history).publicCheck ch = true)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hm : schedule.length ≤ 2 ^ 20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own b
      (withholdDeadOwn
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        (fun idx => callLive idx && ioOk) A 0) ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let effLive := fun idx => callLive idx && ioOk
    let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive A 0
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fpage schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 +
      1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * Kpole b +
      pageKeyHopBound b + pageStoreFreshBound b (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  rat_close_errIdx
    (redirect_resistance_page_table_of_dom schedule fallback entry distinct stStore seen ioOk wc s0
      hseen0 platform   mapRow  contents_exact reserve72  hco htz
         hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted
      intoIter mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap
      guard2 hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
      haw hae returned htg hg4 callLive avail havLive havDead failure dupAbort side initial
      simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program
      A ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hrowsTag hearly hsuff hpos hw hs hc hm hinit hA hdom)
    (idx_closed_error_le b.calls hc)

/-! ## 2. Compiled-Schedule Page Redirect-Resistance Theorem -/

/-- **Headline 2 (`redirect_resistance_page_compiled`)**:
Compiled-schedule redirect-resistance theorem for the page's emitted `client-quick` Rust prover
(`Fpage`), discharging `side`, `hrowsTag`, and `hsuff` from `finite_compiled_schedule_side`. -/
theorem redirect_resistance_page_compiled {S W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Platform (forwarded only; never unfolded)
    (platform : I1.PlatformWord64)
    -- Adopted prover stdlib contracts
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    -- Per-call availability, liveness, RNG failure, and upload.rs:66 duplicate-key abort
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ idx, callLive idx = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      ((schedule[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Verifier / campaign parameters
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    -- Adopted verifier stdlib contracts
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hm : schedule.length ≤ 2 ^ 20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
            htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own b
      (withholdDeadOwn
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
                htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
                htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        (fun idx => callLive idx && ioOk) A 0) ⊆ dom) :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
          htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let effLive := fun idx => callLive idx && ioOk
    let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive A 0
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fpage schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 +
      1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * Kpole b +
      pageKeyHopBound b + pageStoreFreshBound b (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        let side_s := sideTag side s
        let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
        let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
        let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A'
        let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
        let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
        let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
        let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
        mean (fun c' : Bank.Coins =>
          witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
            (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) :=
  redirect_resistance_page_table schedule fallback entry distinct stStore seen ioOk wc s0
    hseen0 platform   mapRow  contents_exact reserve72  hco htz
       hrange hpair  sortTotal sortAdopted dedupTotal dedupAdopted
    intoIter mt1 mt2 mt3  zRow hrev  htry_arr  hmap hclone hopt64 hunwrap
    guard2 hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    haw hae returned htg hg4 callLive avail havLive havDead failure dupAbort
    (finite_compiled_schedule_side schedule fallback entry distinct platform contents_exact
          htz returned haw hae walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
    initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom
    base program A ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    (compiledRows_publicInput_tag schedule) hearly (page_compiledRows_hsuff schedule htg hg4)
    hpos hw hs hc hm hinit hA hdom

/-! ## 3. Averaged-Public Page Redirect-Resistance Theorem (with arbitrary public side data `aux`) -/

/-- **Headline 3 (`redirect_resistance_page_averaged_public_aux`)**:
Averaged-public redirect-resistance theorem for the page's emitted `client-quick` Rust prover
(`Fpage`) over an arbitrary finite distribution `Phi : HonestCall.Law I` of compiled schedules
`sched i` with arbitrary public side data `aux : I → Aux`.
The attacker `camp (publicSchedule (sched i)) (aux i)` and `own (publicSchedule (sched i)) (aux i)`
receive ONLY the public schedule `publicSchedule (sched i)` and `aux i` (no private witnesses or
wallet secrets). -/
theorem redirect_resistance_page_averaged_public_aux {I S W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Platform (forwarded only; never unfolded)
    (platform : I1.PlatformWord64)
    -- Adopted prover stdlib contracts
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Per-call availability, liveness, RNG failure, and upload.rs:66 duplicate-key abort
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i ∈ Phi.weights.map Prod.fst, ∀ idx, callLive idx = true →
      ∀ (j : Fin (sched i).length) (k : Fin 8),
        (((sched i)[j.val]'j.isLt).effects.data k.val).available = avail idx k)
    (havDead : ∀ idx, callLive idx = false → avail idx ⟨0, Nat.zero_lt_succ 7⟩ = fun _ => false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Verifier / campaign parameters
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W →
      HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (camp : List TypedPublic → Aux →
      OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    -- Adopted verifier stdlib contracts
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100) (hc : b.calls ≤ 2 ^ 20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2 ^ 32)
    (hm : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) material key,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights material key = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) query,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation query = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b
        (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ (i : I) (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platform contents_exact     htz
        (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
        wallet_product 0 (le_refl 0)
      let serialize := payloadSerializer compactProofVecOfPublication
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges serialize exposed
        D d0 pad (rest i) (own (publicSchedule (sched i)) (aux i)) b
        (withholdDeadOwn RP.base.allowed RP.base.allowedDecidable
          (fun idx => callLive idx && ioOk) (camp (publicSchedule (sched i)) (aux i)) 0) ⊆ dom) :
    let serialize := payloadSerializer compactProofVecOfPublication
    let effLive := fun idx => callLive idx && ioOk
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platform contents_exact     htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
          wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fpage (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 +
      1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * Kpole b +
      pageKeyHopBound b + pageStoreFreshBound b (seen s0).card +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platform contents_exact     htz
                (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
                wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive
                (camp (publicSchedule (sched i)) (aux i)) 0
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) := by
  intro serialize effLive
  let C : ℚ :=
    ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ) ^ 100 +
    1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * Kpole b +
    pageKeyHopBound b + pageStoreFreshBound b (seen s0).card
  have hpt : ∀ i ∈ Phi.weights.map Prod.fst,
      (if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platform contents_exact     htz
          (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
          wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fpage (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          if hi : i ∈ Phi.weights.map Prod.fst then
            let rows := compiledRows (sched i)
            let fb := fixedFallback (sched i).length (hnonempty i)
            let en := fixedEntry (sched i).length (hnonempty i)
            let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
              platform contents_exact     htz
              (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
              wallet_product 0 (le_refl 0)
            let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
            let side_s := sideTag side0 s
            let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
            let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
            let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive
              (camp (publicSchedule (sched i)) (aux i)) 0
            let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
              (own (publicSchedule (sched i)) (aux i)) () A'
            let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
            let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
            let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
            let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
            witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
              (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
          else 0)) + C := by
    intro i hi
    simp only [dite_eq_left hi]
    exact rat_le_add_comm (redirect_resistance_page_compiled
      (sched i) (fixedFallback (sched i).length (hnonempty i))
      (fixedEntry (sched i).length (hnonempty i)) (hdistinct i hi)
      stStore seen ioOk wc s0 hseen0 platform   mapRow  contents_exact
      reserve72  hco htz    hrange hpair  sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr  hmap
      hclone hopt64 hunwrap guard2 hmapQ hRevSpec  wrap32 wrap64 row32 row64 hasref32
      hAlloc57 halloc havail8 (hwt i hi) (het i hi) (hreturned i hi) (hmu i hi) (hnu i hi)
      (fun j => (hguards i hi j).1) (fun j => (hguards i hi j).2.1) (fun j => (hguards i hi j).2.2)
      callLive avail (havLive i hi) havDead (failure i) dupAbort initial simInitial hinitEmpty
      cost charges exposed D d0 pad x0 interp hok (rest i) (own (publicSchedule (sched i)) (aux i))
      b dom (base i) (program i) (camp (publicSchedule (sched i)) (aux i))
      ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
      hpos hw hs hc (hm i hi) hinit (hC i hi) (hdom i hi))
  have h1 := tableLawExp_mono Phi hpt
  rw [tableLawExp_add_const, tableLawExp_permMean_comm] at h1
  have h2 :
      permMean (fun s : Equiv.Perm State =>
        tableLawExp Phi (fun i =>
          mean (fun c' : Bank.Coins =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platform contents_exact     htz
                (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
                wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive
                (camp (publicSchedule (sched i)) (aux i)) 0
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) =
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platform contents_exact     htz
                (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi)
                wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := withholdDeadOwn RP.base.allowed RP.base.allowedDecidable effLive
                (camp (publicSchedule (sched i)) (aux i)) 0
              let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ())
                (own (publicSchedule (sched i)) (aux i)) () A'
              let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
              let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
              let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
              let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls (rest i) wallet_s
              witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s
                (witnessAdversaryFirst RPL_s Env realSourceParser () x0 Cmod_s
                  (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c'))
            else 0))) := by
    congr 1; funext s
    exact tableLawExp_mean_comm Phi _
  rw [h2, add_comm] at h1
  exact h1

end AspisRRPage

#check @AspisRRPage.redirect_resistance_page_table
#check @AspisRRPage.redirect_resistance_page_compiled
#check @AspisRRPage.redirect_resistance_page_averaged_public_aux

#print axioms AspisRRPage.redirect_resistance_page_table
#print axioms AspisRRPage.redirect_resistance_page_compiled
#print axioms AspisRRPage.redirect_resistance_page_averaged_public_aux
