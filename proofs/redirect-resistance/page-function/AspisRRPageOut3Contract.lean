import AspisRRPageOut3Final7
import AspisRRPageOut3ContractShape

/-!
# AspisRRPageOut3Contract: the `kLive = 7` wallet headlines in contract shape

Each theorem has exactly the hypotheses of the corresponding `AspisRRPageOut3Final7` headline plus
`schedule.length ≤ 2^20` (resp. the same for every schedule in the support of `Phi`),
`simInitial.nonces.length ≤ 2^32` and `1 ≤ b.calls`; (seen s0).card ≤ 2^80 is already a premise
(`hseen0`).  The additive error `walletExplicitError7 + 35·calls·capMax·pfMass` of the headline is
bounded by `(work + submissions + calls) / 2^100` by `walletTotalError7_contract_shape`; the
`permMean` witness term is left exactly as in the headline.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Contract

open AspisRRPageOut3Final7

open Classical
open scoped BigOperators
open V1Close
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
open PTOP.R2L.FixWrap PTOP.R2L.Fix31Live PTOP.R2L.Fix32 PTOP.R2L.Fix32Core
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign ManySpend.RplPrem
open ManySpend.RrFinalM2 ManySpend.RrFix ManySpend.Quick.AllSlots
open HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealKSBridge AspisRR.BlitzEvent AspisRR.BlitzBoundary
open AspisRR.TableRoot AspisRR.TableGlue AspisRREnv
open AspisRR.TableEnv (modelEnvT)
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass AspisWX
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage
open AspisRRAvgDom AspisRRFastDec AspisRRAux
open AspisRRPageOut
open AspisRRPageOut2 (real_rare_union_mass_pageout2)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit)
open AspisRRPageOut2Call (pageOutMaskWrap2 pageOutMaskWrap2_inClass)
open AspisRRPageOut3Call (Fwallet walletPostReply walletPostProg
  evalProgram_walletPostProg queries_walletPostProg_le
  fnLog_wallet_redirect_iff_allSlots_of_keysFresh_nz
  freshNonDeadPairs)
open AspisRRPageOut3FreshSim (callerFreshLiveBelow_pageOutMaskWrap2)
open AspisRRPageOut3PrepProg (walletPostProg7 evalProgram_walletPostProg7 queries_walletPostProg7_le)
open AspisRRPageOut3Sim7 (redirect_resistance_table_wallet_7_of_pf)
open AspisRRPageOut3Sim7Inv (walletPostProg7_freshNonDead_le_42 callerFreshLive_pageOutMaskWrap2_7_of_no_pf)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConvW5 (rustVerdict)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisBlitzRustBad (circleCeiling)

attribute [-instance] Subtype.instDecidableEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication Finset.univ Fintype.card
theorem redirect_resistance_wallet7_contract_route (shared : Bool) {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
    (hm_len : (if shared then 1 else schedule.length) ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  intros
  have hshape := AspisRRPageOut3ContractShape.walletTotalError7_contract_shape b (if shared then 1 else schedule.length)
    (initial.nonces.length + simInitial.nonces.length) (seen s0).card hw hs hc1 hc hm_len (by rw [hinitEmpty, List.length_nil, zero_add]; exact hinit_sim) hseen0
  have h : _ ≤ _ := AspisRRPageOut3Final7.redirect_resistance_wallet7_table_route shared schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort side initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hrowsTag hearly hsuff hw hs hc hA hdom
  refine le_trans h ?_
  exact add_le_add hshape (le_refl _)

theorem redirect_resistance_wallet7_contract_compiled_route (shared : Bool) {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
    (hm_len : (if shared then 1 else schedule.length) ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  intros
  have hshape := AspisRRPageOut3ContractShape.walletTotalError7_contract_shape b (if shared then 1 else schedule.length)
    (initial.nonces.length + simInitial.nonces.length) (seen s0).card hw hs hc1 hc hm_len (by rw [hinitEmpty, List.length_nil, zero_add]; exact hinit_sim) hseen0
  have h : _ ≤ _ := AspisRRPageOut3Final7.redirect_resistance_wallet7_compiled_route shared schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned hmu hnu hearly htg hg4 rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hw hs hc hA hdom
  refine le_trans h ?_
  exact add_le_add hshape (le_refl _)

theorem redirect_resistance_wallet7_contract_averaged_public_aux_route (shared : Bool) {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
    (hm_len : ∀ i ∈ Phi.weights.map Prod.fst, (if shared then 1 else (sched i).length) ≤ 2 ^ 20)
    (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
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
  intros
  have h : _ ≤ _ := AspisRRPageOut3Final7.redirect_resistance_wallet7_averaged_public_aux_route shared Phi sched hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom
  refine le_trans h ?_
  refine add_le_add ?_ (le_refl _)
  calc tableLawExp Phi (fun i =>
        walletExplicitError7 b (if shared then 1 else (sched i).length) (initial.nonces.length + simInitial.nonces.length)
          (seen s0).card) +
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)
      = tableLawExp Phi (fun i =>
        walletExplicitError7 b (if shared then 1 else (sched i).length) (initial.nonces.length + simInitial.nonces.length)
          (seen s0).card +
        ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) :=
        (tableLawExp_add_const Phi _ _).symm
    _ ≤ tableLawExp Phi (fun _ => ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100)) :=
        tableLawExp_mono Phi (fun i hi =>
          AspisRRPageOut3ContractShape.walletTotalError7_contract_shape b (if shared then 1 else (sched i).length)
            (initial.nonces.length + simInitial.nonces.length) (seen s0).card hw hs hc1 hc (hm_len i hi) (by rw [hinitEmpty, List.length_nil, zero_add]; exact hinit_sim) hseen0)
    _ = ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) := expectation_const Phi _


theorem redirect_resistance_wallet7_contract {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
    -- Prover stdlib rows (no PlatformWord64; no AtomicCounter*; no ProgressSink*; no mapId/mapRow/hmapQ/hmap)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (side : Multi.ScheduleSide (compiledRows schedule) fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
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
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry side initial simInitial
      cost charges (payloadSerializer compactProofVecOfPublication) exposed D d0 pad rest own
      (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry side initial simInitial
          cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
    (hm_len : schedule.length ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_contract_route false
      schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned htg hg4 rngCap avail havBelow havFail failure dupAbort side initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hrowsTag hearly hsuff hw hs hc hA hdom hm_len hinit_sim hc1

theorem redirect_resistance_wallet7_contract_compiled {S UA W : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ (i : Fin schedule.length) (k : Fin 8),
      ((schedule[i.val]'i.isLt).effects.data k.val).available = A_avail k.val)
    (haw : ∀ (i : Fin schedule.length) m k, (schedule[i.val]'i.isLt).effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, (schedule[i.val]'i.isLt).effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 (schedule[i.val]'i.isLt).payment (schedule[i.val]'i.isLt).compiled)
    (hmu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.mu = walletMu)
    (hnu : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.nu = walletNu)
    (hearly : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ i : Fin schedule.length, (schedule[i.val]'i.isLt).effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      (schedule[i.val]'i.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k 0 = A_avail k.val 0)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : Fin b.calls → State)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
        walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
      initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
      D d0 pad rest own (pageOutBudget b)
      (pageOutMaskWrap2 (walletPostProg7Map) schedule fallback
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowed
        (MultiTable.provider (compiledRows schedule) fallback entry
          (finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
            walletMu walletNu hmu hnu wallet_product 0 (le_refl 0))
          initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed).base.allowedDecidable
        rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)) ⊆ dom)
    (hm_len : schedule.length ≤ 2 ^ 20) (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let rows := compiledRows schedule
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz returned haw hae
      walletMu walletNu hmu hnu wallet_product 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let A' := pageOutMaskWrap2 (walletPostProg7Map) schedule fallback RP.base.allowed RP.base.allowedDecidable
      rngCap (aCap A_avail) ioOk ioNext A 0 (availState s0)
    let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls rest base program
    lawPage.mass (fun d => IdxRedirectContract realSourceParser
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun sd : MultiTable.Seed rows => sd.realCoins)
        (Fwallet schedule fallback stStore avail failure dupAbort)
        (fun _ _ => ()) (pubOfIdx d0) rustVerdict own (0, s0) () A d)) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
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
              (extFast (ManySpend.RplPrem.toInput rustParser) D interp hok c')))) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_contract_compiled_route false
      schedule fallback entry distinct stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail haw hae returned hmu hnu hearly htg hg4 rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own b dom base program A ContractAny ContractReserve hw hs hc hA hdom hm_len hinit_sim hc1

theorem redirect_resistance_wallet7_contract_averaged_public_aux {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (sched : I → List CompiledPayment)
    (hnonempty : ∀ i : I, 0 < (sched i).length)
    (aux : I → Aux)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → UA) (ioOk : UA → Bool) (ioNext : UA → UA)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (s0 : S)
    (hseen0 : (seen s0).card ≤ 2 ^ 80)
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
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (A_avail : Nat → Fin 16 → Bool)
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) (k : Fin 8),
      (((sched i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ idx (k : Fin 8), k.val < rngCap idx → avail idx k 0 = A_avail k.val 0)
    (havFail : ∀ idx (h : rngCap idx < 8), avail idx ⟨rngCap idx, h⟩ 0 = false)
    (failure : I → Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (initial simInitial : WalletStore)
    (hinitEmpty : initial.nonces = [])
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : AspisRRPage.RplWire → List Bytes)
    (D : LiteralByteProtocol.Decoder) (d0 pad : Input)
    (x0 : AspisRR.Public)
    (interp : _root_.Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows (sched i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin (sched i).length => (compiledRows (sched i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      I3.CompileReturn32 ((sched i)[j.val]'j.isLt).payment ((sched i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) m k,
      ((sched i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin (sched i).length) q,
      ((sched i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin (sched i).length,
      ((sched i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      ((sched i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      ((sched i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule (sched i)) (aux i)) b (camp (publicSchedule (sched i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows (sched i)
      let fb := fixedFallback (sched i).length (hnonempty i)
      let en := fixedEntry (sched i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule (sched i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)) ⊆ dom)
    (hm_len : ∀ i ∈ Phi.weights.map Prod.fst, (sched i).length ≤ 2 ^ 20)
    (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
        :
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows (sched i)
        let fb := fixedFallback (sched i).length (hnonempty i)
        let en := fixedEntry (sched i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => IdxRedirectContract realSourceParser
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0) ≤
      ((b.work + b.submissions + b.calls : ℚ) / (2 : ℚ) ^ 100) +
      permMean (fun s : Equiv.Perm State =>
        mean (fun c' : Bank.Coins =>
          tableLawExp Phi (fun i =>
            if hi : i ∈ Phi.weights.map Prod.fst then
              let rows := compiledRows (sched i)
              let fb := fixedFallback (sched i).length (hnonempty i)
              let en := fixedEntry (sched i).length (hnonempty i)
              let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
              let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
              let side_s := sideTag side0 s
              let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges serialize exposed
              let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
              let A' := pageOutMaskWrap2 (walletPostProg7Map) (sched i) fb RP.base.allowed RP.base.allowedDecidable
                rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule (sched i)) (aux i)) 0 (availState s0)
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
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    redirect_resistance_wallet7_contract_averaged_public_aux_route false
      Phi sched hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom hm_len hinit_sim hc1


end AspisRRPageOut3Contract
#check @AspisRRPageOut3Contract.redirect_resistance_wallet7_contract
#check @AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_compiled
#check @AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_averaged_public_aux

#print axioms AspisRRPageOut3Contract.redirect_resistance_wallet7_contract
#print axioms AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_compiled
#print axioms AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_averaged_public_aux
#print axioms AspisRRPageOut3ContractShape.walletTotalError7_contract_shape
#print axioms AspisRRPageOut3ContractShape.walletTotalError7_linear_bound
