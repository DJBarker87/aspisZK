import PvFinalTheorem
import R2LPAllSatRows

/-!
# PvFinalSat — Two-Real-Payments Exhibited Forms of `PvFinal.privacy_rust_page_final`

Instantiates the unified five-fix privacy theorem `PvFinal.privacy_rust_page_final` on the two
concrete compiled real payments `[allSlotsSatWithdrawal, allSlotsSatTransfer]` (`R2LPAllSatRows`),
leaving ZERO payment hypotheses, ZERO `KeysProduct55`/`walletKeys`, ZERO `hres_agree`, ZERO
`domain_new`, and ZERO assumed post-processing query caps:
1. `PvFinal.privacy_two_exhibited_payments_final_inMemoryStore`: Rust `InMemoryStateOnlyMaskNonceStore`
   (`inMemoryPairKeyStore`), ZERO store/FS assumptions, exact simulated side
   `postPExecutionObs RPq env pubOf (pubPostFn platform U' fallback) .simulated () C' d`.
2. `PvFinal.privacy_two_exhibited_payments_final_nonceLedger_simFs`: emitted Aeneas
   `NonceLedger<SimFsState>` under `simLedgerFs ioOk` for BOTH `ioOk = true` (healthy FS,
   arbitrary per-call `callLive`) AND `ioOk = false` (fallible partial-file-burning FS).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PvFinal

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Final PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication
  PTOP.R2L.FixStore.emittedQuickCampaignObsStore

private abbrev Wire := ManySpend.AttSampler.Wire

/-- **Two-Real-Payments Exhibited Final Privacy Theorem (`inMemoryPairKeyStore`)**:
Combines ALL FIVE fixes on the two concrete exhibited payments
`[allSlotsSatWithdrawal, allSlotsSatTransfer]`:
- emitted `client-quick` prover + emitted `NonDegenerateCheck`,
- observer `C' : PostCampaign` sees ONLY `pubPostFn` (`one_tx::pack` + `one_tx::verify_unobserved`
  + `PROOF_BYTES` + 688B prefix; query cap `≤ 1,526` PROVED on emitted code),
- `inMemoryPairKeyStore` (ZERO store/FS assumptions, ZERO `hres_agree`),
- real `upload.rs` ROM wallet keys (`uploadCampaignLaw`, `dupAbort = true`; ZERO `KeysProduct55`),
- pure-allocation `FixClosure.Stage4AllocSuccess` (ZERO `domain_new`),
- ZERO payment hypotheses remaining,
- exact simulated side `postPExecutionObs RPq env pubOf (pubPostFn ...) .simulated () C' d`,
- headline bound `((q + k + n + p : Nat) : ℚ) / 2^100`. -/
theorem privacy_two_exhibited_payments_final_inMemoryStore
    -- Platform & adopted / new Rust stdlib & zeroize rows
    (std : StdRows3)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Pure host allocation success (no domain_new)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Concrete campaign & store parameters
    (e1 e2 ownEffects : Compile.SourceEffects)
    (s0 : Store) (hs0 : s0.length ≤ 2^80)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((allSlotsSatRows std e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std e1 e2
    let c0 := allSlotsSatWithdrawal std e1
    let h0 := allSlotsSatRows_h0 std e1 e2
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_returned std e1 e2) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_weights_total std e1 e2) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_evaluation_total std e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std e1 e2) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn std.platformW U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
      (fun _ _ => true)
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel
        s0 inMemoryPairKeyStore (fun _ _ _ => true) failure true std.platformW env C' d)))
      (L_ideal.mass (fun d => test (postPExecutionObs RPq env pubOf f .simulated () C' d))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_rust_page_final_inMemoryStore
    (allSlotsSatRows std e1 e2)
    (allSlotsSatWithdrawal std e1)
    (allSlotsSatRows_h0 std e1 e2)
    (allSlotsSatRows_hdistinct std e1 e2)
    std.platformW mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted std.branch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    s0 hs0 hAlloc57 halloc havail8
    (allSlotsSatRows_weights_total std e1 e2)
    (allSlotsSatRows_evaluation_total std e1 e2)
    (allSlotsSatRows_returned std e1 e2)
    (fun _ _ => true) (allSlotsSatRows_hA std e1 e2)
    (allSlotsSatRows_heg std e1 e2)
    (allSlotsSatRows_htg std e1 e2)
    (allSlotsSatRows_hg4 std e1 e2)
    (allSlotsSatRows_hmu std e1 e2)
    (allSlotsSatRows_hnu std e1 e2)
    failure ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program
    C' hclass' test

/-- **Two-Real-Payments Exhibited Final Privacy Theorem (Emitted `NonceLedger<SimFsState>`)**:
Instantiates `PvFinal.privacy_rust_page_final_nonceLedger` on the two exhibited payments
`[allSlotsSatWithdrawal, allSlotsSatTransfer]` with the emitted Aeneas `NonceLedger<SimFsState>`
under `simLedgerFs ioOk`, covering BOTH `ioOk = true` (healthy FS, arbitrary per-call `callLive`)
and `ioOk = false` (fallible partial-file-burning FS), with real `upload.rs` ROM keys, emitted
`client-quick` `NonDegenerateCheck`, proved `pubPostFn` (`≤ 1,526`), and pure-allocation
`FixClosure.Stage4AllocSuccess`. -/
theorem privacy_two_exhibited_payments_final_nonceLedger_simFs
    (std : StdRows3)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    -- Emitted reservation_name totality & injectivity (for SimFsState filename → nonce map)
    (hresName : ∀ n : Array U8 32#usize, ∃ fn, reservation_name n = ok fn)
    (hresInj : ∀ n1 n2 : State, ∀ fn,
      reservation_name (PTOP.R2L.sourceState n1) = ok fn →
      reservation_name (PTOP.R2L.sourceState n2) = ok fn → n1 = n2)
    (ioOk : Bool)
    (l0 : NonceLedger SimFsState Unit SimFsErr SimFsErr)
    (hl0 : (Finset.univ.filter fun n : State => ∃ fn ∈ l0.fs, reservation_name (PTOP.R2L.sourceState n) = ok fn).card ≤ 2^80)
    -- Pure host allocation success (no domain_new)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    -- Campaign parameters
    (e1 e2 ownEffects : Compile.SourceEffects)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → avail i = fun _ _ => true)
    (havDead : ∀ i, callLive i = false → avail i 0 = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (ownWallet : WalletStore)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable
      ((allSlotsSatRows std e1 e2).map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (base program : Fin n → State)
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (hclass' : CBoundedPost C' q k n p)
    (test : Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) → Prop) :
    let U := allSlotsSatRows std e1 e2
    let c0 := allSlotsSatWithdrawal std e1
    let h0 := allSlotsSatRows_h0 std e1 e2
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct
      std.platformW (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_returned std e1 e2) _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_weights_total std e1 e2) _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck
        (allSlotsSatRows_evaluation_total std e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletMu (allSlotsSatRows_hmu std e1 e2) _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck
        PTOP.Satisfier.walletNu (allSlotsSatRows_hnu std e1 e2) _ (anyTable_mem U' i))
      PTOP.Satisfier.wallet_product 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let pubOf : Unit → ManySpend.Request → AspisRR.Public := fun _ r => r.publicInput
    let f := pubPostFn std.platformW U' fallback
    let C := compilePost pubOf env.contextStep f pubFinishQueries C' ()
    let effLive : Nat → Bool := fun i => callLive i && ioOk
    let C_live := skipDeadCalls effLive C 0
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore
      (fun _ _ => true)
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let ownLaw := ManySpend.PublicSampler.tapeLaw
      (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu side.keys) p
    let Dbig := randCarrier attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    let L_upload := uploadCampaignLaw (WireMulti.protocols rows) Dbig n p outside tailSeed base program ownLaw
    let L_ideal := randCampaignLaw attAdapter rows fallback entry blankStore blankStore cost charges serialize exposed
      env n p outside tailSeed C_live side rel ownLaw
    distributionDistance
      (L_upload.mass (fun d => test (emittedClientQuickCampaignObsStorePost U' fallback entry rel l0
        (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore (simLedgerFs ioOk))
        avail failure true std.platformW env C' d)))
      (L_ideal.mass (fun d => test (projectObs pubOf f pubFinishQueries ()
        (reinsertDeadCalls C effLive 0 (pobservation (pexecution RPq env .simulated () C_live d)))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_rust_page_final_nonceLedger
    (allSlotsSatRows std e1 e2)
    (allSlotsSatWithdrawal std e1)
    (allSlotsSatRows_h0 std e1 e2)
    (allSlotsSatRows_hdistinct std e1 e2)
    std.platformW mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted std.branch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    (simLedgerFs ioOk) id
    (fun f => Finset.univ.filter fun n : State => ∃ fn ∈ f, reservation_name (PTOP.R2L.sourceState n) = ok fn)
    ioOk (simLedgerFs_e2 ioOk hresName hresInj) l0 hl0
    hAlloc57 halloc havail8
    (allSlotsSatRows_weights_total std e1 e2)
    (allSlotsSatRows_evaluation_total std e1 e2)
    (allSlotsSatRows_returned std e1 e2)
    (fun _ _ => true) (allSlotsSatRows_hA std e1 e2)
    (allSlotsSatRows_heg std e1 e2)
    (allSlotsSatRows_htg std e1 e2)
    (allSlotsSatRows_hg4 std e1 e2)
    (allSlotsSatRows_hmu std e1 e2)
    (allSlotsSatRows_hnu std e1 e2)
    callLive avail havLive havDead failure
    ownWallet ownEffects cost charges exposed D q k n p hn1 hn outside tailSeed base program
    C' hclass' test

#print axioms privacy_two_exhibited_payments_final_inMemoryStore
#print axioms privacy_two_exhibited_payments_final_nonceLedger_simFs

end PvFinal
end
