import AspisRRPageOut3Contract
import E2EPoolRRBridge
import F2KeyedWitness
import F2Reduction

/-!
# F2KeyedE2EConstructed — the keyed end-to-end F2 theorem with the per-user reduction constructed

Job gm-f2red, 11 December 2026 (derived from F2KeyedE2E.lean by replacing the simulator binders).
Before: `e2e_redirect_resistance_keyed` takes the simulator `Sim` with premises `hFaith`, `hPh`.  After: it takes the
data `RD` of the constructed reduction (`F2Reduction.RedData.toSim`) and the premises `hReal`, `hFac`, `hpre`, `hadv`, `hext`;
`hFaith` and `hPh` are theorems (`simFaithful_toSim`, `phaseCounts_toSim_le`).  `hWit` and `L` are unchanged premises.  Result record: `docs/end-to-end/F2-RESTATE-RESULT.md`.

`e2e_redirect_resistance_keyed` restates `redirect_resistance_wallet7_contract_averaged_public_aux`
(the honest tape, including the nullifier keys, drawn by the law `Phi` AFTER the attacker is
fixed; the attacker sees only the public schedule and public auxiliary data) with the redirect event
replaced by the end-to-end Pool event `E2EPoolTerminalRedirect` (M-F2-1 bridge), and with the
witness-hardness term replaced by the number `epsB4 N_U N + epsP2Coll N`, `N = Q_P + 8000 e + N_hon`,
under the per-user reduction premises of `F2KeyedWitness.keyed_witness_term_le_phased`.  At
`N_U <= 2^32`, `Q_P, N_hon <= 2^112`, `e <= 2^20`, `n <= 2^20` every term is a multiple of `2^-100`:
`(work + submissions + calls + (N+1)/2^115 + 3N/2^34) / 2^100`.

Scope: the honest instruction list `sched i` is drawn by `Phi` independently of the oracle (honest
users are random but NOT adaptive to the chain state the attacker steers); see the result record for
why the adaptive case is open (the m-linear union bounds over the table, called rows).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2KeyedE2EConstructed

open AspisRRPageOut3Final7 AspisRRPageOut3Contract
open AspisE2E.WitnessHardnessN1 AspisE2E.F2WitnessIdeal AspisE2E.F2Keyed AspisE2E.F2Reduction
open AspisE2E.IdealKeyRecovery (qs)
open AspisE2E.UtxoConservation (epsP2Coll)
open ManySpend.RrFinalM2 (tableLawExp)
open AspisR1.SpendRelation (Wspend)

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
theorem e2e_redirect_resistance_keyed_constructed_route (shared : Bool) {I S UA W Aux : Type}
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
    -- M-F2-1 Pool side: the Pool runtime instance, the account cell maps of the CPI row, and the
    -- Pool terminal instructions of the run (any function of the draw)
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (calls : ∀ i : I, HonestCall.Draw Unit Bytes State (MultiTable.Seed (compiledRows (sched i))) →
      List (AspisE2E.PoolRR.PoolTerminalCall R))
    -- M-F2-3 witness side: the joint law "tape, then run", the honest keys of the tape, the handed
    -- statements and the candidates of the witness game of each draw
    (NU : Nat) (key : I → Fin NU → Key) {D' : I → Type}
    (L : Equiv.Perm State → Bank.Coins → ∀ i, Law (D' i))
    (handed : Equiv.Perm State → Bank.Coins → (Σ i, D' i) → List AspisRR.Public)
    (cands : Equiv.Perm State → Bank.Coins → (Σ i, D' i) → List (AspisRR.Public × Wspend))
    (hWit : ∀ (s : Equiv.Perm State) (c' : Bank.Coins), ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      (
                  let rows := compiledRows (sched i)
                  let fb := fixedFallback (sched i).length (hnonempty i)
                  let en := fixedEntry (sched i).length (hnonempty i)
                  let side0 := finite_compiled_schedule_side (sched i) fb en (hdistinct i hi)
                    platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
                    (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
                  let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
                  let side_s := sideTag side0 s
                  let RPL_s := MultiRpl.provider rows fb en side_s initial simInitial cost charges (payloadSerializer compactProofVecOfPublication) exposed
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
      ) = (L s c' i).mass (fun d => AspisRR.RealDeliveredB.WitnessWinAnyX AspisRREnv.realSourceParser
        AspisRR.RealKSBridge.RelS (handed s c' ⟨i, d⟩) (cands s c' ⟨i, d⟩)))
    (hHon : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      ∀ u ∈ (handed s c' ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω.1 j) salt)
    (hOne : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      (cands s c' ω).length ≤ 1)
    (RAux RReq RTbl RJ : Fin NU → Type)
    (raux : Equiv.Perm State → Bank.Coins → ∀ u, (Σ i, D' i) → RAux u)
    -- the constructed reduction of user `u`: its data (F2Reduction.RedData) and the public answers of the draw
    (RD : Equiv.Perm State → Bank.Coins → ∀ u, RedData (RAux u) (RReq u) (RTbl u) (RJ u))
    (pubAns : Equiv.Perm State → Bank.Coins → ∀ u, (Σ i, D' i) → RReq u → Option AspisRR.Public)
    (NPre QA QP ne NH : Nat) (hQsum : NPre + QA ≤ QP)
    -- hReal: the candidate list of the draw IS the evaluation of the reduction's adversary tree and
    -- extractor against the real key derivation and the draw's public answers (definition of the game)
    (hReal : ∀ s c' u, ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      cands s c' ω = (RD s c' u).realCands (raux s c' u ω) (pubAns s c' u ω))
    -- hFac: THE MISSING LEMMA (M-F2-6): the public answers of the draw are computed from the
    -- challenge (ownerKey, nullifiers of the reduction's salts) and key-independent data alone
    (hFac : ∀ s c' u, ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      pubAns s c' u ω = (RD s c' u).ans (raux s c' u ω) ((RD s c' u).table (raux s c' u ω) (key ω.1 u)))
    (hpre : ∀ s c' u a pk nfs (F : Key × Option Key → Key),
      (qs F ((RD s c' u).pre a pk nfs)).length ≤ NPre)
    (hadv : ∀ s c' u a (O : RReq u → Option AspisRR.Public) (F : Key × Option Key → Key),
      (((RD s c' u).adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ s c' u r (F : Key × Option Key → Key), (qs F ((RD s c' u).ext r)).length ≤ 8000 * ne)
    (hUnif : ∀ s c' u, KeyUniformIndep (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u))
    (hROM : ∀ s c' u, KDFRandomOracle (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u)
      ((RD s c' u).toSim).toQAlg)
    (collFound : Equiv.Perm State → Bank.Coins → (Σ i, D' i) → Prop)
    (hCollRed : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) → collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigmaD Phi (L s c')).mass (QP + 8000 * ne + NH) epsP2Coll
      (collFound s c'))
    -- the plan's range (Q8): N_U <= 2^32, Q_P and N_hon <= 2^112, e <= 2^20 extractor calls
    (hNU : NU ≤ 2 ^ 32) (hQP : QP ≤ 2 ^ 112) (hne : ne ≤ 2 ^ 20) (hNH : NH ≤ 2 ^ 112)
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
        lawPage.mass (fun d => AspisE2E.PoolRR.E2EPoolTerminalRedirect inst dc lc d0 d.oracle (calls i d)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet (sched i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule (sched i)) (aux i)) (0, s0) ()
            (camp (publicSchedule (sched i)) (aux i)) d))
      else 0)

      ≤ ((b.work + b.submissions + b.calls : ℚ) +
        ((((QP + 8000 * ne + NH : Nat) : ℚ) + 1) / 2 ^ 115 +
          3 * ((QP + 8000 * ne + NH : Nat) : ℚ) / 2 ^ 34)) / (2 : ℚ) ^ 100 := by

  intros
  have hAvg := AspisRRPageOut3Contract.redirect_resistance_wallet7_contract_averaged_public_aux_route shared Phi sched hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8 A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom hm_len hinit_sim hc1
  dsimp only at hAvg
  have hN : QP + 8000 * ne + NH ≤ 2 ^ 114 := N_le_pow QP ne NH hQP hne hNH
  have hrange := witness_term_at_range NU (QP + 8000 * ne + NH) hNU hN
  refine le_trans (keyed_final Phi _ _ _ _ (epsB4 NU (QP + 8000 * ne + NH) + epsP2Coll (QP + 8000 * ne + NH))
    (tableLawExp_mono Phi ?mono) hAvg ?hW) ?arith
  · intro i hi
    simp only [dif_pos hi]
    exact AspisE2E.PoolRR.e2e_pool_redirect_mass_le inst dc lc D d0 ContractAny _ (calls i) _
  · exact keyed_witness_term_le_phased Phi _ L handed cands
      (by
        intro s c' i hi
        beta_reduce
        rw [dif_pos hi]
        exact hWit s c' i hi)
      NU key hHon hOne RAux (fun u => RJ u × List AspisRR.Public) (fun _ => List (AspisRR.Public × Wspend))
      raux (fun s c' u => (RD s c' u).toSim) QP ne NH
      (fun s c' u => simFaithful_toSim _ _ _ _ (RD s c' u) (pubAns s c' u) (hReal s c' u) (hFac s c' u))
      (fun s c' u => phaseCounts_toSim_le (RD s c' u) NPre QA QP (8000 * ne) NH hQsum
        (hpre s c' u) (hadv s c' u) (hext s c' u))
      hUnif hROM collFound hCollRed hCR
  · have hsplit := add_div ((b.work + b.submissions + b.calls : ℚ))
      ((((QP + 8000 * ne + NH : Nat) : ℚ) + 1) / 2 ^ 115 + 3 * ((QP + 8000 * ne + NH : Nat) : ℚ) / 2 ^ 34)
      ((2 : ℚ) ^ 100)
    linarith [hrange, hsplit]

theorem e2e_redirect_resistance_keyed_constructed : type_of% (@e2e_redirect_resistance_keyed_constructed_route false) := @e2e_redirect_resistance_keyed_constructed_route false

/-- Original keyed event and bound with a row-independent non-witness calculation. -/
theorem e2e_redirect_resistance_keyed_constructed_shared : type_of% (@e2e_redirect_resistance_keyed_constructed_route true) := @e2e_redirect_resistance_keyed_constructed_route true

#print axioms e2e_redirect_resistance_keyed_constructed
#print axioms e2e_redirect_resistance_keyed_constructed_shared

end AspisE2E.F2KeyedE2EConstructed
end
