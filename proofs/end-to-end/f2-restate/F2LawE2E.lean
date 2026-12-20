import F2LawConcrete

/-! Specialize the keyed redirect theorem to the concrete draw law and evaluated witness game. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Law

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

open AspisE2E.F2HOne AspisE2E.F2KeyedE2EConstructed
open AspisRR.Indep AspisRR.RealAssemble

/-- This keeps the original redirect event and numeric bound. The draw law, handed
statements, candidates, witness advantage identity and one-candidate proof are
supplied here. The remaining simulation and cryptographic premises concern these
specific observations. -/
theorem e2e_redirect_resistance_keyed_law_route (shared : Bool) {I S UA W Aux : Type}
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
    (NU : Nat) (key : I → Fin NU → Key) :
    let L := drawLaw sched rest b dom
    let obs := observe Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz A_avail rngCap
      initial simInitial cost charges exposed D d0 x0 interp hok own camp hdistinct hreturned hwt het hmu hnu
    let handed := fun s c' ω => (obs s c' ω).handed
    let cands := fun s c' ω => (obs s c' ω).cands
    ∀
    (hHon : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      ∀ u ∈ (handed s c' ω).filterMap AspisRREnv.realSourceParser.parse,
        ∃ j, ∃ salt : Key, u.nullifier = R0P.nullifierHash (key ω.1 j) salt)
    (RAux RReq RTbl RJ : Fin NU → Type)
    (raux : Equiv.Perm State → Bank.Coins → ∀ u, (Σ i, TapeDraw sched i) → RAux u)
    -- the constructed reduction of user `u`: its data (F2Reduction.RedData) and the public answers of the draw
    (RD : Equiv.Perm State → Bank.Coins → ∀ u, RedData (RAux u) (RReq u) (RTbl u) (RJ u))
    (pubAns : Equiv.Perm State → Bank.Coins → ∀ u, (Σ i, TapeDraw sched i) → RReq u → Option AspisRR.Public)
    (NPre QA QP ne NH : Nat) (hQsum : NPre + QA ≤ QP)
    -- Retain the counted adversary and extractor correspondence.
    (hReal : ∀ s c' u, ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      cands s c' ω = (RD s c' u).realCands (raux s c' u ω) (pubAns s c' u ω))
    -- Retain the public answer factorization.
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
    (collFound : Equiv.Perm State → Bank.Coins → (Σ i, TapeDraw sched i) → Prop)
    (hCollRed : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) → collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigmaD Phi (L s c')).mass (QP + 8000 * ne + NH) epsP2Coll
      (collFound s c'))
    -- the plan's range (Q8): N_U <= 2^32, Q_P and N_hon <= 2^112, e <= 2^20 extractor calls
    (hNU : NU ≤ 2 ^ 32) (hQP : QP ≤ 2 ^ 112) (hne : ne ≤ 2 ^ 20) (hNH : NH ≤ 2 ^ 112),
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
  intro L obs handed cands hHon RAux RReq RTbl RJ raux RD pubAns NPre QA QP ne NH hQsum
    hReal hFac hpre hadv hext hUnif hROM collFound hCollRed hCR hNU hQP hne hNH
  exact e2e_redirect_resistance_keyed_constructed_route shared
    Phi sched hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact
    reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
    htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty
    cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny
    ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom hm_len hinit_sim
    hc1 inst dc lc calls NU key L handed cands
    (witness_mass Phi sched hnonempty aux availState ioOk ioNext s0 contents_exact htz A_avail rngCap
      initial simInitial cost charges exposed D d0 x0 interp hok own camp hdistinct hreturned hwt het hmu hnu rest b dom)
    hHon (fun s c' ω _ => (obs s c' ω).one) RAux RReq RTbl RJ raux RD pubAns
    NPre QA QP ne NH hQsum hReal hFac hpre hadv hext hUnif hROM collFound hCollRed hCR hNU hQP hne hNH

theorem e2e_redirect_resistance_keyed_law : type_of% (@e2e_redirect_resistance_keyed_law_route false) := @e2e_redirect_resistance_keyed_law_route false

/-- Original keyed event and bound with a row-independent non-witness calculation. -/
theorem e2e_redirect_resistance_keyed_law_shared : type_of% (@e2e_redirect_resistance_keyed_law_route true) := @e2e_redirect_resistance_keyed_law_route true

#print axioms e2e_redirect_resistance_keyed_law
#print axioms e2e_redirect_resistance_keyed_law_shared

end AspisE2E.F2Law
end
