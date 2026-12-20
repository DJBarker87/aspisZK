import F2AverageInstallHeadline

/-! The same Pool redirect bound using the chronological output and
its receipt-built plans in every reduction premise. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisE2E.F2Average
open F2Morning

open AspisE2E.F2Law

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


attribute [local irreducible] scheduleTraceKey drawLaw observe

open F2Night (DeliveryDigest)
open Native (Policy Receipt Tape)

def liveSchedule {I : Type} (H : I → List U8 → DeliveryDigest) (ctrl : Policy)
    (choose : Live.Propose) (horizon : Nat) (hist : List Receipt) (raw : I → Tape horizon)
    (i : I) := Live.rows (Live.output (H i) ctrl choose horizon hist (raw i))

theorem pool_chronological {I S UA W Aux : Type}
    (Phi : HonestCall.Law I)
    (H : I → List U8 → DeliveryDigest) (ctrl : Policy) (choose : Live.Propose)
    (horizon : Nat) (hist : List Receipt) (raw : I → Tape horizon)
    (fallback : Fin (2^20) → PreparedWalletPlan)
    (hnonempty : ∀ i : I, 0 < ((liveSchedule H ctrl choose horizon hist raw) i).length)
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
    (hA_avail : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length) (k : Fin 8),
      ((((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.data k.val).available = A_avail k.val)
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
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (compiledRows ((liveSchedule H ctrl choose horizon hist raw) i))))
    (own : List TypedPublic → Aux → Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (camp : List TypedPublic → Aux → OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (base program : I → Fin b.calls → State)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hdistinct : ∀ i ∈ Phi.weights.map Prod.fst,
      Function.Injective (fun j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length => (compiledRows ((liveSchedule H ctrl choose horizon hist raw) i) j).publicInput))
    (hreturned : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length,
      I3.CompileReturn32 (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).payment (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).compiled)
    (hwt : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length) m k,
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.allocateWeights m k = true)
    (het : ∀ i ∈ Phi.weights.map Prod.fst, ∀ (j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length) q,
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.allocateEvaluation q = true)
    (hmu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length,
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.mu = walletMu)
    (hnu : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length,
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.nu = walletNu)
    (hguards : ∀ i ∈ Phi.weights.map Prod.fst, ∀ j : Fin ((liveSchedule H ctrl choose horizon hist raw) i).length,
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.earlyGuard = realModelEarlyGuard ∧
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.traceGuard = realModelTraceGuard ∧
      (((liveSchedule H ctrl choose horizon hist raw) i)[j.val]'j.isLt).effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20)
    (hC : ∀ i ∈ Phi.weights.map Prod.fst,
      OwnInClass (own (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)) b (camp (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)))
    (hdom : ∀ i (hi : i ∈ Phi.weights.map Prod.fst),
      let rows := compiledRows ((liveSchedule H ctrl choose horizon hist raw) i)
      let fb := fixedFallback ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
      let en := fixedEntry ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
      let side0 := finite_compiled_schedule_side ((liveSchedule H ctrl choose horizon hist raw) i) fb en (hdistinct i hi)
        platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
        (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
      let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed
      idxTableCarrier rows fb en side0 initial simInitial cost charges
        (payloadSerializer compactProofVecOfPublication) exposed D d0 pad (rest i)
        (own (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)) (pageOutBudget b)
        (pageOutMaskWrap2 (walletPostProg7Map) ((liveSchedule H ctrl choose horizon hist raw) i) fb RP.base.allowed RP.base.allowedDecidable
          rngCap (aCap A_avail) ioOk ioNext (camp (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)) 0 (availState s0)) ⊆ dom)
    (hm_len : ∀ i ∈ Phi.weights.map Prod.fst, ((liveSchedule H ctrl choose horizon hist raw) i).length ≤ 2 ^ 20)
    (hinit_sim : simInitial.nonces.length ≤ 2 ^ 32)
    (hc1 : 1 ≤ b.calls)
    -- M-F2-1 Pool side: the Pool runtime instance, the account cell maps of the CPI row, and the
    -- Pool terminal instructions of the run (any function of the draw)
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells)
    (calls : ∀ i : I, HonestCall.Draw Unit Bytes State (MultiTable.Seed (compiledRows ((liveSchedule H ctrl choose horizon hist raw) i))) →
      List (AspisE2E.PoolRR.PoolTerminalCall R)) :

    ∀ (A J : Fin (2^20) → Type)
      (extra : Equiv.Perm State → Bank.Coins → ∀ u, I → A u)
      (adv : Equiv.Perm State → Bank.Coins → ∀ u, WalletBuilderAux dom b.calls (A u) →
        F2Reduction.Inter F2Fac.Query AspisRR.Public (J u))
      (ext : Equiv.Perm State → Bank.Coins → ∀ u, J u × List AspisRR.Public →
        F2WitnessIdeal.KQ (List (AspisRR.Public × Wspend))),
    let NU : Nat := 2 ^ 20
    let key := scheduleTraceKey (liveSchedule H ctrl choose horizon hist raw) hnonempty
    let L := drawLaw (liveSchedule H ctrl choose horizon hist raw) rest b dom
    let obs := observe Phi (liveSchedule H ctrl choose horizon hist raw) hnonempty aux availState ioOk ioNext s0 contents_exact htz A_avail rngCap
      initial simInitial cost charges exposed D d0 x0 interp hok own camp hdistinct hreturned hwt het hmu hnu
    let cands := fun s c' ω => (obs s c' ω).cands
    let actual := fun (s : Equiv.Perm State) (w : Σ i, TapeDraw (liveSchedule H ctrl choose horizon hist raw) i) =>
      if hi : w.1 ∈ Phi.weights.map Prod.fst then
        let i := w.1
        let fb := fixedFallback ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
        let en := fixedEntry ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side ((liveSchedule H ctrl choose horizon hist raw) i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi)
          (hwt i hi) (het i hi) walletMu walletNu (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        F2Fac.actual ((liveSchedule H ctrl choose horizon hist raw) i) (hnonempty i) (sideTag side0 s) initial simInitial cost charges
          (payloadSerializer compactProofVecOfPublication) exposed
      else fun _ => none
      let raux := fun s c' u => walletBuilderAux (liveSchedule H ctrl choose horizon hist raw) dom b.calls
        (fun i => (Live.plans (liveSchedule H ctrl choose horizon hist raw) hnonempty H
          (fun j => Live.tag (Live.output (H j) ctrl choose horizon hist (raw j))) fallback u i,extra s c' u i))
      let RD := fun s c' u =>
        (preparedWalletBuilder (fun a : WalletBuilderAux dom b.calls (A u) => a.1.1) (adv s c' u) (ext s c' u)).rd
    ∀ (QA QP ne NH : Nat) (hQsum : QA ≤ QP)
    (hReal : ∀ s c' u, ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      cands s c' ω = (RD s c' u).realCands (raux s c' u ω) (actual s ω))
    (hOuter : ∀ s c' u, KeyUniformIndep Phi (fun i => key i u)
      (fun i => (Live.plans (liveSchedule H ctrl choose horizon hist raw) hnonempty H
          (fun j => Live.tag (Live.output (H j) ctrl choose horizon hist (raw j))) fallback u i,extra s c' u i)))
    (hadv : ∀ s c' u a (O : F2Fac.Query → Option AspisRR.Public) (F : Key × Option Key → Key),
      (((RD s c' u).adv a).kdfQs O F).length ≤ QA)
    (hext : ∀ s c' u r (F : Key × Option Key → Key), (qs F ((RD s c' u).ext r)).length ≤ 8000 * ne)
    (hROM : ∀ s c' u, KDFRandomOracle (Law.sigmaD Phi (L s c')) (fun ω => key ω.1 u) (raux s c' u)
      ((RD s c' u).toSim).toQAlg)
    (collFound : Equiv.Perm State → Bank.Coins → (Σ i, TapeDraw (liveSchedule H ctrl choose horizon hist raw) i) → Prop)
    (hCollRed : ∀ s c', ∀ ω ∈ (Law.sigmaD Phi (L s c')).weights.map Prod.fst,
      RunNullifierCollision ((List.finRange NU).map (key ω.1)) (cands s c' ω) → collFound s c' ω)
    (hCR : ∀ s c', Poseidon2CR4Bound (Law.sigmaD Phi (L s c')).mass (QP + 8000 * ne + NH) epsP2Coll
      (collFound s c'))
    -- the plan's range (Q8): N_U <= 2^32, Q_P and N_hon <= 2^112, e <= 2^20 extractor calls
    (hQP : QP ≤ 2 ^ 112) (hne : ne ≤ 2 ^ 20) (hNH : NH ≤ 2 ^ 112),
    let serialize := payloadSerializer compactProofVecOfPublication
    tableLawExp Phi (fun i =>
      if hi : i ∈ Phi.weights.map Prod.fst then
        let rows := compiledRows ((liveSchedule H ctrl choose horizon hist raw) i)
        let fb := fixedFallback ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
        let en := fixedEntry ((liveSchedule H ctrl choose horizon hist raw) i).length (hnonempty i)
        let side0 := finite_compiled_schedule_side ((liveSchedule H ctrl choose horizon hist raw) i) fb en (hdistinct i hi)
          platformWord_holds (i2_tryReserveContents_of_c contents_exact) htz (hreturned i hi) (hwt i hi) (het i hi) walletMu walletNu
          (hmu i hi) (hnu i hi) wallet_product 0 (le_refl 0)
        let RP := MultiTable.provider rows fb en side0 initial simInitial cost charges serialize exposed
        let lawPage := uploadLawInd (MultiTable.protocols rows) dom b.calls (rest i) (base i) (program i)
        lawPage.mass (fun d => AspisE2E.PoolRR.E2EPoolTerminalRedirect inst dc lc d0 d.oracle (calls i d)
          (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
            (fun sd : MultiTable.Seed rows => sd.realCoins)
            (Fwallet ((liveSchedule H ctrl choose horizon hist raw) i) fb stStore avail (failure i) dupAbort)
            (fun _ _ => ()) (pubOfIdx d0) rustVerdict
            (own (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)) (0, s0) ()
            (camp (publicSchedule ((liveSchedule H ctrl choose horizon hist raw) i)) (aux i)) d))
      else 0)

      ≤ ((b.work + b.submissions + b.calls : ℚ) +
        ((((QP + 8000 * ne + NH : Nat) : ℚ) + 1) / 2 ^ 115 +
          3 * ((QP + 8000 * ne + NH : Nat) : ℚ) / 2 ^ 34)) / (2 : ℚ) ^ 100 := by

  intro A J extra adv ext NU key L obs cands actual raux RD QA QP ne NH hQsum hReal
    hOuter hadv hext hROM collFound hCollRed hCR hQP hne hNH
  have eq : Live.plans (liveSchedule H ctrl choose horizon hist raw) hnonempty H (fun i => Live.tag (Live.output (H i) ctrl choose horizon hist (raw i))) fallback =
      Live.canonical (liveSchedule H ctrl choose horizon hist raw) hnonempty :=
    ((Live.chronological Phi H ctrl choose horizon hist raw fallback).2 hnonempty).1
  have haul : raux = fun s c' u => walletBuilderAux (liveSchedule H ctrl choose horizon hist raw) dom b.calls
      (Live.view (liveSchedule H ctrl choose horizon hist raw) hnonempty u (extra s c' u)) := by
    funext s c' u
    exact (Live.native_draw Phi b dom s c' u (extra s c' u) H ctrl choose horizon hist raw
      fallback hnonempty rest hreturned).1
  rw [haul] at hReal hROM
  rw [eq] at hOuter
  exact pool_canonical
    Phi (liveSchedule H ctrl choose horizon hist raw) hnonempty aux stStore seen availState ioOk ioNext wc s0 hseen0 contents_exact
    reserve72 hco htz hrange sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
    htry_arr guard2 hRevSpec wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
    A_avail hA_avail rngCap avail havBelow havFail failure dupAbort initial simInitial hinitEmpty
    cost charges exposed D d0 pad x0 interp hok rest own camp b dom base program ContractAny
    ContractReserve hdistinct hreturned hwt het hmu hnu hguards hw hs hc hC hdom hm_len hinit_sim
    hc1 inst dc lc calls
    A J extra adv ext QA QP ne NH hQsum hReal hOuter hadv hext hROM collFound hCollRed
    hCR hQP hne hNH

#print axioms pool_chronological
end AspisE2E.F2Average
end
