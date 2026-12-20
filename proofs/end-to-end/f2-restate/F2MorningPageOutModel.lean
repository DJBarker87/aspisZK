import F2MorningSharedFreshBound
import AspisRRPageOut3Sim7

/-! The original page-out split at seven live caller reads, with the
shared transcript root bound and original fast-extractor comparison. -/
set_option autoImplicit false
set_option maxRecDepth 1400
set_option synthInstance.maxSize 4096
noncomputable section
namespace AspisE2E.F2Morning
open Aeneas Aeneas.Std ProverAspis
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzEvent AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg mapEntry extPub run_map fail_map seg_map sub_map ownCost_map simLive_map)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open FS (emptyTable)
open AspisRR.BlitzGlue
open AspisRR.BlitzLevel (ownCost)
open AspisRR.BlitzLevelBridge (Klevel Kroute advO eraseAdv_advO reads2_le asks_le ksbridge_route)
open AspisRR.BlitzLevelReplay (campaign_route_le_cost)
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisV8PairedCommitment (Table)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealNativeDead (DeadAddr)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RoundKSC2 (OriginProgram OriginAdv eraseAdv eraseOrigin recordOrigin campOrigins Segments)
open AspisRRPageOut3Addrs (addrs_campOrigins_eq_camp)
open AspisRR.RoundKSC3 (segmentRouteDec routeMassDec)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow simLive hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisCharge40 (charge40)
open AspisRowStarts40 (verifierCharge40 charge40_le_capMax)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)
open AspisRRAvgDom (AvgDominates)
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow retagSeenLog retagSeenCProg
  retagSeenCProg_run ownCost_retagSeenLog)
open AspisRRPageOut2Call (pageOutMaskWrap2 campInlineProgFuel ctxInlineProgFuel)
open AspisRRPageOut3Call (freshNonDeadPairs pairsAddrSet walletPostProg walletPackProg walletVerifyProg
  evalProgram_walletPackProg walletVerifyProg_reads_prefix_append_dead)
open AspisRRPageOut3PrepProg (walletPostProg7 prepareViewProgTracked evalProgram_prepareViewProgTracked
  freshNonDeadPairs_prepareViewProgTracked_le_35 walletPostProg7_freshNonDead_le_7
  AgreesWithTranscriptLog ViewMatchesPub)
open AspisRRPageOut3PrepParse (CompactPrepRecordsOK viewMatchesPub_of_preparePackedParse)
open AspisRRPageOut3RecordsOK (compactPrepRecordsOK_of_callDraw bytesToSlice_map_sourceByte
  findPatch_install_of_some install_append_fst)
open AspisRRPageOut3FreshSim (patchAddrSet findPatch_isSome_iff_mem_patchAddrSet
  umFreshLive umFreshLive_mono umFreshLive_append callerFreshLive_cjour_emitC
  callerFreshLive_map_mapEntry callerFreshLive_mono callerFreshLive_append
  progReadPairsFuel freshNonDeadPairs_fuel_le hitOwner_runFrom_none
  marked_hitList_append hitOwner_hitList_append)
open AspisRR.RustGame AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRefine.Stage2 (EntryContext)
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Asm PTOP.R2L.Fix32Core PTOP.R2L.WrapDCore
open PTOP.ComposeReplayX PTOP.ComposeChallenge40P
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode
private abbrev RplWire := ManySpend2.AspisPublication.Publication

attribute [local irreducible] Finset.univ

open AspisRRPageOut3Sim7
private theorem vpfC_avg_le_with_pf
    {Coins' : Type} [Fintype Coins']
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (Rel : Pub → AspisR1.SpendRelation.Wspend → Prop)
    (extract : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (hI : OracleResample law olaw)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (K1 cPF : ℚ) (_hcPF : 0 ≤ cPF)
    (hK : ∀ d ∈ law.weights.map Prod.fst, cmean (fun c => olaw.mass (fun H =>
      CFail RP.base.publicationStatement Rel (extract c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { d with oracle := H }))) :
    cmean (fun c => law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      K1 + cPF * law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) := by
  have inner : ∀ z ∈ law.weights, cmean (fun c => olaw.mass (fun H =>
      VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
      K1 + cPF * olaw.mass (fun H => ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })) := by
    intro z hz
    refine le_trans (cmean_mono (fun c => ?_)) (hK z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩))
    apply mass_mono
    intro H hpf
    have h1 := vpfC_cfail RP E V ctx Rel (extract c) C { z.1 with oracle := H } hpf
    rw [coupledOf_oracle] at h1
    exact h1
  have step : ∀ c, law.mass (fun d => VPFailC RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [cmean_congr step, cmean_wsum (fun c (d : Draw Secrets Bytes State Seed) => olaw.mass (fun H =>
    VPFailC RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have hpf_step : law.mass (fun d => ProgrammingFailure (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := hI _
  rw [hpf_step]
  have hsum_le : (law.weights.map fun z => z.2 * cmean (fun c => olaw.mass (fun H =>
        VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H })))).sum ≤
      (law.weights.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum := by
    have hmem : ∀ z ∈ law.weights, z.2 * cmean (fun c => olaw.mass (fun H =>
          VPFailC RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))) ≤
        z.2 * (K1 + cPF * olaw.mass (fun H =>
          ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))) :=
      fun z hz => mul_le_mul_of_nonneg_left (inner z hz) (law.nonnegative z hz)
    clear inner step hpf_step hK hI
    revert hmem
    induction law.weights with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hmem a List.mem_cons_self) (ih (fun z hz => hmem z (List.mem_cons_of_mem a hz)))
  have hsplit : (law.weights.map fun z => z.2 * (K1 + cPF * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H })))).sum =
      K1 * (law.weights.map Prod.snd).sum +
      cPF * (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        ProgrammingFailure (simJournal RP E ctx C { z.1 with oracle := H }))).sum := by
    clear hsum_le inner step hpf_step hK hI
    induction law.weights with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsplit, law.normalized, mul_one] at hsum_le
  exact hsum_le

theorem redirect_resistance_table_wallet_7_shared
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ}
    {nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := ManySpend2.AspisPublication.Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass (AspisRRPageOut.pageOutBudget b) C)
    (hCallerFreshAll : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerFreshLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + 42 * b.calls))
    (hCallerFreshNoPF : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ H : Bytes → State,
      ¬ ProgrammingFailure (simJournal (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C { d with oracle := H }) →
      callerFreshLive ∅
        ((mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d)).run (verifyI D) H) ≤
        b.work + 7 * b.calls)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (AspisRRPageOut.pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_pageout2_explicit b 1 (initial.nonces.length + simInitial.nonces.length) 7 +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ := by
  let b' := AspisRRPageOut.pageOutBudget b
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b'.calls rest wallet
  let lawB := MultiRpl.lawInd P dom b'.calls rest wallet
  let olawB := MultiRpl.oracleLawInd P dom rest
  let slawB := MultiRpl.coinsLawInd P b'.calls rest wallet
  let labelsB := absLabels prm RPL rd
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ∪
    MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcar : tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_left hExtra
  have hcommon : MultiCampaign.commonCarrier P RP Env b'.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C) C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hExtra
  have hcover : ∀ j : Fin m,
      let Pj := (rows j).protocol
      ManySpend.Rpl.attemptAddressCarrier pivot Pj.g Pj.base Pj.words Pj.tower Pj.ext Pj.terminal
        Pj.queryPoint Pj.foldPoint ⊆ dom :=
    fun j => attemptAddressCarrier_subset_of_tableFullCarrier prm extra dom hdom j
  have hN : ManySpend.SimFresh.NonceAtom wallet :=
    ManySpend.SimFresh.nonceAtom_walletLaw mu nu side.keys
  have hBundle := table_soundness_premises_bundle (MultiTable.Seed rows) RPL L D parse pad b' dom C hC hcar
  have hver := hBundle.1
  have hOwnAligned := hBundle.2.1
  have hVerReads := hBundle.2.2.1
  have hParser := hBundle.2.2.2.2.1
  have hGp := hBundle.2.2.2.2.2.2.2.1
  have hCalls := hBundle.2.2.2.2.2.2.2.2.1
  have hBudget := hBundle.2.2.2.2.2.2.2.2.2
  have hReadsAll := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet Env b'.calls (1111 * b'.submissions) C hCalls hVerReads
  have hCB := inClass_cBounded b' C hC
  have hTransport := familyVisibleTransport_lawInd_unrounded_noOwn_of_superset
    rows fallback entry side initial simInitial cost charges serialize exposed Env b'.calls rest C
    distinct b' (le_refl _) 1111
    (modelEnvT_verifyReads (F := F) (MultiTable.Seed rows) D parse)
    (modelEnvT_noOwn (F := F) (MultiTable.Seed rows) D parse)
    dom hcommon
    (cbounded_realBudget RP Env () lawB b' C hCB)
    (cbounded_simBudget RP Env () lawB b' C hCB)
    (fun world d _ => by
      rw [← ManySpend.CampaignBound.prove_count]
      exact cbounded_proveCount_zero RP Env () b' C hCB world d)
  have hEarlier := table_hEarlier rows fallback entry side initial simInitial cost charges
    serialize exposed D parse rest b' extra dom C hw hs hc hC hCalls hdom
  have hSwap := MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
    serialize exposed dom b'.calls rest wallet hcover hN b'.calls (le_refl _)
  have hRealAligned := multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
    serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed) Env realSourceParser () lawB C
  have hLive := MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b'.calls C hCalls
  have hI := MultiRpl.inst_hI rows dom b'.calls rest wallet
  have hC_coin := MultiRpl.inst_hC rows dom b'.calls rest wallet b'.calls
  have hStmtOK := MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet hrowsTag
  have hstmt := MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse
  have hK : ∀ d ∈ lawB.weights.map Prod.fst,
      cmean (fun c : Coins => olawB.mass (fun H =>
        CFail RPL.base.publicationStatement RelS (extPub (ManySpend.RplPrem.toInput parse) D c)
          ((coupledOf RPL Env () C d).run Env.verify H))) ≤
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        olawB.mass (fun H => ProgrammingFailure (simJournal RPL Env () C { d with oracle := H })) := by
    intro d hd
    have hsub_d : addrs (AspisRR.RoundKS2.camp D dsep
        (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d)))
        b'.submissions [] []) ⊆ dom := by
      obtain ⟨d0, hd0, hs1, hs2, hown⟩ := L.support_covered dom d hd
      have hsub0 : addrs (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d0)))
          b'.submissions [] []) ⊆
          tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b' C :=
        AspisRR.RealAssembleFinal.sub_carrierOf D pad b'.submissions _ _
          (List.mem_map.mpr ⟨d0, hd0, rfl⟩)
      have hceq : coupledOf RPL Env () C d = coupledOf RPL Env () C d0 :=
        coupledOf_congr RPL Env () C d d0 (Subsingleton.elim _ _) hs1 hs2 hown
      rw [hceq]
      exact Finset.Subset.trans hsub0 hcar
    have holaw_eq : olawB = uniformTableOracleLaw dom rest.outside :=
      MultiRpl.oracleLawInd_eq_uniformTableOracleLaw P rest dom
    have hbd : ∀ H : Bytes → State,
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) callerOrigin ≤ b'.work ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) simSide ≤ 1252 * b'.calls ∧
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b'.submissions ∧
        subEvents (entries (simJournal RPL Env () C { d with oracle := H })) ≤ b'.submissions :=
      fun H => ⟨(hBudget d hd H).1, (hReadsAll d hd H).1, (hReadsAll d hd H).2,
        budget_submissions b' _ (hBudget d hd H)⟩
    have hks := ksbridge_level_callerFreshLive_with_pf RPL Env () D dom rest.outside C d pad
      b'.work (b.work + 7 * b.calls) (35 * b.calls) (1252 * b'.calls) b'.calls (1111 * b'.submissions)
      b'.submissions (ManySpend.RplPrem.toInput parse) hver hsub_d hbd
      (by
        have h42 : b.work + 7 * b.calls + 35 * b.calls = b.work + 42 * b.calls := by omega
        rw [h42]; exact hCallerFreshAll d hd)
      (hCallerFreshNoPF d hd) (hLive d hd)
    have he : RPL.base.publicationStatement = fun p => (ManySpend.RplPrem.toInput parse p).statement := funext hstmt
    rw [holaw_eq]
    simpa only [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) hver,
      ← fail_map, he, extPub, cmean_eq_mean] using hks
  let V := realSourceParser
  let toIn := ManySpend.RplPrem.toInput parse
  let S := 1252 * b'.calls
  let I := 1111 * b'.submissions
  let Nr := b'.work + S + I + b'.submissions * 1111
  let prog := progOf RPL Env () D toIn C pad b'.submissions
  let eps0 := tableEps0Unrounded b'.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b'
  let eps := ManySpend.RplInst.rplEpsRead
  let delta := ManySpend.RplInst.rplDelta0
  let B3 := ManySpend.RplHiddenW.B3w b' S I
  let B4 := ManySpend.Rpl.B4.B4Prime b'.calls Nr 120
  let B1 := Klevel (b.work + 7 * b.calls) b'.calls (b'.work + S + I) b'.submissions
  let cPF := ((35 * b.calls : Nat) : ℚ) * capMax
  let error1 := B1 + cPF * lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d))
  let epsSwap := (b'.calls : ℚ) * (((Nr + b'.calls * 10464 : Nat) : ℚ) * eps + delta)
  have hGram := MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed parse b'.calls
  have hNoFail := MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed
    (fun x => x.tag = 2) b'.calls
  have hCoin := abs_patchAnswersCoinOnly prm RPL rd b'.calls
  have hPred := multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
    serialize exposed parse (fun x => x.tag = 2) b'.calls []
  have hWithheld := MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
    dom b'.calls rest wallet hN hcover Env C b' S I (le_refl _) hCalls hBudget hReadsAll
  have hHidden := hiddenReadBoundW_of_withheldOnly RPL Env V () toIn (fun x => x.tag = 2)
    b'.calls (m * 10464) labelsB [] (extPub toIn D) lawB C
    hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld
  have hBudgetAll : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) callerOrigin ≤ b'.work ∧
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL Env () C {d with oracle := H})) ≤ b'.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReadsAll d hd H).1, (hReadsAll d hd H).2,
      budget_submissions b' _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C {d with oracle := H})) (fun _ => true) ≤ Nr := by
    intro d hd H
    exact (readsFrom_all_le_split _).trans
      ((Nat.add_le_add (Nat.add_le_add (hBudgetAll d hd H).1 (hBudgetAll d hd H).2.1)
        (hBudgetAll d hd H).2.2.1).trans (Nat.le_add_right _ _))
  have hCount : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL Env () D C d pad b'.work S I b'.submissions toIn hver
      (fun H => ⟨(hBudgetAll d hd H).1, (hBudgetAll d hd H).2.1, (hBudgetAll d hd H).2.2.1⟩)
  have h1 := vpfC_avg_le_with_pf RPL Env V () RelS (extPub toIn D) lawB olawB hI C B1 cPF
    (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg) hK
  have h3 : cmean (fun c : Coins => lawB.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d))) ≤ B3 := by
    rw [cmean_eq_mean]
    exact hHidden
  have hFresh := table_fresh_bound_sharedTranscript rows serialize dom b'.calls b'.submissions Nr rest wallet
    fallback entry side initial simInitial cost charges exposed Env C V D toIn pad (0 : State) (fun x => x.tag = 2)
    error1 B3 B4 hver hstmt hParser hCalls hStmtOK hGram hNoFail hPred
    (fun d hd H => (hBudgetAll d hd H).2.2.2) hCount hGp hEarlier h1 h3
  have hCap : ProviderPatchCapBelow RPL b'.calls 10464 := fun i hi a =>
    (abs_providerPatchCapBelow_120 prm RPL rd b'.calls i hi a).trans (by norm_num)
  have hTransport' := family_transport_swap_RP RP RPL Env () b'.calls Nr 10464 (fun i => pairLaw olawB (slawB i))
    eps delta ManySpend.RplInst.rplEpsRead_nonneg ManySpend.RplInst.rplDelta0_nonneg hSwap hCap lawB
    (swapResampleBelow_of lawB olawB b'.calls slawB hI hC_coin) C hCalls hQ eps0 hTransport
  have hcAvg := AspisRRAvgDom.contract_real_bound_own_familyFirst_avg RPL Env V () lawB toIn D hstmt x0 C X' δ hδ hDom
    (eps0 + epsSwap) hOwnAligned hTransport' hRealAligned
  have hdomMass : ∀ c : Coins,
      lawB.mass (fun d => ∀ c0 : Coins,
        FreshFailureC RPL V RelS (extPub toIn D c0) (simJournal RPL Env () C d)) ≤
      lawB.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL Env () C d)) :=
    fun c => mass_mono lawB _ _ (fun d hd => hd c)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  change lawB.mass (fun d => ∀ c0 : Coins,
      FreshExtractionFailureG RPL.base V RelS (extPub toIn D c0)
        (simLog RPL Env () C d) (cTbl (simJournal RPL Env () C d))) ≤ _ at hmean
  have hReal : (fun d => RedirectContract RPL.base V (realLog RPL Env () C d)) =
      (fun d => RedirectContract RP.base V (realLog RP Env () C d)) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [hReal] at hcAvg
  have hOwnZero := table_modelEnvT_ownWitnessAdversary_advantage_zero
    (MultiTable.Seed rows) RPL realSourceParser RPL.base.relation D parse lawB x0 C
  have hcard : Fintype.card State = 2 ^ 256 := by simp [State]
  have hReorg := fixE_rhs_reorg b' 1 (initial.nonces.length + simInitial.nonces.length) hcard
  have hEps0 : tableEps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' =
      eps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' :=
    tableEps0Unrounded_eq_eps0Unrounded b'.calls 1111 0 0
      (initial.nonces.length + simInitial.nonces.length) 0 b'
  dsimp only [eps0, epsSwap, Nr, S, I, eps, delta, ManySpend.RplInst.rplEpsRead,
    ManySpend.RplInst.rplDelta0] at hcAvg
  rw [hEps0, hOwnZero, add_zero] at hcAvg
  dsimp only [error1, B1, B3, B4, cPF, Nr, S, I] at hFresh
  simp only [Nat.one_mul, Nat.mul_one, Nat.zero_add] at hReorg
  have hKeq :
      Klevel (b.work + 7 * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions =
      Klevel b'.work b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax := by
    change Klevel (b.work + 7 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
      Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax
    rw [Klevel_split_kLive b.work 7 b.calls, Klevel_split_kLive b.work 1526 b.calls]
    ring
  have hBaseEq :
      B_pageout2_base b 1 (initial.nonces.length + simInitial.nonces.length) =
      B_explicit_multi_nr b' 1 (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax := by
    unfold B_pageout2_base B_explicit_multi_nr
    change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions +
        term2RootMulti b' 1 + ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' 1 + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) =
      term1Klevel b' + term2RootMulti b' 1 + ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 +
        term4B3w b' + term5SwapMulti b' 1 + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax
    have hK0 : Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        term1Klevel b' - ((1526 * b.calls : Nat) : ℚ) * capMax := by
      change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
          ((1526 * b.calls : Nat) : ℚ) * capMax
      rw [Klevel_split_kLive b.work 1526 b.calls]
      ring
    have h4 : ManySpend.Rpl.B4.B4Prime b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 =
        ManySpend.Rpl.B4.B4Prime b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120 := rfl
    rw [hK0, h4]
    ring
  have hFixE' :
      lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b' 1 (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((7 * b.calls : Nat) : ℚ) * capMax +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) + δ := by
    rw [hKeq] at hFresh
    linarith only [hcAvg, hmean, hFresh, hReorg]
  unfold B_pageout2_explicit
  rw [hBaseEq]
  exact hFixE'

theorem redirect_resistance_table_wallet_7_route (shared : Bool)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ}
    {nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := ManySpend2.AspisPublication.Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass (AspisRRPageOut.pageOutBudget b) C)
    (hCallerFreshAll : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerFreshLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + 42 * b.calls))
    (hCallerFreshNoPF : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      ∀ H : Bytes → State,
      ¬ ProgrammingFailure (simJournal (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
          (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C { d with oracle := H }) →
      callerFreshLive ∅
        ((mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d)).run (verifyI D) H) ≤
        b.work + 7 * b.calls)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (AspisRRPageOut.pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_pageout2_explicit b (if shared then 1 else m) (initial.nonces.length + simInitial.nonces.length) 7 +
      ((35 * b.calls : Nat) : ℚ) * capMax *
        lawB.mass (fun d => ProgrammingFailure (simJournal RPL Env () C d)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ := by
  cases shared
  · exact AspisRRPageOut3Sim7.redirect_resistance_table_wallet_7_of_pf rows fallback entry side
      initial simInitial cost charges serialize exposed D parse pad x0 X' δ hδ hDom rest b dom C
      distinct hrowsTag hw hs hc hC hCallerFreshAll hCallerFreshNoPF hdom
  · exact redirect_resistance_table_wallet_7_shared rows fallback entry side
      initial simInitial cost charges serialize exposed D parse pad x0 X' δ hδ hDom rest b dom C
      distinct hrowsTag hw hs hc hC hCallerFreshAll hCallerFreshNoPF hdom

#print axioms redirect_resistance_table_wallet_7_shared
#print axioms redirect_resistance_table_wallet_7_route
end AspisE2E.F2Morning
