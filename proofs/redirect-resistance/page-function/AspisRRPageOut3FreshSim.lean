import AspisRRPageOut2FreshSim
import AspisRRPageOut2Sim
import AspisRRPageOut3Call

/-!
# AspisRRPageOut3FreshSim — `CallerFreshLiveBelow` Table Bridge & `pageOutMaskWrap2` Fresh-Live Bound

Wires `AspisRRPageOut2FreshSim.ksbridge_level_callerFreshLive` into:
1. `hK_level_callerFreshLive`: level bridge using `CallerFreshLiveBelow`.
2. `rr_contract_generic_final_fixE_of_withheld_first_avg_callerFreshLive`: FixE bridge using
   `CallerFreshLiveBelow`.
3. `redirect_resistance_table_wallet_of_kLive_fresh`: abstract-table redirect resistance
   parameterized by `kLive : Nat` under `CallerFreshLiveBelow` (all terms separate).
4. `FreshLiveCamp` & `callerFreshLiveBelow_pageOutMaskWrap2`: for ANY post-retry program
   `postProg` with `∀ c w H S, freshNonDeadPairs S (progReadPairs H (postProg c w)) ≤ kLive`,
   the wrapped campaign satisfies `CallerFreshLiveBelow D ... (b.work + kLive * b.calls)`.
   In particular, `AspisRRPageOut3Call.walletPostProg35_freshNonDead_le_42` immediately yields
   `kLive = 42`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3FreshSim

open Classical
open scoped BigOperators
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
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisV8PairedCommitment (Table)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealNativeDead (DeadAddr)
open AspisRR.RoundKSW4 (NodeDec)
open AspisRR.RoundKSC2 (campOrigins)
open AspisRR.RoundKSC3 (segmentRouteDec routeMassDec)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow simLive hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRowStarts40 (verifierCharge40)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)
open AspisRRAvgDom (AvgDominates)
open AspisRRPageOut2Parse (deliveredPatchGrammarOK_congr_stmt deliveredTranscriptPred_congr_stmt)
open AspisRRPageOut2Sim (B_pageout2_base B_pageout2_explicit Klevel_split_kLive)
open AspisRRPageOut2FreshSim (callerFreshLive CallerFreshLiveBelow ksbridge_level_callerFreshLive)
open AspisRRPageOut2Call (pageOutMaskWrap2 campInlineProgFuel ctxInlineProgFuel)
open AspisRRPageOut3Call (freshNonDeadPairs pairsAddrSet)
open AspisRR.RustGame AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREmit AspisRRPage AspisRRPageOut
open AspisRefine.Stage2 (EntryContext)
open PTOP.R2L.Fix32Core (progReadPairs pubFinishQueriesCore)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv

local notation "Pub" => AspisRR.Public
local notation "dsep" => decision separatedNode
private abbrev RplWire := ManySpend2.AspisPublication.Publication

/-! ## 1. `CallerFreshLiveBelow` Level, FixE, and Table Theorems -/

theorem hK_level_callerFreshLive
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (Qh Z S N I k : Nat)
    (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RP E ctx C d))) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hCallerFresh : ∀ d ∈ law.weights.map Prod.fst,
      CallerFreshLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) Z)
    (hLive : ∀ d ∈ law.weights.map Prod.fst,
      SimLiveBelow D (mapProg toIn (coupledOf RP E ctx C d)) N) :
    ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extPub toIn D c)
        ((coupledOf RP E ctx C d).run E.verify H))) ≤ Klevel Z N (Qh + S + I) k := by
  intro d hd
  obtain ⟨pad, hGp⟩ := hG d hd
  have h := ksbridge_level_callerFreshLive RP E ctx D olaw C d pad Qh Z S N I k toIn hver hGp
    (hb d hd) (hCallerFresh d hd) (hLive d hd)
  have he : RP.base.publicationStatement = fun p => (toIn p).statement := funext hstmt
  simpa only [run_map toIn E.verify (verifyI D) hver, ← fail_map, he, extPub, cmean_eq_mean] using h

theorem rr_contract_generic_final_fixE_of_withheld_first_avg_callerFreshLive
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : AspisR1.LiteralByteProtocol.Decoder)
    (toInSub toInDel : Publication → Input)
    (hDelStmt : ∀ p, (toInDel p).statement = (toInSub p).statement)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toInSub D X' δ)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (Z S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toInSub (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toInSub p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toInSub p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hCallerFresh : ∀ d ∈ law.weights.map Prod.fst,
      CallerFreshLiveBelow D (mapProg toInSub (coupledOf RPL E ctx C d)) Z)
    (hLive : ∀ d ∈ law.weights.map Prod.fst,
      SimLiveBelow D (mapProg toInSub (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toInDel StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toInDel StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toInSub law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel Z N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law
          (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hCallerFresh hLive hI hC hGp hStmtOK hVsrc parser hGramDel hNoFail hPatchCap
    hCoin hPredDel hProv hEarlier hInv hWithheld
  have hGram : DeliveredPatchGrammarOK RPL toInSub StmtOK b.calls :=
    (deliveredPatchGrammarOK_congr_stmt RPL toInDel toInSub StmtOK b.calls hDelStmt).mp hGramDel
  have hPred : DeliveredTranscriptPred RPL toInSub StmtOK b.calls labels extra :=
    (deliveredTranscriptPred_congr_stmt RPL toInDel toInSub StmtOK b.calls labels extra hDelStmt).mp hPredDel
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toInSub hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := family_transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := hK_level_callerFreshLive RPL E ctx D law olaw C b.work Z S N I b.submissions toInSub hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hCallerFresh hLive
  have hHidden := hiddenReadBoundW_of_withheldOnly RPL E V ctx toInSub StmtOK b.calls P labels extra
    (extPub toInSub D) law C hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toInSub D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toInSub D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner row k => checkedSelectorK K (rawDecoderAtFixE RPL E V ctx D toInSub law C pad b.submissions iv Nr
      tgt b.calls m call invOf d owner row k))
    _ _ _ _ hI hGp hcount
    (fun d owner row k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc := AspisRRAvgDom.contract_real_bound_own_familyFirst_avg RPL E V ctx law toInSub D hstmt x0 C X' δ hδ hDom
    (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
    hOwnAligned hTransport' hRealAligned
  have hdomMass : ∀ c : Coins,
      law.mass (fun d => ∀ c0 : Coins,
        FreshFailureC RPL V RelS (extPub toInSub D c0) (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toInSub D c) (simJournal RPL E ctx C d)) :=
    fun c => mass_mono law _ _ (fun d hd => hd c)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  change law.mass (fun d => ∀ c0 : Coins,
      FreshExtractionFailureG RPL.base V RelS (extPub toInSub D c0)
        (simLog RPL E ctx C d) (cTbl (simJournal RPL E ctx C d))) ≤ _ at hmean
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [← e]
  linarith

/-- Abstract-table redirect resistance parameterized by `kLive : Nat` under `CallerFreshLiveBelow`. -/
theorem redirect_resistance_table_wallet_of_kLive_fresh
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
    (b : HonestCall.Budget) (kLive : Nat) (dom : Finset Bytes)
    (C : Campaign Pub (ManySpend.Witness F) ManySpend.Request
      ManySpend2.AspisPublication.Publication Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work + 1526 * b.calls ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass (AspisRRPageOut.pageOutBudget b) C)
    (hCallerFresh : ∀ d ∈ (MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest
        (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      CallerFreshLiveBelow D
        (mapProg (ManySpend.RplPrem.toInput parse)
          (coupledOf (MultiRpl.provider rows fallback entry side initial simInitial
            cost charges serialize exposed)
            (modelEnvT (F := F) (MultiTable.Seed rows) D parse) () C d))
        (b.work + kLive * b.calls))
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges
      serialize exposed D parse pad rest (AspisRRPageOut.pageOutBudget b) C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_pageout2_explicit b m (initial.nonces.length + simInitial.nonces.length) kLive +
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
  let callS := tableCallS prm RPL rd Env C
  let invB := tableInvOf1408 prm RPL rd b'.calls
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
  have hVsrc := hBundle.2.2.2.1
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
  have hFixE := rr_contract_generic_final_fixE_of_withheld_first_avg_callerFreshLive
    RP RPL Env realSourceParser () D
    (ManySpend.RplPrem.toInput parse) (ManySpend.RplPrem.toInput parse) (fun _ => rfl)
    x0 X' δ hδ hDom
    lawB olawB slawB C
    (tableEps0Unrounded b'.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b')
    ManySpend.RplInst.rplEpsRead ManySpend.RplInst.rplDelta0
    (ManySpend.RplHiddenW.B3w b' (1252 * b'.calls) (1111 * b'.submissions))
    (ManySpend.Rpl.B4.B4Prime b'.calls
      (b'.work + 1252 * b'.calls + 1111 * b'.submissions + b'.submissions * 1111) 120)
    b' (b.work + kLive * b.calls) (1252 * b'.calls) (1111 * b'.submissions) b'.calls (m * 10464) m 1408
    (fun x => x.tag = 2) labelsB [] pad callS invB (0 : State) realSourceParser
    hver
    (MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse)
    hOwnAligned
    hTransport
    ManySpend.RplInst.rplEpsRead_nonneg
    ManySpend.RplInst.rplDelta0_nonneg
    (MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
      serialize exposed dom b'.calls rest wallet hcover hN b'.calls (le_refl _))
    (multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
        serialize exposed) Env realSourceParser () lawB C)
    hCalls
    hBudget
    hReadsAll
    hCallerFresh
    (MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b'.calls C hCalls)
    (MultiRpl.inst_hI rows dom b'.calls rest wallet)
    (MultiRpl.inst_hC rows dom b'.calls rest wallet b'.calls)
    hGp
    (MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet hrowsTag)
    hVsrc
    hParser
    (MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed
      parse b'.calls)
    (MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed
      (fun x => x.tag = 2) b'.calls)
    (abs_providerPatchCapBelow_mul prm RPL rd b'.calls)
    (abs_patchAnswersCoinOnly prm RPL rd b'.calls)
    (multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
      serialize exposed parse (fun x => x.tag = 2) b'.calls [])
    (table_providerRootDataCleanS prm RPL rd Env D (ManySpend.RplPrem.toInput parse)
      hver lawB C pad b'.submissions b'.calls hCalls)
    hEarlier
    (table_providerCallInventoryDKT_1408 prm RPL rd Env lawB C b'.calls)
    (MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
      dom b'.calls rest wallet hN hcover Env C b' (1252 * b'.calls) (1111 * b'.submissions)
      (le_refl _) hCalls hBudget hReadsAll)
  have hOwnZero := table_modelEnvT_ownWitnessAdversary_advantage_zero
    (MultiTable.Seed rows) RPL realSourceParser RPL.base.relation D parse lawB x0 C
  have hcard : Fintype.card State = 2 ^ 256 := by
    simp [State]
  have hReorg := fixE_rhs_reorg b' m (initial.nonces.length + simInitial.nonces.length) hcard
  have hEps0 : tableEps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' =
      eps0Unrounded b'.calls 1111 0 0
        (initial.nonces.length + simInitial.nonces.length) 0 b' :=
    tableEps0Unrounded_eq_eps0Unrounded b'.calls 1111 0 0
      (initial.nonces.length + simInitial.nonces.length) 0 b'
  dsimp only [ManySpend.RplInst.rplEpsRead, ManySpend.RplInst.rplDelta0, List.length_nil] at hFixE
  rw [hEps0, hOwnZero, add_zero] at hFixE
  have hKeq :
      Klevel (b.work + kLive * b.calls) b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions =
      Klevel b'.work b'.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b'.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax := by
    change Klevel (b.work + kLive * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
      Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax
    rw [Klevel_split_kLive b.work kLive b.calls, Klevel_split_kLive b.work 1526 b.calls]
    ring
  have hBaseEq :
      B_pageout2_base b m (initial.nonces.length + simInitial.nonces.length) =
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax := by
    unfold B_pageout2_base B_explicit_multi_nr
    change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions +
        term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) =
      term1Klevel b' + term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b'.calls (Nr b') 120 +
        term4B3w b' + term5SwapMulti b' m + term6Eps0 b' (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax
    have hK0 : Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        term1Klevel b' - ((1526 * b.calls : Nat) : ℚ) * capMax := by
      change Klevel b.work b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions =
        Klevel (b.work + 1526 * b.calls) b.calls (b'.work + 1252 * b'.calls + 1111 * b'.submissions) b.submissions -
          ((1526 * b.calls : Nat) : ℚ) * capMax
      rw [Klevel_split_kLive b.work 1526 b.calls]
      ring
    have h4 : ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 = ManySpend.Rpl.B4.B4Prime b'.calls (Nr b') 120 := rfl
    rw [hK0, h4]
    ring
  have hFixE' :
      lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b' m (initial.nonces.length + simInitial.nonces.length) -
        ((1526 * b.calls : Nat) : ℚ) * capMax + ((kLive * b.calls : Nat) : ℚ) * capMax +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) + δ := by
    rw [hKeq] at hFixE
    linarith [hFixE, hReorg]
  unfold B_pageout2_explicit
  rw [hBaseEq]
  exact hFixE'

/-! ## 2. Fresh-Live Structural Bound on `pageOutMaskWrap2` -/

/-- Non-verifier query addresses in a coupled log. -/
def cNonVerSet {Publication : Type} : List (CEntry Publication Bytes State) → Finset Bytes
  | [] => ∅
  | .read g q _ :: R => if g = .verifier then cNonVerSet R else insert q (cNonVerSet R)
  | .submitted _ _ :: R => cNonVerSet R

theorem callerFreshLive_mono {Publication : Type} {S1 S2 : Finset Bytes} (hsub : S1 ⊆ S2) :
    ∀ L : List (CEntry Publication Bytes State),
      callerFreshLive S2 L ≤ callerFreshLive S1 L
  | [] => Nat.le_refl 0
  | .submitted _ _ :: R => callerFreshLive_mono hsub R
  | .read g q _ :: R => by
    simp only [callerFreshLive]
    by_cases hg : g = .verifier
    · subst hg
      have ih := callerFreshLive_mono hsub R
      simpa using ih
    · have ih := callerFreshLive_mono (Finset.insert_subset_insert q hsub) R
      rw [if_neg hg, if_neg hg]
      by_cases h1 : g = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S2
      · have h2 : g = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S1 :=
          ⟨h1.1, h1.2.1, fun hm => h1.2.2 (hsub hm)⟩
        rw [if_pos h1, if_pos h2]; omega
      · by_cases h2 : g = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S1
        · rw [if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; omega

theorem callerFreshLive_append {Publication : Type} (S : Finset Bytes) :
    ∀ (L1 L2 : List (CEntry Publication Bytes State)),
      callerFreshLive S (L1 ++ L2) =
        callerFreshLive S L1 + callerFreshLive (S ∪ cNonVerSet L1) L2
  | [], L2 => by simp [callerFreshLive, cNonVerSet]
  | .submitted _ _ :: R, L2 => by
    simp only [List.cons_append, callerFreshLive, cNonVerSet]
    exact callerFreshLive_append S R L2
  | .read g q _ :: R, L2 => by
    simp only [List.cons_append, callerFreshLive, cNonVerSet]
    by_cases hg : g = .verifier
    · simp only [hg, ↓reduceIte]
      rw [callerFreshLive_append S R L2]; omega
    · simp only [hg, ↓reduceIte]
      rw [callerFreshLive_append (insert q S) R L2]
      have hU : insert q S ∪ cNonVerSet R = S ∪ insert q (cNonVerSet R) := by
        ext x; simp [or_left_comm, or_comm]
      rw [hU]; omega

theorem callerFreshLive_map_mapEntry {P1 P2 : Type} (f : P1 → P2) (S : Finset Bytes) :
    ∀ L : List (CEntry P1 Bytes State),
      callerFreshLive S (L.map (mapEntry f)) = callerFreshLive S L
  | [] => rfl
  | .submitted _ _ :: R => callerFreshLive_map_mapEntry f S R
  | .read g q _ :: R => by
    simp only [List.map, mapEntry, callerFreshLive]
    rw [callerFreshLive_map_mapEntry f _ R]

private theorem callerFreshLive_map_ver {Publication : Type} (S : Finset Bytes) :
    ∀ cur : List (Bytes × State),
      callerFreshLive S (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Bytes State)) = 0
  | [] => rfl
  | _ :: cur => by simp [callerFreshLive, callerFreshLive_map_ver S cur]

private theorem cNonVerSet_map_ver {Publication : Type} :
    ∀ cur : List (Bytes × State),
      cNonVerSet (cur.map fun z => (CEntry.read .verifier z.1 z.2 : CEntry Publication Bytes State)) = ∅
  | [] => rfl
  | _ :: cur => by simp [cNonVerSet, cNonVerSet_map_ver cur]

private theorem callerFreshLive_cpEv {Public Request Publication Ctx : Type} (S : Finset Bytes)
    (ev : Event Public Request Publication Ctx) (h : List Nat) (cur : List (Bytes × State)) :
    callerFreshLive S (cpEv emitC ev h cur).1 = 0 ∧
    cNonVerSet (cpEv emitC ev h cur).1 = ∅ := by
  cases ev with
  | submitted j pub v =>
    simp only [cpEv]
    split
    · exact ⟨rfl, rfl⟩
    · simp only [emitC, callerFreshLive_append, callerFreshLive_map_ver, callerFreshLive,
        cNonVerSet_map_ver]
      constructor
      · simp only [Nat.zero_add]
      · induction cur with
        | nil => rfl
        | cons _ _ ih => simpa [cNonVerSet] using ih
  | _ => exact ⟨rfl, rfl⟩

/-- Fresh non-dead caller-read count directly on a marked journal. -/
def umFreshLive {Public Request Publication Ctx : Type} (S : Finset Bytes) :
    List (Entry Public Request Publication Bytes State Ctx × Option Nat) → Nat
  | [] => 0
  | (.read o q _, none) :: M =>
      (if (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S then 1 else 0) +
      umFreshLive (if (segOf o).toSeg = .verifier then S else insert q S) M
  | (.read _ _ _, some _) :: M => umFreshLive S M
  | (.event _, _) :: M => umFreshLive S M

theorem callerFreshLive_cjour_emitC {Public Request Publication Ctx : Type} :
    ∀ (S : Finset Bytes)
      (M : List (Entry Public Request Publication Bytes State Ctx × Option Nat))
      (h : List Nat) (cur : List (Bytes × State)),
      callerFreshLive S (cjour emitC M h cur).1 = umFreshLive S M
  | _, [], _, _ => rfl
  | S, (.read o q a, some k) :: M, h, cur => by
    simp only [cjour, umFreshLive]
    exact callerFreshLive_cjour_emitC S M (addHit o h) cur
  | S, (.read o q a, none) :: M, h, cur => by
    simp only [cjour, callerFreshLive, umFreshLive]
    rw [callerFreshLive_cjour_emitC _ M h (pushVer o q a cur)]
  | S, (.event ev, m) :: M, h, cur => by
    simp only [cjour, callerFreshLive_append, umFreshLive]
    obtain ⟨h0, hs0⟩ := callerFreshLive_cpEv S ev h cur
    rw [h0, hs0, Finset.union_empty, Nat.zero_add]
    exact callerFreshLive_cjour_emitC S M h (cpEv emitC ev h cur).2

theorem umFreshLive_mono {Public Request Publication Ctx : Type} {S1 S2 : Finset Bytes} (hsub : S1 ⊆ S2) :
    ∀ M : List (Entry Public Request Publication Bytes State Ctx × Option Nat),
      umFreshLive S2 M ≤ umFreshLive S1 M
  | [] => Nat.le_refl 0
  | (.read _ _ _, some _) :: M => umFreshLive_mono hsub M
  | (.event _, _) :: M => umFreshLive_mono hsub M
  | (.read o q _, none) :: M => by
    simp only [umFreshLive]
    by_cases hv : (segOf o).toSeg = .verifier
    · have ih := umFreshLive_mono hsub M
      have hnc : (segOf o).toSeg ≠ .caller := by rw [hv]; decide
      simpa [hv, hnc] using ih
    · have ih := umFreshLive_mono (Finset.insert_subset_insert q hsub) M
      rw [if_neg hv, if_neg hv]
      by_cases h1 : (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S2
      · have h2 : (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S1 :=
          ⟨h1.1, h1.2.1, fun hm => h1.2.2 (hsub hm)⟩
        rw [if_pos h1, if_pos h2]; omega
      · by_cases h2 : (segOf o).toSeg = .caller ∧ ¬ DeadAddr NodeDec q ∧ q ∉ S1
        · rw [if_neg h1, if_pos h2]; omega
        · rw [if_neg h1, if_neg h2]; omega

/-- Unmarked non-verifier query set of a marked journal. -/
def umNonVerSet {Public Request Publication Ctx : Type} :
    List (Entry Public Request Publication Bytes State Ctx × Option Nat) → Finset Bytes
  | [] => ∅
  | (.read o q _, none) :: M =>
      if (segOf o).toSeg = .verifier then umNonVerSet M else insert q (umNonVerSet M)
  | (.read _ _ _, some _) :: M => umNonVerSet M
  | (.event _, _) :: M => umNonVerSet M

theorem umFreshLive_append {Public Request Publication Ctx : Type} (S : Finset Bytes) :
    ∀ (M1 M2 : List (Entry Public Request Publication Bytes State Ctx × Option Nat)),
      umFreshLive S (M1 ++ M2) = umFreshLive S M1 + umFreshLive (S ∪ umNonVerSet M1) M2
  | [], M2 => by simp [umFreshLive, umNonVerSet]
  | (.read _ _ _, some _) :: M1, M2 => by
    simp only [List.cons_append, umFreshLive, umNonVerSet]
    exact umFreshLive_append S M1 M2
  | (.event _, _) :: M1, M2 => by
    simp only [List.cons_append, umFreshLive, umNonVerSet]
    exact umFreshLive_append S M1 M2
  | (.read o q _, none) :: M1, M2 => by
    simp only [List.cons_append, umFreshLive, umNonVerSet]
    by_cases hv : (segOf o).toSeg = .verifier
    · simp only [hv, ↓reduceIte]
      rw [umFreshLive_append S M1 M2]; omega
    · simp only [hv, ↓reduceIte]
      rw [umFreshLive_append (insert q S) M1 M2]
      have hU : insert q S ∪ umNonVerSet M1 = S ∪ insert q (umNonVerSet M1) := by
        ext x; simp [or_left_comm, or_comm]
      rw [hU]; omega

/-- Set of all addresses currently present in a patch table `ps`. -/
def patchAddrSet : List (Bytes × State × Nat) → Finset Bytes
  | [] => ∅
  | (q, _, _) :: ps => insert q (patchAddrSet ps)

theorem findPatch_isSome_iff_mem_patchAddrSet (q : Bytes) :
    ∀ ps : List (Bytes × State × Nat),
      (findPatch ps q).isSome ↔ q ∈ patchAddrSet ps
  | [] => by simp [findPatch, patchAddrSet]
  | (q0, a0, k0) :: ps => by
    unfold findPatch patchAddrSet
    by_cases h : q0 = q
    · subst h; simp
    · simp [h, findPatch_isSome_iff_mem_patchAddrSet q ps, Ne.symm h]

private theorem hitOwner_map_inr_append {Public Request Publication Ctx : Type} :
    ∀ (L : List (Aux Bytes State))
      (J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)),
      (∀ a ∈ L, ∀ o q k, a ≠ Aux.patchedRead o q k) →
      hitOwner (L.map Sum.inr ++ J) = none ∨ (L = [] ∧ hitOwner J = hitOwner (L.map Sum.inr ++ J))
  | [], _, _ => Or.inr ⟨rfl, rfl⟩
  | a :: _, _, h => Or.inl (by
      cases a with
      | patchedRead o q k => exact False.elim (h _ (by simp) o q k rfl)
      | patch _ _ _ _ => rfl)

private theorem install_no_patchedRead (owner : Nat) :
    ∀ (pts : Patch Bytes State) (s : OracleState Bytes State) (a : Aux Bytes State),
      a ∈ (install owner pts s).2 → ∀ o q k, a ≠ Aux.patchedRead o q k
  | [], _, _, ha => by simp [install] at ha
  | (q0, a0) :: rest, s, a, ha => by
    simp only [install, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · intro _ _ _ h; cases h
    · exact install_no_patchedRead owner rest _ a hrest

theorem hitOwner_runFrom_none {Public Request Publication Ctx R : Type}
    (H : Bytes → State) :
    ∀ (t : PTrace Public Request Publication Bytes State Ctx R) (s : OracleState Bytes State),
      hitOwner (t.runFrom H s).journal = none
  | .done _, _ => rfl
  | .read _ _ _, s => by rw [runFrom_read_eq]; rfl
  | .mark _ _, _ => rfl
  | .program owner pts next, s => by
    simp only [PTrace.runFrom]
    have hno := install_no_patchedRead owner pts s
    cases hL : (install owner pts s).2 with
    | nil =>
      simp only [List.map_nil, List.nil_append]
      exact hitOwner_runFrom_none H next _
    | cons a rest =>
      have ha := hno a (by rw [hL]; simp)
      cases a with
      | patchedRead o q k => exact False.elim (ha o q k rfl)
      | patch _ _ _ _ => rfl

theorem marked_append_of_hitOwner_none {Public Request Publication Ctx : Type} :
    ∀ (J1 J2 : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)),
      hitOwner J2 = none →
      marked (J1 ++ J2) = marked J1 ++ marked J2
  | [], _, _ => rfl
  | .inl e :: [], J2, h2 => by
    change (e, hitOwner J2) :: marked J2 = (e, hitOwner []) :: marked J2
    rw [h2]; rfl
  | .inl e :: x :: J1, J2, h2 => by
    simp only [List.cons_append, marked]
    have hho : hitOwner (x :: (J1 ++ J2)) = hitOwner (x :: J1) := by
      cases x with
      | inl _ => rfl
      | inr a => cases a <;> rfl
    rw [hho]
    exact congrArg (List.cons _) (marked_append_of_hitOwner_none (x :: J1) J2 h2)
  | .inr a :: J1, J2, h2 => by
    simp only [List.cons_append, marked]
    exact marked_append_of_hitOwner_none J1 J2 h2

theorem marked_map_inr {Public Request Publication Ctx : Type} :
    ∀ L : List (Aux Bytes State),
      marked (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (L.map Sum.inr) = []
  | [] => rfl
  | _ :: L => marked_map_inr L

theorem marked_hitList_append {Public Request Publication Ctx : Type}
    (ps : List (Bytes × State × Nat)) (o : Origin) (q : Bytes)
    (J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State)) :
    marked (hitList (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) ps o q ++ J) =
      marked J := by
  unfold hitList
  cases findPatch ps q with
  | none => rfl
  | some p => rfl

theorem hitOwner_hitList_append {Public Request Publication Ctx : Type}
    (ps : List (Bytes × State × Nat)) (o : Origin) (q : Bytes)
    (J : List (Entry Public Request Publication Bytes State Ctx ⊕ Aux Bytes State))
    (hJ : hitOwner J = none) :
    hitOwner (hitList (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) ps o q ++ J) =
      (findPatch ps q).map Prod.snd := by
  unfold hitList
  cases findPatch ps q with
  | none => simpa using hJ
  | some p => rfl

private theorem umFreshLive_embed_external_nonCaller
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : Provider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (st : Store) (ss : SimStore) (s : OracleState Bytes State)
      (S : Finset Bytes),
      umFreshLive S (marked ((embed (external P o p st ss)).runFrom H s).journal) = 0
  | .done _, _, _, _, _ => rfl
  | .ask q next, st, ss, s, S => by
    change umFreshLive S (marked ((PTrace.read o q (fun a =>
      embed (external P o (next a) (P.observeRead q a st) (P.simObserveRead q a ss)))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    cases findPatch s.patches q with
    | some _ =>
      simp only [Option.map_some, umFreshLive]
      exact umFreshLive_embed_external_nonCaller P o ho H (next _) _ _ _ S
    | none =>
      simp only [Option.map_none, umFreshLive, ho, false_and, ↓reduceIte, Nat.zero_add]
      exact umFreshLive_embed_external_nonCaller P o ho H (next _) _ _ _ _

private theorem umFreshLive_plift_nonCaller
    {Public Request Publication Ctx R : Type}
    (o : Origin) (ho : (segOf o).toSeg ≠ .caller) (H : Bytes → State) :
    ∀ (p : HonestCall.Program Bytes State R) (s : OracleState Bytes State) (S : Finset Bytes),
      umFreshLive S (marked ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o p).runFrom H s).journal) = 0
  | .done _, _, _ => rfl
  | .ask q next, s, S => by
    change umFreshLive S (marked ((PTrace.read o q (fun a => plift o (next a))).runFrom H s).journal) = 0
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    cases findPatch s.patches q with
    | some _ =>
      simp only [Option.map_some, umFreshLive]
      exact umFreshLive_plift_nonCaller o ho H (next _) _ S
    | none =>
      simp only [Option.map_none, umFreshLive, ho, false_and, ↓reduceIte, Nat.zero_add]
      exact umFreshLive_plift_nonCaller o ho H (next _) _ _

private theorem umFreshLive_pcheckedCall_sim
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Bytes State Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Bytes → State) (s : OracleState Bytes State) (S : Finset Bytes) :
    umFreshLive S (marked ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal) = 0 := by
  simp only [pcheckedCall, PTrace.runFrom, marked, umFreshLive]
  split
  · simp only [PTrace.runFrom, marked, umFreshLive, simPhaseCall]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    simp only [PTrace.runFrom, marked, umFreshLive, Nat.zero_add]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_plift_nonCaller (.simulator i .sampler) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, marked, umFreshLive]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_plift_nonCaller (.simulator i .code) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom]
    rw [marked_append_of_hitOwner_none _ _ rfl, marked_map_inr, List.nil_append]
    simp only [marked, umFreshLive]
  · simp only [PTrace.runFrom, marked, umFreshLive]

/-- Prefix of `progReadPairs` up to `fuel` steps. -/
def progReadPairsFuel {R : Type} : Nat → (Bytes → State) → HonestCall.Program Bytes State R → List (Bytes × State)
  | _, _, .done _ => []
  | 0, _, .ask _ _ => []
  | fuel + 1, H, .ask q next => (q, H q) :: progReadPairsFuel fuel H (next (H q))

theorem freshNonDeadPairs_fuel_le {R : Type} :
    ∀ (fuel : Nat) (H : Bytes → State) (S : Finset Bytes) (p : HonestCall.Program Bytes State R),
      freshNonDeadPairs S (progReadPairsFuel fuel H p) ≤ freshNonDeadPairs S (progReadPairs H p)
  | fuel, _, _, .done _ => by cases fuel <;> simp [progReadPairsFuel, progReadPairs, freshNonDeadPairs]
  | 0, _, _, .ask _ _ => by simp [progReadPairsFuel, freshNonDeadPairs]
  | fuel + 1, H, S, .ask q next => by
    simp only [progReadPairsFuel, progReadPairs, freshNonDeadPairs]
    have ih := freshNonDeadPairs_fuel_le fuel H (insert q S) (next (H q))
    omega

/-- Structural fresh-non-dead caller-query bound on a `Campaign`. -/
inductive FreshLiveCamp {Public W Request Publication Ctx : Type} :
    Nat → Campaign Public W Request Publication Bytes State Ctx → Prop
  | stop (q : Nat) (b : Bool) : FreshLiveCamp q (.stop b)
  | ask (q : Nat) (qry : Bytes) (next : State → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ a, FreshLiveCamp q (next a)) →
      FreshLiveCamp (q + 1) (.ask qry next)
  | askBlock {R : Type} (q k fuel : Nat) (fallbackVal : R)
      (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ (H : Bytes → State) (S : Finset Bytes), freshNonDeadPairs S (progReadPairs H p) ≤ k) →
      (∀ r, FreshLiveCamp q (cont r)) →
      FreshLiveCamp (q + k) (campInlineProgFuel fallbackVal fuel p cont)
  | call (q : Nat) (r : Request) (deliver : Bool)
      (next : Option (Reply Publication) → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ y, FreshLiveCamp q (next y)) →
      FreshLiveCamp q (.call r deliver next)
  | submitDone (q : Nat) (pub : Publication)
      (next : Bool → Campaign Public W Request Publication Bytes State Ctx) :
      (∀ b, FreshLiveCamp q (next b)) →
      FreshLiveCamp q (.submit (.done pub) next)
  | advance (q : Nat) (prop : Ctx)
      (next : Campaign Public W Request Publication Bytes State Ctx) :
      FreshLiveCamp q next →
      FreshLiveCamp q (.advance prop next)
  | mono {q1 q2 : Nat} {C : Campaign Public W Request Publication Bytes State Ctx} :
      q1 ≤ q2 → FreshLiveCamp q1 C → FreshLiveCamp q2 C

private theorem inlineFree_inlineProgFuel_l {Public W Request Publication Sub Q A Ctx R : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication))
    (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → OwnCampaign Public W Request Publication Sub Q A Ctx)
      (c : Ctx) (o : Nat),
      inlineFree contextStep own (inlineProgFuel fallbackVal fuel p cont) c o =
        ctxInlineProgFuel fallbackVal fuel p (fun r => inlineFree contextStep own (cont r) c o)
  | fuel, .done _, _, _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _, _, _ => rfl
  | fuel + 1, .ask q next, cont, c, o => by
    simp only [inlineProgFuel, inlineFree, ctxInlineProgFuel]
    congr 1; funext a
    exact inlineFree_inlineProgFuel_l contextStep own fallbackVal fuel (next a) cont c o

private theorem untagCtx_ctxInlineProgFuel_l {Sub Ctx R : Type}
    (tag : State → Nat) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (ctxInlineProgFuel fallbackVal fuel p cont) =
        ctxInlineProgFuel fallbackVal fuel p (fun r => untagCtx tag (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, untagCtx]
    congr 1; funext a
    exact untagCtx_ctxInlineProgFuel_l tag fallbackVal fuel (next a) cont

private theorem toModel_ctxInlineProgFuel_l {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (ctxInlineProgFuel fallbackVal fuel p cont) =
        campInlineProgFuel fallbackVal fuel p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | fuel, .done _, _ => by cases fuel <;> rfl
  | 0, .ask _ _, _ => rfl
  | fuel + 1, .ask q next, cont => by
    simp only [ctxInlineProgFuel, toModel, campInlineProgFuel]
    congr 1; funext a
    exact toModel_ctxInlineProgFuel_l pubOf adm fallbackVal fuel (next a) cont

private theorem toModel_inlineCtxProg_l {Public W Request Publication Sub Q A Ctx R : Type}
    (pubOf : Sub → Publication) (adm : Sub → Bool) :
    ∀ (p : HonestCall.Program Q A R)
      (cont : R → CtxCampaign Public Request Publication Sub Q A Ctx),
      toModel (Witness := W) pubOf adm (inlineCtxProg p cont) =
        askProg p (fun r => toModel (Witness := W) pubOf adm (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, toModel, askProg]
    congr 1; funext a
    exact toModel_inlineCtxProg_l pubOf adm (next a) cont

private theorem untagCtx_inlineCtxProg_l {Sub Ctx R : Type}
    (tag : State → Nat) :
    ∀ (p : HonestCall.Program Bytes State R)
      (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx),
      untagCtx tag (inlineCtxProg p cont) =
        inlineCtxProg p (fun r => untagCtx tag (cont r))
  | .done _, _ => rfl
  | .ask q next, cont => by
    simp only [inlineCtxProg, untagCtx]
    congr 1; funext a
    exact untagCtx_inlineCtxProg_l tag (next a) cont

private theorem inlineFree_ctxToOwn_l {Public W Request Publication Sub Q A Ctx : Type}
    (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (o : Nat),
      inlineFree contextStep own (ctxToOwn C) c o = C
  | .stop _, _, _ => rfl
  | .ask q next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext a
    exact inlineFree_ctxToOwn_l contextStep own (next a) c o
  | .call r deliver next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext y
    exact inlineFree_ctxToOwn_l contextStep own (next y) c o
  | .submit code next, c, o => by
    simp only [ctxToOwn, inlineFree]; congr 1; funext v
    exact inlineFree_ctxToOwn_l contextStep own (next v) c o
  | .advance prop next, c, o => by
    simp only [ctxToOwn, inlineFree]
    exact congrArg (CtxCampaign.advance prop) (inlineFree_ctxToOwn_l contextStep own next (contextStep c prop) o)

private theorem freshLiveCamp_askProg {Public W Request Publication Ctx R : Type} :
    ∀ {q1 q2 : Nat} (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public W Request Publication Bytes State Ctx),
      ProgReadsBounded q1 p →
      (∀ r, FreshLiveCamp q2 (cont r)) →
      FreshLiveCamp (q1 + q2) (askProg p cont)
  | q1, q2, .done r, cont, _, hcont =>
      FreshLiveCamp.mono (Nat.le_add_left q2 q1) (hcont r)
  | 0, _, .ask _ _, _, hp, _ => False.elim hp
  | q1 + 1, q2, .ask q next, cont, hp, hcont => by
      have hEq : (q1 + 1) + q2 = (q1 + q2) + 1 := by omega
      rw [hEq]
      exact FreshLiveCamp.ask (q1 + q2) q _ (fun a => freshLiveCamp_askProg (next a) cont (hp a) hcont)

/-- `toModel ∘ inlineFree ownTriv ∘ untag ∘ pageOutMaskWrap2` satisfies `FreshLiveCamp (b.work + kLive * b.calls)`
whenever `postProg` makes at most `kLive` fresh non-dead queries on every oracle `H` and seen set `S`. -/
theorem freshLiveCamp_pageOutMaskWrap2 {W UA W' : Type}
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (kLive : Nat)
    (hpostLive : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State) (S : Finset Bytes),
      freshNonDeadPairs S (progReadPairs H (postProg c w)) ≤ kLive)
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool) :
    ∀ (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
      (q k n idx o : Nat) (u : UA),
      OwnCampBounded own q k n A →
      FreshLiveCamp (q + kLive * n)
        (toModel (Witness := W') pubOf adm
          (untagCtx tagFn
            (inlineFree (fun _ _ => ()) own
              (pageOutMaskWrap2 postProg schedule fallback allowed allowedDec rngCap aC ioOk ioNext A idx u)
              () o)))
  | .stop bOut, q, _, n, _, _, _, _ => FreshLiveCamp.stop (q + kLive * n) bOut
  | .ask qry next, q, k, n, idx, o, u, h => by
      cases q with
      | zero => exact False.elim h
      | succ q' =>
        have hEq : (q' + 1) + kLive * n = (q' + kLive * n) + 1 := by omega
        rw [hEq]
        exact FreshLiveCamp.ask (q' + kLive * n) qry _ (fun a =>
          freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
            rngCap aC ioOk ioNext own tagFn pubOf adm (next a) q' k n idx o u (h a))
  | .call r deliver next, q, k, n, idx, o, u, h => by
      cases n with
      | zero => exact False.elim h
      | succ n' =>
        unfold pageOutMaskWrap2
        split
        · simp only [inlineFree, untagCtx, toModel]
          apply FreshLiveCamp.call
          intro optRep
          split
          · exact FreshLiveCamp.mono (Nat.add_le_add_left (Nat.mul_le_mul_left kLive (Nat.le_succ n')) q)
              (freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                rngCap aC ioOk ioNext own tagFn pubOf adm
                (next (if deliver then some none else none)) q k n' (idx + 1) o _ (h _))
          · rename_i w _
            let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
            let c := schedule[j.val]'j.isLt
            rw [inlineFree_inlineProgFuel_l, untagCtx_ctxInlineProgFuel_l, toModel_ctxInlineProgFuel_l]
            have hEq : q + kLive * (n' + 1) = (q + kLive * n') + kLive := by
              rw [Nat.mul_succ]; omega
            rw [hEq]
            exact FreshLiveCamp.askBlock (q + kLive * n') kLive pubFinishQueriesCore none (postProg c w) _
              (hpostLive c w) (fun visPage =>
                freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                  rngCap aC ioOk ioNext own tagFn pubOf adm
                  (next (if deliver then some visPage else none)) q k n' (idx + 1) o _ (h _))
        · simp only [inlineFree, untagCtx, toModel]
          apply FreshLiveCamp.call
          intro optRep
          exact FreshLiveCamp.mono (Nat.add_le_add_left (Nat.mul_le_mul_left kLive (Nat.le_succ n')) q)
            (freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
              rngCap aC ioOk ioNext own tagFn pubOf adm (next _) q k n' idx o u (h _))
  | .prove x w next, q, k, n, idx, o, u, h => by
      rcases h with ⟨q1, q2, hle, hown, hnext⟩
      simp only [pageOutMaskWrap2, inlineFree]
      rw [untagCtx_inlineCtxProg_l, toModel_inlineCtxProg_l]
      exact FreshLiveCamp.mono (by omega)
        (freshLiveCamp_askProg (own o () x w) _ (hown o ()) (fun rep =>
          freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
            rngCap aC ioOk ioNext own tagFn pubOf adm (next rep) q2 k n idx (o + 1) u (hnext rep)))
  | .submit code next, q, k, n, idx, o, u, h => by
      cases k with
      | zero => exact False.elim h
      | succ k' =>
        rcases h with ⟨q1, q2, hle, hcode, hnext⟩
        simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel]
        exact FreshLiveCamp.mono (by omega)
          (freshLiveCamp_askProg code _ hcode (fun s =>
            FreshLiveCamp.submitDone (q2 + kLive * n) (pubOf s) _ (fun v =>
              freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
                rngCap aC ioOk ioNext own tagFn pubOf adm (next (v && adm s)) q2 k' n idx o u (hnext _))))
  | .advance prop next, q, k, n, idx, o, u, h => by
      simp only [pageOutMaskWrap2, inlineFree, untagCtx, toModel]
      exact FreshLiveCamp.advance (q + kLive * n) prop _
        (freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallback allowed allowedDec
          rngCap aC ioOk ioNext own tagFn pubOf adm next q k n idx o u h)

private theorem umFreshLive_campInlineProgFuel_le
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample R : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (fallbackVal : R) :
    ∀ (fuel : Nat) (p : HonestCall.Program Bytes State R)
      (cont : R → Campaign Public Witness Request Publication Bytes State Ctx)
      (q : Nat)
      (hcont : ∀ r c st ss i j o s S,
        umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (cont r) c st ss i j o).runFrom H s).journal) ≤ q)
      (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat)
      (s : OracleState Bytes State) (S : Finset Bytes),
      umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d (campInlineProgFuel fallbackVal fuel p cont) c st ss i j o).runFrom H s).journal) ≤
        freshNonDeadPairs (S ∪ patchAddrSet s.patches) (progReadPairsFuel fuel (effective s.patches H) p) + q
  | _, .done r, cont, q, hcont, c, st, ss, i, j, o, s, S => by
    simp only [campInlineProgFuel, progReadPairsFuel, freshNonDeadPairs, Nat.zero_add]
    exact hcont r c st ss i j o s S
  | 0, .ask _ _, cont, q, hcont, c, st, ss, i, j, o, s, S => by
    simp only [campInlineProgFuel, progReadPairsFuel, freshNonDeadPairs, Nat.zero_add]
    exact hcont fallbackVal c st ss i j o s S
  | fuel + 1, .ask qry next, cont, q, hcont, c, st, ss, i, j, o, s, S => by
    simp only [campInlineProgFuel, pscheduled]
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    simp only [progReadPairsFuel, freshNonDeadPairs]
    have hnext := umFreshLive_campInlineProgFuel_le RP E d H fallbackVal fuel
      (next (effective s.patches H qry)) cont q hcont c
      (RP.base.observeRead qry (effective s.patches H qry) st)
      (RP.base.simObserveRead qry (effective s.patches H qry) ss) i j o
      { s with reads := (qry, .requester) :: s.reads }
    cases hf : findPatch s.patches qry with
    | some p0 =>
      have hmem : qry ∈ patchAddrSet s.patches :=
        (findPatch_isSome_iff_mem_patchAddrSet qry s.patches).mp (by simp [hf])
      have hmemU : qry ∈ S ∪ patchAddrSet s.patches := Finset.mem_union_right S hmem
      have hins : insert qry (S ∪ patchAddrSet s.patches) = S ∪ patchAddrSet s.patches :=
        Finset.insert_eq_of_mem hmemU
      simp only [Option.map, umFreshLive, hmemU, not_true_eq_false, and_false, ↓reduceIte,
        Nat.zero_add, hins]
      exact hnext S
    | none =>
      have hnmem : qry ∉ patchAddrSet s.patches := fun hm => by
        have := (findPatch_isSome_iff_mem_patchAddrSet qry s.patches).mpr hm
        simp [hf] at this
      have hiff : qry ∉ S ∪ patchAddrSet s.patches ↔ qry ∉ S := by
        simp [hnmem]
      have hins : insert qry S ∪ patchAddrSet s.patches = insert qry (S ∪ patchAddrSet s.patches) := by
        ext x; simp [or_left_comm, or_comm]
      have hseg : (segOf Origin.requester).toSeg = .caller := rfl
      have hnv : (CSeg.caller = CSeg.verifier) = False := by decide
      simp only [Option.map, umFreshLive, hseg, hnv, true_and, ↓reduceIte, hiff]
      have ih := hnext (insert qry S)
      dsimp only at ih
      rw [hins] at ih
      omega

private theorem umFreshLive_pscheduled_le
    {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Bytes State Ctx Seed)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) :
    ∀ {q : Nat} {C : Campaign Public Witness Request Publication Bytes State Ctx},
      FreshLiveCamp q C →
      ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat)
        (s : OracleState Bytes State) (S : Finset Bytes),
        umFreshLive S (marked ((pscheduled RP E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal) ≤ q := by
  intro q C hL
  induction hL with
  | stop _ b =>
    intro c st ss i j o s S; simp [pscheduled, PTrace.runFrom, marked, umFreshLive]
  | ask q qry next _ ih =>
    intro c st ss i j o s S
    simp only [pscheduled]
    rw [runFrom_read_eq]
    dsimp only [marked]
    rw [hitOwner_hitList_append _ _ _ _ (hitOwner_runFrom_none H _ _), marked_hitList_append]
    cases findPatch s.patches qry with
    | some _ =>
      simp only [Option.map, umFreshLive]
      have h1 := ih (effective s.patches H qry) c
        (RP.base.observeRead qry (effective s.patches H qry) st)
        (RP.base.simObserveRead qry (effective s.patches H qry) ss) i j o
        { s with reads := (qry, .requester) :: s.reads } S
      omega
    | none =>
      simp only [Option.map, umFreshLive]
      have h1 := ih (effective s.patches H qry) c
        (RP.base.observeRead qry (effective s.patches H qry) st)
        (RP.base.simObserveRead qry (effective s.patches H qry) ss) i j o
        { s with reads := (qry, .requester) :: s.reads }
        (if (segOf Origin.requester).toSeg = .verifier then S else insert qry S)
      by_cases hc : (segOf Origin.requester).toSeg = .caller ∧ ¬ DeadAddr NodeDec qry ∧ qry ∉ S
      · rw [if_pos hc]; omega
      · rw [if_neg hc]; omega
  | askBlock q k fuel fallbackVal p cont hp _ ih =>
    intro c st ss i j o s S
    have h1 := umFreshLive_campInlineProgFuel_le RP E d H fallbackVal fuel p cont q ih c st ss i j o s S
    have h2 := (freshNonDeadPairs_fuel_le fuel (effective s.patches H) (S ∪ patchAddrSet s.patches) p).trans
      (hp (effective s.patches H) (S ∪ patchAddrSet s.patches))
    omega
  | call q r deliver next _ ih =>
    intro c st ss i j o s S
    simp only [pscheduled]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_pcheckedCall_sim RP d i c r st ss H s S, Nat.zero_add]
    exact ih _ c _ _ (i + 1) j o _ _
  | submitDone q pub next _ ih =>
    intro c st ss i j o s S
    simp only [pscheduled]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    simp only [external, embed, PTrace.runFrom, marked, umFreshLive, Nat.zero_add]
    rw [runFrom_bind]
    dsimp only
    rw [marked_append_of_hitOwner_none _ _ (hitOwner_runFrom_none H _ _), umFreshLive_append]
    rw [umFreshLive_embed_external_nonCaller RP.base (.verifier j) (by simp [segOf, CASeg.toSeg]) H, Nat.zero_add]
    simp only [PTrace.runFrom, marked, umFreshLive]
    exact ih _ c _ _ i (j + 1) o _ _
  | advance q prop next _ ih =>
    intro c st ss i j o s S
    simp only [pscheduled, PTrace.runFrom, marked, umFreshLive]
    exact ih _ st ss i j o s S
  | mono hle _ ih =>
    intro c st ss i j o s S
    exact (ih c st ss i j o s S).trans hle

/-- **Master `CallerFreshLiveBelow` Theorem**: for ANY post-retry program `postProg` with
`∀ c w H S, freshNonDeadPairs S (progReadPairs H (postProg c w)) ≤ kLive`, the coupled campaign
satisfies `CallerFreshLiveBelow D ... (b.work + kLive * b.calls)`. -/
theorem callerFreshLiveBelow_pageOutMaskWrap2 {F E W UA : Type}
    [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ}
    {nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : RplWire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (postProg : CompiledPayment → WireI → HonestCall.Program Bytes State (Reply WireI))
    (kLive : Nat)
    (hpostLive : ∀ (c : CompiledPayment) (w : WireI) (H : Bytes → State) (S : Finset Bytes),
      freshNonDeadPairs S (progReadPairs H (postProg c w)) ≤ kLive)
    (schedule : List CompiledPayment) (fallbackS : Fin schedule.length)
    (allowed : Unit → ManySpend.Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : UA → Bool) (ioNext : UA → UA)
    (own : Nat → Unit → AspisRR.Public → W → HonestCall.Program Bytes State (Reply WireI))
    (tagFn : State → Nat)
    (pubOf : EntryContext → RplWire) (adm : EntryContext → Bool)
    (b : HonestCall.Budget) (u0 : UA)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let A' := pageOutMaskWrap2 postProg schedule fallbackS allowed allowedDec rngCap aC ioOk ioNext A 0 u0
    let A_s := untag (W' := Unit) tagFn (fun _ _ => ()) own () A'
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) pubOf adm Cctx_s
    CallerFreshLiveBelow D
      (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () Cmod_s d))
      (b.work + kLive * b.calls) := by
  intro RPL Env A' A_s Cctx_s Cmod_s H
  rw [run_map (ManySpend.RplPrem.toInput parse) Env.verify (verifyI D) (fun _ => rfl) H]
  rw [callerFreshLive_map_mapEntry]
  unfold coupledOf
  rw [coupleT_run Env.verify H]
  simp only [stopK, CProg.run, List.append_nil]
  rw [cjour_emitV_emitC RPL Env d H Cmod_s]
  rw [callerFreshLive_cjour_emitC]
  have hCctx_eq : Cctx_s = untagCtx tagFn (inlineFree (fun _ _ => ()) own A' () 0) :=
    inlineFree_ctxToOwn_l (fun _ _ => ()) ownTriv _ () 0
  have hL : FreshLiveCamp (b.work + kLive * b.calls) Cmod_s := by
    dsimp only [Cmod_s]
    rw [hCctx_eq]
    exact freshLiveCamp_pageOutMaskWrap2 postProg kLive hpostLive schedule fallbackS allowed allowedDec
      rngCap aC ioOk ioNext own tagFn pubOf adm A b.work b.submissions b.calls 0 0 u0 hA
  exact umFreshLive_pscheduled_le RPL Env d H hL () RPL.base.initial RPL.base.simInitial 0 0 0 OracleState.empty ∅

end AspisRRPageOut3FreshSim

#check @AspisRRPageOut3FreshSim.hK_level_callerFreshLive
#check @AspisRRPageOut3FreshSim.redirect_resistance_table_wallet_of_kLive_fresh
#check @AspisRRPageOut3FreshSim.callerFreshLiveBelow_pageOutMaskWrap2
#print axioms AspisRRPageOut3FreshSim.redirect_resistance_table_wallet_of_kLive_fresh
#print axioms AspisRRPageOut3FreshSim.callerFreshLiveBelow_pageOutMaskWrap2
end
