import AspisRRAvgDomChain
import AspisWXRrFinalM2Core
import AspisWXRrFinalM2AllPay

/-! Step (3) of job fd3: Multi-row table and compiled-payment redirect-resistance
theorems with a randomised extractor `X' : Coins' → Extractor` satisfying
`AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ`. -/

namespace AspisRRAvgDom

open Classical V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PTOP.R2L PTOP.Satisfier
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.OracleResampling (mean)
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.PublicCut ManySpend.PrefixCandidates
open ManySpend.OnePayment ManySpend.OnePayment.AllPay
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.Rpl.Openings ManySpend.RrFinalM ManySpend.RrFinalM2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzBoundary AspisRR.BlitzB2a AspisRR.BlitzB2aW2
open AspisRR.BlitzLevelBridge AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7
open AspisRR.BlitzEvent AspisRR.SplitA AspisRR.MergeA AspisRR.FixD AspisRR.FixE
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisWX (witnessAdversaryFirst)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section TableAvgDom

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Explicit multi-row table bound with ONE extraction and a randomised extractor
`X' : Coins' → Extractor` satisfying `AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ`. -/
theorem redirect_resistance_table_of_avgDom_explicit_first
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b m (initial.nonces.length + simInitial.nonces.length) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ := by
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let rd := multiRowDispatch rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b.calls rest wallet
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let olawB := MultiRpl.oracleLawInd P dom rest
  let slawB := MultiRpl.coinsLawInd P b.calls rest wallet
  let labelsB := absLabels prm RPL rd
  let callS := tableCallS prm RPL rd Env C
  let invB := tableInvOf1408 prm RPL rd b.calls
  let extra :=
    tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ∪
    MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C
  have hExtra : extra ⊆ dom := extra_subset_of_tableFullCarrier prm extra dom hdom
  have hcar : tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_left hExtra
  have hcommon : MultiCampaign.commonCarrier P RP Env b.calls rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hExtra
  have hcover : ∀ j : Fin m,
      let Pj := (rows j).protocol
      ManySpend.Rpl.attemptAddressCarrier pivot Pj.g Pj.base Pj.words Pj.tower Pj.ext Pj.terminal
        Pj.queryPoint Pj.foldPoint ⊆ dom :=
    fun j => attemptAddressCarrier_subset_of_tableFullCarrier prm extra dom hdom j
  have hN : ManySpend.SimFresh.NonceAtom wallet :=
    ManySpend.SimFresh.nonceAtom_walletLaw mu nu side.keys
  have hBundle := table_soundness_premises_bundle (MultiTable.Seed rows) RPL L D parse pad b dom C hC hcar
  have hver := hBundle.1
  have hOwnAligned := hBundle.2.1
  have hVerReads := hBundle.2.2.1
  have hVsrc := hBundle.2.2.2.1
  have hParser := hBundle.2.2.2.2.1
  have hGp := hBundle.2.2.2.2.2.2.2.1
  have hCalls := hBundle.2.2.2.2.2.2.2.2.1
  have hBudget := hBundle.2.2.2.2.2.2.2.2.2
  have hReadsAll := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b.calls rest wallet Env b.calls (1111 * b.submissions) C hCalls hVerReads
  have hCB := AspisRREnv.inClass_cBounded b C hC
  have hTransport := familyVisibleTransport_lawInd_unrounded_noOwn_of_superset
    rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C
    distinct b (le_refl _) 1111
    (modelEnvT_verifyReads (F := F) (MultiTable.Seed rows) D parse)
    (modelEnvT_noOwn (F := F) (MultiTable.Seed rows) D parse)
    dom hcommon
    (cbounded_realBudget RP Env () lawB b C hCB)
    (cbounded_simBudget RP Env () lawB b C hCB)
    (fun world d _ => by
      rw [← ManySpend.CampaignBound.prove_count]
      exact cbounded_proveCount_zero RP Env () b C hCB world d)
  have hEarlier := table_hEarlier rows fallback entry side initial simInitial cost charges
    serialize exposed D parse rest b extra dom C hw hs hc hC hCalls hdom
  have hFixE := rr_contract_generic_final_fixE_of_withheld_first_avg
    RP RPL Env realSourceParser () D (ManySpend.RplPrem.toInput parse) x0 X' δ hδ hDom
    lawB olawB slawB C
    (tableEps0Unrounded b.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b)
    ManySpend.RplInst.rplEpsRead ManySpend.RplInst.rplDelta0
    (ManySpend.RplHiddenW.B3w b (1252 * b.calls) (1111 * b.submissions))
    (ManySpend.Rpl.B4.B4Prime b.calls
      (b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111) 120)
    b (1252 * b.calls) (1111 * b.submissions) b.calls (m * 10464) m 1408
    (fun x => x.tag = 2) labelsB [] pad callS invB (0 : State) realSourceParser
    hver
    (MultiRpl.inst_hstmt rows fallback entry side initial simInitial cost charges serialize exposed parse)
    hOwnAligned
    hTransport
    ManySpend.RplInst.rplEpsRead_nonneg
    ManySpend.RplInst.rplDelta0_nonneg
    (MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
      serialize exposed dom b.calls rest wallet hcover hN b.calls (le_refl _))
    (multiTable_hRealAligned_of_base_eq rows fallback entry side initial simInitial cost charges
      serialize exposed RPL (MultiRpl.base_eq rows fallback entry side initial simInitial cost charges
        serialize exposed) Env realSourceParser () lawB C)
    hCalls
    hBudget
    hReadsAll
    (MultiRpl.inst_hLive rows fallback entry side initial simInitial cost charges serialize exposed
      dom b.calls rest wallet Env D (ManySpend.RplPrem.toInput parse) hver b.calls C hCalls)
    (MultiRpl.inst_hI rows dom b.calls rest wallet)
    (MultiRpl.inst_hC rows dom b.calls rest wallet b.calls)
    hGp
    (MultiRpl.inst_hStmtOK rows fallback entry side initial simInitial cost charges serialize exposed
      dom b.calls rest wallet hrowsTag)
    hVsrc
    hParser
    (MultiRpl.inst_hGram rows fallback entry side initial simInitial cost charges serialize exposed
      parse b.calls)
    (MultiRpl.inst_hNoFail rows fallback entry side initial simInitial cost charges serialize exposed
      (fun x => x.tag = 2) b.calls)
    (abs_providerPatchCapBelow_mul prm RPL rd b.calls)
    (abs_patchAnswersCoinOnly prm RPL rd b.calls)
    (multiRpl_deliveredTranscriptPred rows fallback entry side initial simInitial cost charges
      serialize exposed parse (fun x => x.tag = 2) b.calls [])
    (table_providerRootDataCleanS prm RPL rd Env D (ManySpend.RplPrem.toInput parse)
      hver lawB C pad b.submissions b.calls hCalls)
    hEarlier
    (table_providerCallInventoryDKT_1408 prm RPL rd Env lawB C b.calls)
    (MultiRpl.inst_hWithheld rows fallback entry side initial simInitial cost charges serialize exposed
      dom b.calls rest wallet hN hcover Env C b (1252 * b.calls) (1111 * b.submissions)
      (le_refl _) hCalls hBudget hReadsAll)
  have hOwnZero := table_modelEnvT_ownWitnessAdversary_advantage_zero
    (MultiTable.Seed rows) RPL realSourceParser RPL.base.relation D parse lawB x0 C
  have hReorg := fixE_rhs_reorg b m (initial.nonces.length + simInitial.nonces.length)
    card_state_eq_two_pow_256
  have hEps0 : tableEps0Unrounded b.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b =
      eps0Unrounded b.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b :=
    tableEps0Unrounded_eq_eps0Unrounded b.calls 1111 0 0 (initial.nonces.length + simInitial.nonces.length) 0 b
  dsimp only [ManySpend.RplInst.rplEpsRead, ManySpend.RplInst.rplDelta0, List.length_nil] at hFixE
  rw [hEps0, hOwnZero, add_zero] at hFixE
  linarith

/-- Table redirect resistance at any finite carrier `dom ⊇ rrTableCarrier ...`, ONE extraction
and a randomised extractor `X'` satisfying `AvgDominates`. -/
theorem redirect_resistance_table_of_avgDom_first
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ := by
  have hExp := redirect_resistance_table_of_avgDom_explicit_first
    rows fallback entry side initial simInitial cost charges serialize exposed
    D parse pad x0 X' δ hδ hDom rest b dom C distinct hrowsTag hw hs hc hC hdom
  have hNum := uniform_101bit_multi_nr b m (initial.nonces.length + simInitial.nonces.length)
    hpos hw hs hc hm hinit
  dsimp only [contractCount] at hNum
  linarith

end TableAvgDom

section CompiledAvgDom

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-- Compiled-payment redirect resistance at any finite carrier `dom ⊇ rrTableCarrier ...`,
ONE extraction and a randomised extractor `X'` satisfying `AvgDominates`. -/
theorem redirect_resistance_table_compiled_of_avgDom_first
    {Coins' : Type} [Fintype Coins'] [Nonempty Coins']
    (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query,
      schedule[i].effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = mu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := RplWire) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates (ManySpend.RplPrem.toInput parse) D X' δ)
    (rest : MultiCampaign.Rest (MultiTable.protocols (compiledRows schedule)))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : schedule.length ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C)
    (hdom : rrTableCarrier (compiledRows schedule) fallback entry
      (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
        trailing returned weights_total evaluation_total
        mu nu hmu hnu walletKeys 0 (le_refl 0))
      initial simInitial cost charges serialize exposed D parse pad rest b C ⊆ dom) :
    let rows := compiledRows schedule
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0)
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryFirst RPL Env realSourceParser () x0 C (X' c'))) +
      δ :=
  redirect_resistance_table_of_avgDom_first (compiledRows schedule) fallback entry
    (finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing returned weights_total evaluation_total
      mu nu hmu hnu walletKeys 0 (le_refl 0))
    initial simInitial cost charges serialize exposed D parse pad x0 X' δ hδ hDom rest b dom C
    distinct (compiledRows_publicInput_tag schedule) hpos hw hs hc hm hinit hC hdom

end CompiledAvgDom

#check @redirect_resistance_table_of_avgDom_explicit_first
#check @redirect_resistance_table_of_avgDom_first
#check @redirect_resistance_table_compiled_of_avgDom_first
#print axioms redirect_resistance_table_of_avgDom_explicit_first
#print axioms redirect_resistance_table_of_avgDom_first
#print axioms redirect_resistance_table_compiled_of_avgDom_first

end AspisRRAvgDom
