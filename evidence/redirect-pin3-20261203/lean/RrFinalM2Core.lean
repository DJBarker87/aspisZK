import RrFinalMBound
import RrFinalM2Earlier
import MultiRplTableLawSpec
import MultiRplPrem
import MultiRplSwap
import MultiRplWithheld
import MultiRplRowPred
import MultiRplTrCarrier
import MultiRplTrAlignReal
import MultiRplTrAlignOwn
import RplCarrierBudget
import AspisRRTableEnvBundle
import AspisRRTableAbsCap
import AspisRRTableAbsLabels
import AspisRRTableRoot
import AspisRRTableInv
import AspisRRTableIndep
import AspisRREnvClass

/-! Statement (1): No open premise: model-level redirect-resistance assembly for a table of `m`
DIFFERENT payments at the released relayer format (`RrFinalM2Core`), plus the `m = 1` corollary.

Scope and honest limitations:
- **Table model**: the payments of a campaign form a finite table of `m ≤ 2^20` rows with
  pairwise distinct public statements, fixed before the campaign starts; the adversary chooses
  adaptively which rows are invoked, how often, and in what order (including withheld and bottom
  replies), not their content.
- **Event**: the literal contract redirect event `AspisRR.BlitzEvent.RedirectContract` over ALL
  rows' statements (`honestBook`, including withheld and bottom replies).
- **Campaign class**: adaptive choice of rows (`AspisRREnv.InClass b C`) with **no own proving**
  (`modelEnvT.ownProve = .done none`).
- **Verifier & parser**: the 40-row model verifier `verifyI D (toInput parse p)` (not the Rust
  verifier), with `parse : FullProofParser` universally quantified.
- **Witness term**: kept as an explicit symbolic expression (`mean (fun c => witnessAdvantageAnyX ...
  (witnessAdversaryC ...))`) without a numeric bound; the own-proving witness term vanishes
  identically at `modelEnvT`.
- **Numeric bound**: `B_explicit_multi_nr b m initLen ≤ (work + submissions + calls) / 2^101`
  on `1 ≤ work + submissions + calls`, `work, submissions ≤ 2^100`, `calls ≤ 2^20`, `m ≤ 2^20`,
  `initLen ≤ 2^32` (`P = 10464 * m`, `K = 1408`, `P_actual = 120`, `Nr = NrJournal + 1111*submissions`).
- **Carrier**: `rrTableCarrier := tableFullCarrier prm (tableCampaignCarrier ∪ commonCarrier)`
  (contains all `2^512` Merkle node addresses `allNodeAddrsT` and all rows' attempt carriers);
  both `_of_dom` (for every `dom ⊇ rrTableCarrier`) and canonical-carrier forms are exported. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RrFinalM2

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
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler
open ManySpend.AdaptivePublic ManySpend.PublicCut ManySpend.PrefixCandidates
open ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.MultiRplTr
open ManySpend.MultiRpl.RowPred ManySpend.RplCarrier ManySpend.RplBound ManySpend.MultiRplBound
open ManySpend.Rpl.Openings ManySpend.RrFinalM
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzBoundary AspisRR.BlitzB2a AspisRR.BlitzB2aW2
open AspisRR.BlitzLevelBridge AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7
open AspisRR.BlitzEvent AspisRR.SplitA AspisRR.MergeA AspisRR.FixD AspisRR.FixE
open AspisRR.Table AspisRR.TableB4 AspisRR.TableRoot AspisRR.TableEnv AspisRR.TableGlue AspisRREnv
open AspisR1.OraclePortStoredExperimentC4 (Input)

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section TableCore

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Unified finite carrier for a table campaign `C`:
`tableFullCarrier (multiRowParams rows serialize) (tableCampaignCarrier ∪ commonCarrier)`
(contains all rows' attempt carriers, all `2^512` Merkle node addresses `allNodeAddrsT`,
the campaign lazy-sampling carrier, and the transport common carrier). -/
def rrTableCarrier
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    Finset Bytes :=
  let P := MultiTable.protocols rows
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b.calls rest wallet
  tableFullCarrier (multiRowParams rows serialize)
    (tableCampaignCarrier (MultiTable.Seed rows) RPL Env L D parse pad b C ∪
     MultiCampaign.commonCarrier P RP Env b.calls rest wallet
       (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C) C)

/-- Statement (1) with explicit symbolic bound `B_explicit_multi_nr b m initLen` at any
finite carrier `dom ⊇ rrTableCarrier ...`. No open premise (no `TableSlotFacts` argument). -/
theorem redirect_resistance_table_of_dom_explicit
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    -- Distinct row statements & valid statement tags:
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    -- Budget caps needed for `Nr + calls * 120 < 2^512`:
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    -- Campaign class:
    (hC : InClass b C)
    -- Carrier covering condition:
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      B_explicit_multi_nr b m (initial.nonces.length + simInitial.nonces.length) +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))) := by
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
  have hFixE := AspisRR.FixE.rr_contract_generic_final_fixE_of_withheld
    RP RPL Env realSourceParser () D (ManySpend.RplPrem.toInput parse) x0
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
  rw [hEps0, hOwnZero, add_zero, hReorg] at hFixE
  exact hFixE

/-- Statement (1) at any finite carrier `dom ⊇ rrTableCarrier ...`:
`mass (RedirectContract ...) ≤ (work + submissions + calls) / 2^101 + witness_term`.
No open premise (no `TableSlotFacts` argument). -/
theorem redirect_resistance_table_of_dom
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    -- Distinct row statements & valid statement tags:
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    -- Budget, table size, and store bounds:
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    -- Campaign class:
    (hC : InClass b C)
    -- Carrier covering condition:
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))) := by
  have hExp := redirect_resistance_table_of_dom_explicit
    rows fallback entry side initial simInitial cost charges serialize exposed
    D parse pad x0 rest b dom C distinct hrowsTag hw hs hc hC hdom
  have hNum := uniform_101bit_multi_nr b m (initial.nonces.length + simInitial.nonces.length)
    hpos hw hs hc hm hinit
  dsimp only [contractCount] at hNum
  linarith

/-- Statement (1) instantiated at the canonical union carrier `dom := rrTableCarrier ... b C`.
No open premise (no `TableSlotFacts` argument). -/
theorem redirect_resistance_table
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (distinct : Function.Injective (fun j => (rows j).publicInput))
    (hrowsTag : ∀ j : Fin m, (rows j).publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let dom := rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))) :=
  redirect_resistance_table_of_dom rows fallback entry side initial simInitial cost charges
    serialize exposed D parse pad x0 rest b
    (rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C)
    C distinct hrowsTag hpos hw hs hc hm hinit hC Finset.Subset.rfl

/-- `m = 1` corollary at any finite carrier `dom ⊇ rrTableCarrier ...`:
replaces the standalone one-payment theorem by specializing the table theorem to a single row. -/
theorem redirect_resistance_one_row_of_dom
    (row : Multi.Row pivot F E)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (fun _ : Fin 1 => row) ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (fun _ : Fin 1 => row)))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hrowTag : row.publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C)
    (hdom : rrTableCarrier (fun _ : Fin 1 => row) ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩)
      side initial simInitial cost charges serialize exposed D parse pad rest b C ⊆ dom) :
    let rows : Fin 1 → Multi.Row pivot F E := fun _ => row
    let RP := MultiTable.provider rows ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))) :=
  redirect_resistance_table_of_dom (fun _ : Fin 1 => row) ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩)
    side initial simInitial cost charges serialize exposed D parse pad x0 rest b dom C
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hrowTag)
    hpos hw hs hc (by decide) hinit hC hdom

/-- `m = 1` corollary at the canonical union carrier `dom := rrTableCarrier ... b C`. -/
theorem redirect_resistance_one_row
    (row : Multi.Row pivot F E)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide (fun _ : Fin 1 => row) ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) mu nu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (x0 : AspisRR.Public)
    (rest : MultiCampaign.Rest (MultiTable.protocols (fun _ : Fin 1 => row)))
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hrowTag : row.publicInput.tag = 2)
    (hpos : 1 ≤ b.work + b.submissions + b.calls)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^20)
    (hinit : initial.nonces.length + simInitial.nonces.length ≤ 2^32)
    (hC : InClass b C) :
    let rows : Fin 1 → Multi.Row pivot F E := fun _ => row
    let RP := MultiTable.provider rows ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) side initial simInitial cost charges serialize exposed
    let RPL := MultiRpl.provider rows ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩) side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let dom := rrTableCarrier rows ⟨0, by decide⟩ (fun _ => ⟨0, by decide⟩)
      side initial simInitial cost charges serialize exposed D parse pad rest b C
    let lawB := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet
    lawB.mass (fun d => RedirectContract RP.base realSourceParser (realLog RP Env () C d)) ≤
      ((b.work + b.submissions + b.calls : Nat) : ℚ) / (2 : ℚ)^101 +
      AspisV8R19.OracleResampling.mean (fun c : AspisRR.RealKSBridge.Coins =>
        witnessAdvantageAnyX RPL.base realSourceParser RelS lawB
          (witnessAdversaryC RPL Env realSourceParser () x0 C (extPub (ManySpend.RplPrem.toInput parse) D c))) :=
  redirect_resistance_one_row_of_dom row side initial simInitial cost charges serialize exposed
    D parse pad x0 rest b _ C hrowTag hpos hw hs hc hinit hC Finset.Subset.rfl

end TableCore

end ManySpend.RrFinalM2
end

#print axioms ManySpend.RrFinalM2.redirect_resistance_table_of_dom_explicit
#print axioms ManySpend.RrFinalM2.redirect_resistance_table_of_dom
#print axioms ManySpend.RrFinalM2.redirect_resistance_table
#print axioms ManySpend.RrFinalM2.redirect_resistance_one_row_of_dom
#print axioms ManySpend.RrFinalM2.redirect_resistance_one_row
