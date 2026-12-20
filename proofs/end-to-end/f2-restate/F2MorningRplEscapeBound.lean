import F2MorningRPNoEscape
import AspisRRIdxFinalTable
import MultiRplBoundNr

/-! Quantitative raw-SHA escape bound for `MultiRpl.provider` on the original
`rrTableCarrier` and `idxTableCarrier` domains, covering all adaptive branches
and suffixes after the last submission. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RealSwap AspisRR.RealHidden AspisRR.RealSimSplit AspisRR.BlitzGlue
open AspisRR.Table AspisRR.TableEnv AspisRR.TableGlue AspisRR.Seam3.Generic
open AspisRR.FixB.Swap AspisRR.FixC.Swap
open AspisRR.RustGame AspisRRRustCtx AspisRR.RustJoin AspisRRRustMass
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRRIdxFinal AspisRREnv
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.MultiRpl ManySpend.PublicSampler
open ManySpend.Rpl ManySpend.RplInst ManySpend.RplBound ManySpend.MultiRplBound ManySpend.RrFinalM2 ManySpend.RrFix
open PTOP PTOP.Satisfier PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.LiteralByteProtocol (Decoder)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)

private abbrev Wire := ManySpend2.AspisPublication.Publication

attribute [local irreducible] Finset.univ Fintype.card

/-- Exact m-independent raw-SHA escape bound for `MultiRpl.provider` on any
carrier covering `rrTableCarrier` or `idxTableCarrier`. -/
def rplEscapeEps (b : HonestCall.Budget) : ℚ :=
  (b.calls : ℚ) *
    (((b.work + 1252 * b.calls + 1111 * b.submissions + b.calls * 120 : Nat) : ℚ) *
      rplEpsRead + rplDelta0)

theorem rplEscapeEps_nonneg (b : HonestCall.Budget) : 0 ≤ rplEscapeEps b := by
  unfold rplEscapeEps
  exact mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) rplEpsRead_nonneg) rplDelta0_nonneg)

theorem rplEscapeEps_le_term5 (b : HonestCall.Budget) (m : Nat) (hm : 1 ≤ m) :
    rplEscapeEps b ≤ term5SwapMulti b m := by
  unfold rplEscapeEps term5SwapMulti Nr NrJournal S_reads I_reads P_labels_multi
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hnat : ((b.work + 1252 * b.calls + 1111 * b.submissions + b.calls * 120 : Nat) : ℚ) ≤
      ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 +
        b.calls * (10464 * m) : Nat) : ℚ) := by
    exact_mod_cast (show b.work + 1252 * b.calls + 1111 * b.submissions + b.calls * 120 ≤
      b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 +
        b.calls * (10464 * m) by
      have h1 : 120 ≤ 10464 * m := by omega
      have h2 : b.calls * 120 ≤ b.calls * (10464 * m) := Nat.mul_le_mul_left _ h1
      omega)
  have heq1 : rplEpsRead = epsRead := rfl
  have heq2 : rplDelta0 = delta0 := rfl
  rw [heq1, heq2]
  linarith [mul_le_mul_of_nonneg_right hnat (heq1 ▸ rplEpsRead_nonneg)]

/-- Release-scale linear bound: for `b.calls ≤ 2^20`, the raw-SHA escape mass
is at most `(1 / 10^5) * (b.work + b.submissions + b.calls) / 2^100`, with no
dependence on the number of rows `m`. -/
theorem rplEscapeEps_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2 ^ 20) :
    rplEscapeEps b ≤
      ((1 : ℚ) / 10 ^ 5) * (((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100) := by
  have h1 := rplEscapeEps_le_term5 b 1 (le_refl 1)
  have h2 := term5Multi_linear_bound b 1 hc (by norm_num)
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have h3 : rplEscapeEps b * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hpow)
    linarith
  rw [mul_div_assoc', le_div_iff₀ hpow]
  exact h3

section ConcreteEscape
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

/-- Quantitative raw-SHA escape bound on any carrier `dom ⊇ rrTableCarrier`
for an `InClass b C` campaign under `MultiRpl.lawInd`. -/
theorem rpl_escape_bound_of_rrTableCarrier
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hC : AspisRREnv.InClass b C)
    (hdom : rrTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D parse pad rest b C ⊆ dom) :
    let P := MultiTable.protocols rows
    let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    let lawB := MultiRpl.lawInd P dom b.calls rest wallet
    lawB.mass (campaignEscapes RPL Env () C dom) ≤ rplEscapeEps b := by
  dsimp only
  let P := MultiTable.protocols rows
  let prm := multiRowParams rows serialize
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let RPL := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
  let Env := modelEnvT (F := F) (MultiTable.Seed rows) D parse
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let L := tableLawSpecInd P b.calls rest wallet
  let lawB := MultiRpl.lawInd P dom b.calls rest wallet
  let olawB := MultiRpl.oracleLawInd P dom rest
  let slawB := MultiRpl.coinsLawInd P b.calls rest wallet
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
  have hVerReads := hBundle.2.2.1
  have hCalls := hBundle.2.2.2.2.2.2.2.2.1
  have hBudget := hBundle.2.2.2.2.2.2.2.2.2
  have hReadsAll := MultiRpl.inst_hReads rows fallback entry side initial simInitial cost charges
    serialize exposed dom b.calls rest wallet Env b.calls (1111 * b.submissions) C hCalls hVerReads
  have hQ : ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) (fun _ => true) ≤
        b.work + 1252 * b.calls + 1111 * b.submissions := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL Env () C { d with oracle := H }))
    have h2 : readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) callerOrigin ≤ b.work :=
      (hBudget d hd H).1
    have h3 : readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) simSide ≤ 1252 * b.calls :=
      (hReadsAll d hd H).1
    have h4 : readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions :=
      (hReadsAll d hd H).2
    exact Nat.le_trans h1 (Nat.add_le_add (Nat.add_le_add h2 h3) h4)
  have hSwap := MultiRpl.inst_simSwapCloseBelowRP rows fallback entry side initial simInitial cost charges
    serialize exposed dom b.calls rest wallet hcover hN b.calls (le_refl _)
  have hOff := multiRpl_callReadsOffDomSame rows fallback entry side initial simInitial cost charges
    serialize exposed extra dom b.calls hdom
  have hCap := MultiRpl.inst_providerPatchCapBelow_120 rows fallback entry side initial simInitial cost charges
    serialize exposed b.calls
  have hResample : SwapResampleBelow lawB b.calls (fun k => pairLaw olawB (slawB k)) :=
    swapResampleBelow_of lawB olawB b.calls slawB
      (MultiRpl.inst_oracleResample rows dom b.calls rest wallet)
      (MultiRpl.inst_coinResampleBelow rows dom b.calls rest wallet b.calls)
  have hLe := campaignEscapes_swap_le RP RPL Env () dom b.calls
    (b.work + 1252 * b.calls + 1111 * b.submissions) 120
    (fun k => pairLaw olawB (slawB k)) rplEpsRead rplDelta0
    rplEpsRead_nonneg rplDelta0_nonneg hSwap hOff hCap lawB hResample C hCalls hQ
  have hZero := rp_escape_mass_zero rows fallback entry side initial simInitial cost charges
    serialize exposed Env b.calls rest wallet
    (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed Env b.calls rest C)
    C dom hcommon
  rw [hZero, zero_add] at hLe
  exact hLe

/-- Quantitative raw-SHA escape bound on `idxTableCarrier` for every tag
permutation `s : Equiv.Perm State` and every `OwnInClass own b A` caller. -/
theorem rpl_escape_bound_of_idxTableCarrier
    {W : Type}
    (side : Multi.ScheduleSide rows fallback entry walletMu walletNu 0)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (D : Decoder) (d0 pad : Input)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI EntryContext Bytes State Unit)
    (hA : OwnInClass own b A)
    (hdom : idxTableCarrier rows fallback entry side initial simInitial cost charges serialize exposed
      D d0 pad rest own b A ⊆ dom)
    (s : Equiv.Perm State) :
    let side_s := sideTag side s
    let RPL_s := MultiRpl.provider rows fallback entry side_s initial simInitial cost charges serialize exposed
    let Env := modelEnvT (F := F) (MultiTable.Seed rows) D rustParser
    let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
    let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
    let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
    let wallet_s := PublicCampaign.walletLaw (muTag s walletNu) (nuTag s walletNu) side_s.keys
    let lawB_s := MultiRpl.lawInd (MultiTable.protocols rows) dom b.calls rest wallet_s
    lawB_s.mass (campaignEscapes RPL_s Env () Cmod_s dom) ≤ rplEscapeEps b := by
  dsimp only
  let side_s := sideTag side s
  let A_s := untag (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own () A
  let Cctx_s := inlineFree (fun _ _ => ()) ownTriv A_s () 0
  let Cmod_s := toModel (Witness := ManySpend.Witness F) (pubOf d0) adm Cctx_s
  have hA_s : OwnInClass ownTriv b A_s :=
    untag_inClass (W' := Unit) (fun x => (tag s x).val) (fun _ _ => ()) own ownTriv b () A hA
  have hCctx : CtxInClass b Cctx_s :=
    ctxInClass_inlineFree (fun _ _ => ()) ownTriv b A_s () 0 hA_s
  have hCmod : InClass b Cmod_s :=
    inClass_toModel (Witness := ManySpend.Witness F) (pubOf d0) adm b Cctx_s hCctx
  have hdom_s : rrTableCarrier rows fallback entry side_s initial simInitial cost charges serialize exposed
      D rustParser pad rest b Cmod_s ⊆ dom := fun x hx =>
    hdom (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hx⟩)
  exact rpl_escape_bound_of_rrTableCarrier rows fallback entry side_s initial simInitial
    cost charges serialize exposed D rustParser pad rest b dom Cmod_s hCmod hdom_s

end ConcreteEscape

#print axioms rplEscapeEps_linear_bound
#print axioms rpl_escape_bound_of_rrTableCarrier
#print axioms rpl_escape_bound_of_idxTableCarrier
end AspisE2E.F2Morning.Probe
