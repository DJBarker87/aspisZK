import AspisRRFixCSwap
import RplSeparateResample
import RplSwapBoundFinal
import RplPremStructural

/-! Swap, patch-cap, and resampling provider premises of
`AspisRR.FixC.rr_delivered_generic_final_fixC_of_withheld` for `RPL := ManySpend.Rpl.provider`
and `law := ManySpend.PublicCampaign.lawInd`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplInst

open Classical V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.FiniteLaw
open AspisRR.RealCoupling AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.BlitzGlue AspisRR.FixB.Swap AspisRR.FixC.Swap

private theorem ws_eq_listExpect {X : Type} (xs : List (X × ℚ)) (f : X → ℚ) :
    ws xs f = listExpect xs f := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [ws, listExpect, List.map_cons, List.sum_cons, ih]

private theorem ind_eq_indicator {X : Type} (P : X → Prop) (x : X) :
    AspisRR.BlitzGlue.ind (P x) = indicator (P x) := by
  by_cases h : P x <;> simp [AspisRR.BlitzGlue.ind, indicator, h]

private theorem pairLaw_mass_eq {X Y : Type} (l : HonestCall.Law X) (r : HonestCall.Law Y)
    (ev : X × Y → Prop) :
    (pairLaw l r).mass ev =
      expectation l (fun x => expectation r (fun y => indicator (ev (x, y)))) := by
  rw [mass_ws, pairLaw, ws_pair, ws_eq_listExpect]
  change expectation l (fun x => ws r.weights (fun y => AspisRR.BlitzGlue.ind (ev (x, y)))) = _
  apply congrArg (expectation l); funext x
  rw [ws_eq_listExpect]
  change expectation r (fun y => AspisRR.BlitzGlue.ind (ev (x, y))) = _
  apply congrArg (expectation r); funext y
  exact ind_eq_indicator ev (x, y)

/-- Explicit swap per-read/patch slope `epsRead = 2^-186 + 107080/2^256`. -/
def rplEpsRead : ℚ := ManySpend.SimFresh.epsPProved

/-- Explicit swap constant overhead `delta0 = epsRead + 28676024/2^256`. -/
def rplDelta0 : ℚ := ManySpend.SimFresh.epsPProved + ManySpend.SimCons.epsCProved

theorem rplEpsRead_nonneg : 0 ≤ rplEpsRead := by
  unfold rplEpsRead; rw [ManySpend.SimFresh.epsPProved_eq]; positivity

theorem rplDelta0_nonneg : 0 ≤ rplDelta0 := by
  unfold rplDelta0
  exact add_nonneg rplEpsRead_nonneg ManySpend.SimCons.epsCProved_nonneg

section SwapInstance
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)
    (dom : Finset Bytes) (n : Nat)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)

set_option hygiene false in
local notation "RP_pub" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

set_option hygiene false in
local notation "RPL_inst" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

set_option hygiene false in
local notation "law_inst" => ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
    dom n rest wallet

set_option hygiene false in
local notation "olaw_inst" => ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
    dom rest

set_option hygiene false in
local notation "slaw_inst" => ManySpend.PublicCampaign.coinsLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
    n rest wallet

theorem inst_simSwapCloseBelowRP
    (cover : ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ dom)
    (hN : ManySpend.SimFresh.NonceAtom wallet)
    (calls : Nat) (hcalls : calls ≤ n) :
    SimSwapCloseBelowRP RP_pub RPL_inst calls (fun i => pairLaw olaw_inst (slaw_inst i))
      rplEpsRead rplDelta0 := by
  refine ⟨rfl, fun i hi c r x ss s => ?_⟩
  have hB := ManySpend.RplSwapBoundFinal.aspis_simSwapCloseBelowBounded
    pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges
    dom cover exposed n (s.reads.length + s.patches.length) rest wallet hN
  obtain ⟨φ, hreads, hmass, hbound⟩ := hB.2 i (lt_of_lt_of_le hi hcalls) c r x ss s (le_refl _)
  have hpairEq : ∀ ev : CallDraw Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop,
      (pairLaw olaw_inst (slaw_inst i)).mass ev =
        (ManySpend.PublicCampaign.jlawInd pivot g base words layout tower ext terminal queryPoint foldPoint dom n rest wallet i).mass ev := by
    intro ev
    rw [pairLaw_mass_eq, mass_expectation,
      ManySpend.PublicCampaign.jlawInd_product_expectation pivot g base words layout tower ext terminal queryPoint foldPoint dom n rest wallet i]
  refine ⟨φ, hreads, fun ev => by rw [hpairEq, hpairEq]; exact hmass ev, fun G hG => ?_⟩
  rw [hpairEq, hpairEq]
  have hstep := hbound G hG
  have hdeltaEq : ManySpend.RplSwapBoundFinal.swapDelta (s.reads.length + s.patches.length) =
      ((s.reads.length + s.patches.length : Nat) : ℚ) * rplEpsRead + rplDelta0 := by
    unfold ManySpend.RplSwapBoundFinal.swapDelta rplEpsRead rplDelta0
    push_cast
    ring
  rw [hdeltaEq] at hstep
  exact hstep

theorem inst_providerPatchCapBelow_120 (calls : Nat) :
    ProviderPatchCapBelow RPL_inst calls 120 :=
  fun i _ a => ManySpend.RplPrem.hPatchCap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed i
    ⟨a.context, a.request, a.statement, a.store, a.samplerCoins, a.codeCoins, a.oracle, a.state⟩

theorem inst_providerPatchCapBelow_960 (calls : Nat) :
    ProviderPatchCapBelow RPL_inst calls 960 :=
  fun i hi a => le_trans (inst_providerPatchCapBelow_120 pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed calls i hi a) (by norm_num)

theorem inst_oracleResample :
    OracleResample law_inst olaw_inst :=
  ManySpend.PublicCampaign.lawInd_oracleResample pivot g base words layout tower ext terminal queryPoint foldPoint
    dom n rest wallet

theorem inst_coinResampleBelow (calls : Nat) :
    CoinResampleBelow law_inst calls slaw_inst :=
  coinResampleBelow_of_coinResample law_inst calls slaw_inst
    (ManySpend.PublicCampaign.lawInd_coinResample pivot g base words layout tower ext terminal queryPoint foldPoint
      dom n rest wallet)

end SwapInstance
end ManySpend.RplInst
end
