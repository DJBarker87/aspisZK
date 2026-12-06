import MultiRplTrMonitor
import MultiPrivacyFinal
import Multi2Camp

/-! Pure privacy-lane unrounded visible transport for `MultiTable.provider` at
`MultiCampaign.law` (no soundness-lane imports):
* `visibleTransport_law_unrounded`: at `C`'s own `MultiCampaign.commonCarrier`
  `DC`, discharges `Applicability`, `logHorizon`, and `prefixFootprint` via
  `Multi2Camp` / `Multi2Cover` and applies `MultiPrivacyFinal.privacy_unrounded`.
* `law_sim_observation_carrier` / `law_real_observation_carrier`: exact carrier
  invariance on `MultiCampaign.law` for every `dom ⊇ DC`.
* `visibleTransport_law_unrounded_of_superset`: unrounded visible-view distance
  bound on `MultiCampaign.law` at every `dom ⊇ DC`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRplTr

open V1Close
open ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open ManySpend.TraceFold ManySpend.MultiCut
open HonestCall HonestCall.Rev2
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate55fP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

attribute [local irreducible] callDraw callStore tapeExpect simLaw Finset.univ Fintype.card

local notation "Wire" => ManySpend2.AspisPublication.Publication

/-- Unrounded transport bound `eps0` matching `ManySpend.RplEps0.eps0Unrounded`
(defined here without importing `RplEps0Transport` to stay purely in the privacy lane). -/
def tableEps0Unrounded (n V Pw Np initLen : Nat) (epsChk : ℚ) (b : Budget) : ℚ :=
  ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K initLen
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    epsChk ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
    (ManySpend.CampaignBound.footprintT V Pw Np b)

section TablePrivacy

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RP" =>
  MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed

set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows

set_option hygiene false in
local notation "P" => MultiTable.protocols rows

variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)

/-- Unrounded visible-view distance bound for `MultiTable.provider` at
`MultiCampaign.law` on `C`'s own `MultiCampaign.commonCarrier`. -/
theorem visibleTransport_law_unrounded
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (b : Budget) (horizon : b.calls ≤ n)
    (V Pw Np : Nat)
    (verifyReads : ∀ (pub : Wire) (H : Bytes → State), ManySpend.FiniteTree.queries H (env.verify pub) ≤ V)
    (ownReads : ∀ (x : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F) (seed : Seed) (H : Bytes → State),
      ManySpend.FiniteTree.queries H (env.ownProve x pub w seed) ≤ Pw)
    (realBudget : CampaignBudget (RP).base env ()
      (MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu side.keys)) b .real C)
    (simBudget : PCampaignBudget RP env ()
      (MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu side.keys)) b .simulated C)
    (proveBudget : ∀ (world : World), ∀ d ∈
      (MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu side.keys)).weights.map Prod.fst,
      (positions (entries (pexecution RP env world () C d).journal)
        ManySpend.CampaignBound.isOwnReply).length ≤ Np)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      ((MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu side.keys)).mass
        (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest (PublicCampaign.walletLaw mu nu side.keys)
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest (PublicCampaign.walletLaw mu nu side.keys)).mass
        (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      tableEps0Unrounded n V Pw Np (initial.nonces.length + simInitial.nonces.length) epsChk b := by
  let wallet := PublicCampaign.walletLaw mu nu side.keys
  let MC := ManySpend.CampaignBound.monitorC b.work b.submissions b.calls Np (ManySpend.CampaignBound.inline C)
  let U := MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C
  let UM := MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest MC
  let DC := MultiCampaign.commonCarrier P RP env n rest wallet U C
  let DM := MultiCampaign.commonCarrier P RP env n rest wallet UM MC
  let LC := MultiCampaign.law P DC n rest wallet
  let LM := MultiCampaign.law P DM n rest wallet
  have hB : ManySpend.CampaignBound.CBounded MC b.work b.submissions b.calls Np :=
    ManySpend.CampaignBound.monitor_bounded _ _ _ _ _ (ManySpend.CampaignBound.inline_inlined C)
  have exactW : ∀ world : World, (∀ d ∈ LC.weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env world () C d).journal)) →
      ∀ d ∈ LC.weights.map Prod.fst, pexecution RP env world () MC d = pexecution RP env world () C d := by
    intro world hb d hd
    obtain ⟨h1, h2, h3⟩ := ManySpend.CampaignBound.budgeted_counts b _ (hb d hd)
    exact ManySpend.CampaignBound.endpoint_exact RP env world () C d _ _ _ _ h1 h2 h3
      (by rw [ManySpend.CampaignBound.prove_count]; exact proveBudget world d hd)
  have realE : ∀ d ∈ LC.weights.map Prod.fst,
      Budgeted b (entries (pexecution RP env .real () C d).journal) := by
    intro d hd
    rw [(pexecution_real RP env () C d).2.1]
    exact realBudget d hd
  have realBudget' : CampaignBudget (RP).base env () LC b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, exactW .real realE d hd]
    exact realE d hd
  have high : ∀ d : Draw Unit Bytes State Seed,
      pscheduledExecution RP env (cutoff n) () MC d = pexecution RP env .real () MC d :=
    fun d => ManySpend.Cover.bounded_high RP env MC b.work b.submissions b.calls Np n hB horizon () d
  have ownBudget : ∀ d ∈ ManySpend.FiniteLaw.support LC,
      Budgeted b (entries (pscheduledExecution RP env (cutoff n) () MC d).journal) := by
    intro d hd
    rw [high, (pexecution_real RP env () MC d).2.1]
    exact realBudget' d (List.mem_toFinset.mp hd)
  have transported := monitor_property_carrier P RP env n rest wallet U C
    b.work b.submissions b.calls Np DM ⟨n, Nat.lt_succ_self n⟩
    (fun z => Budgeted b (entries z.journal)) ownBudget
  have realBudgetM : CampaignBudget (RP).base env () LM b .real MC := by
    intro d hd
    rw [← (pexecution_real RP env () MC d).2.1, ← high d]
    exact transported d (List.mem_toFinset.mpr hd)
  have massEq : ∀ world : World,
      LC.mass (fun d => test (pobservation (pexecution RP env world () MC d))) =
      LM.mass (fun d => test (pobservation (pexecution RP env world () MC d))) := by
    intro world
    cases world with
    | real =>
      have e := law_monitor_own_carrier P RP env n rest wallet U C
        b.work b.submissions b.calls Np UM ⟨n, Nat.lt_succ_self n⟩
        (fun z => test (pobservation z))
      have hhi : (fun d => test (pobservation (pscheduledExecution RP env (cutoff n) () MC d))) =
          (fun d => test (pobservation (pexecution RP env .real () MC d))) := by
        funext d; rw [high]
      rw [← hhi]; exact e
    | simulated =>
      have e := law_monitor_own_carrier P RP env n rest wallet U C
        b.work b.submissions b.calls Np UM ⟨0, Nat.zero_lt_succ n⟩
        (fun z => test (pobservation z))
      have hlow : (fun d => test (pobservation (pscheduledExecution RP env (cutoff 0) () MC d))) =
          (fun d => test (pobservation (pexecution RP env .simulated () MC d))) := by
        funext d; rw [HonestCall.hybrid_low_endpoint]; rfl
      rw [← hlow]; exact e
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () MC d).journal →
        j < n :=
    fun mode d j r x hm => Nat.lt_of_lt_of_le
      (ManySpend.CampaignBound.bounded_horizon RP env mode () MC d _ _ _ _ hB j r x hm) horizon
  have pf : ∀ (m' j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (MultiProg.front rows fallback entry side initial simInitial cost charges
        serialize exposed env MC (cutoff m') j d).final).length : ℚ) + 1 ≤
        ManySpend.CampaignBound.footprintT V Pw Np b := by
    intro m' j d
    have h := ManySpend.Multi2.multi_front_footprint rows fallback entry side initial simInitial cost charges
      serialize exposed env MC V Pw verifyReads ownReads b.work b.submissions b.calls Np hB (cutoff m') j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampaignBound.footprintT
    exact_mod_cast h1
  have app : MultiCut.Applicability rows fallback entry side initial simInitial cost charges serialize exposed
      env n rest MC
      (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
      (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro kF test' other outside h
      exact ManySpend.CampaignBound.prefix_capacity RP env V Pw ManySpend.Capacity.providerReadCap
        verifyReads ownReads
        (fun world d i x r st ss H s => ManySpend.Multi2.multi_call_reads rows fallback entry side initial simInitial
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _
    · intro kF test' other outside h obs
      exact ManySpend.CampaignBound.after_capacity RP env V Pw ManySpend.Capacity.providerReadCap
        verifyReads ownReads
        (fun world d i x r st ss H s => ManySpend.Multi2.multi_call_reads rows fallback entry side initial simInitial
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
    · exact ManySpend.Multi2.multi_coverSim rows fallback entry side initial simInitial cost charges serialize exposed
        env n rest MC distinct
    · intro kF test' other outside h r deliver next st ss j o _ σ tape
      exact ManySpend.CampaignBound.after_capacity RP env V Pw ManySpend.Capacity.providerReadCap
        verifyReads ownReads
        (fun world d i x r st ss H s => ManySpend.Multi2.multi_call_reads rows fallback entry side initial simInitial
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
  have key := MultiCut.privacy_unrounded rows fallback entry side initial simInitial cost charges serialize exposed
    env n rest MC
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    (ManySpend.CampaignBound.bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np)
    distinct app b horizon realBudgetM logH
    (ManySpend.CampaignBound.footprintT V Pw Np b) pf test
  have original : ∀ world : World,
      LC.mass (fun d => test (pobservation (pexecution RP env world () C d))) =
      LC.mass (fun d => test (pobservation (pexecution RP env world () MC d))) := by
    intro world
    apply ManySpend.CampaignBound.mass_congr
    intro d hd
    cases world with
    | real => simp only [exactW .real realE d hd]
    | simulated => simp only [exactW .simulated simBudget d hd]
  change distributionDistance (LC.mass _) (LC.mass _) ≤ _
  rw [original .real, original .simulated, massEq .real, massEq .simulated]
  exact key

/-- Exact carrier invariance of the simulated visible-view distribution under
`MultiCampaign.law` for any `dom` containing `C`'s `commonCarrier`. -/
theorem law_sim_observation_carrier
    (wallet : Law PC50)
    (dom : Finset Bytes)
    (hsub : MultiCampaign.commonCarrier P RP env n rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C ⊆ dom)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    (MultiCampaign.law P dom n rest wallet).mass
      (fun d => test (pobservation (pexecution RP env .simulated () C d))) =
    (MultiCampaign.law P
      (MultiCampaign.commonCarrier P RP env n rest wallet
        (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
      n rest wallet).mass
      (fun d => test (pobservation (pexecution RP env .simulated () C d))) := by
  let U := MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C
  have e := law_common_scheduled P RP env n rest wallet U C dom hsub ⟨0, Nat.zero_lt_succ n⟩
    (fun z => test (pobservation z))
  have hlow : (fun d => test (pobservation (pscheduledExecution RP env (cutoff 0) () C d))) =
      (fun d => test (pobservation (pexecution RP env .simulated () C d))) := by
    funext d; rw [HonestCall.hybrid_low_endpoint]; rfl
  rw [← hlow]; exact e.symm

/-- Exact carrier invariance of the real visible-view distribution under
`MultiCampaign.law` for any `dom` containing `C`'s `commonCarrier`. -/
theorem law_real_observation_carrier
    (wallet : Law PC50)
    (b : Budget) (horizon : b.calls ≤ n)
    (dom : Finset Bytes)
    (hsub : MultiCampaign.commonCarrier P RP env n rest wallet
      (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C ⊆ dom)
    (hbDom : CampaignBudget (RP).base env () (MultiCampaign.law P dom n rest wallet) b .real C)
    (hbDC : CampaignBudget (RP).base env ()
      (MultiCampaign.law P
        (MultiCampaign.commonCarrier P RP env n rest wallet
          (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
        n rest wallet) b .real C)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    (MultiCampaign.law P dom n rest wallet).mass
      (fun d => test (pobservation (pexecution RP env .real () C d))) =
    (MultiCampaign.law P
      (MultiCampaign.commonCarrier P RP env n rest wallet
        (MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
      n rest wallet).mass
      (fun d => test (pobservation (pexecution RP env .real () C d))) := by
  let U := MultiCut.candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C
  let DC := MultiCampaign.commonCarrier P RP env n rest wallet U C
  have hDomEq :
      (MultiCampaign.law P dom n rest wallet).mass
        (fun d => test (pobservation (pexecution RP env .real () C d))) =
      (MultiCampaign.law P dom n rest wallet).mass
        (fun d => test (pobservation (pscheduledExecution RP env (cutoff b.calls) () C d))) := by
    apply ManySpend.CampaignBound.mass_congr
    intro d hd
    rw [HonestCall.RevSum.phybrid_high_full RP env () _ b C hbDom d hd]
  have hDCEq :
      (MultiCampaign.law P DC n rest wallet).mass
        (fun d => test (pobservation (pexecution RP env .real () C d))) =
      (MultiCampaign.law P DC n rest wallet).mass
        (fun d => test (pobservation (pscheduledExecution RP env (cutoff b.calls) () C d))) := by
    apply ManySpend.CampaignBound.mass_congr
    intro d hd
    rw [HonestCall.RevSum.phybrid_high_full RP env () _ b C hbDC d hd]
  change (MultiCampaign.law P dom n rest wallet).mass _ = (MultiCampaign.law P DC n rest wallet).mass _
  rw [hDomEq, hDCEq]
  exact (law_common_scheduled P RP env n rest wallet U C dom hsub
    ⟨b.calls, Nat.lt_succ_of_le horizon⟩ (fun z => test (pobservation z))).symm

end TablePrivacy
end ManySpend.MultiRplTr
end
