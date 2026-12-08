import MsFinalRand

/-! Carrier invariance and unrounded base privacy on `randCarrier` for `MsFinal.provider`,
plus the carrier-inclusion lemma `randCarrier_covers_candU`.
Isolated from `R2LRepairHelperModel` / `Pin3Con` to keep Lean heap usage small. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick.AllSlots

open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal
open ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicSampler
open ManySpend.PrefixCandidates ManySpend.CampaignSplice
open V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.T1AssemblyPivot (indicator)
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open PTOP.PrivacyGame

local notation "Pw" => ManySpend.Capacity.providerReadCap

/-- Every per-call adaptive candidate union `candU` lies inside `randCarrier` on support. -/
theorem randCarrier_covers_candU
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (st0 simStart : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (n p : Nat) (outside : Bytes → State) (tailSeed : WireMulti.Seed rows)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry) (ownLaw : HonestCall.Law (Fin p → PC50))
    (ownCoins : Fin p → PC50) (hown : ownCoins ∈ support ownLaw)
    (kF : Fin n) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw mu nu side0.keys
    let rest := Own3.restOf (WireMulti.protocols rows) outside tailSeed ownCoins
    let Dbig := randCarrier W rows fallback entry st0 simStart cost charges serialize exposed
      env n p outside tailSeed C side0 rel ownLaw
    ∀ other ∈ support (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n),
      addressUnion (fun i : Candidate (prefixProgram RP0 env kF.val
          (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()) =>
        MsFinal.Candidates.dataAt rows fallback
          (startRA RP0 env kF.val
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()
            (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback) i)) ⊆ Dbig := by
  intro RP0 wallet rest Dbig other hother
  have h1 :
      MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges
        serialize exposed env n rest C kF.castSucc other ⊆
      WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP0 env n rest wallet
        (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges
          serialize exposed env n rest C) C :=
    CampaignCarrier.hybridCarrier_source RP0 env _ _ _ _ C () other hother kF.castSucc
  exact h1.trans (Finset.subset_biUnion_of_mem
    (u := fun oc =>
      let r := Own3.restOf (WireMulti.protocols rows) outside tailSeed oc
      WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP0 env n r wallet
        (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges
          serialize exposed env n r C) C) hown)

private theorem law_mass_eq_small_carrier_all
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (st0 simStart : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (q k n p : Nat) (outside : Bytes → State) (tailSeed : WireMulti.Seed rows)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry) (ownLaw : HonestCall.Law (Fin p → PC50))
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (ownCoins : Fin p → PC50) (hown : ownCoins ∈ support ownLaw)
    (w : World)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw mu nu side0.keys
    let rest := Own3.restOf (WireMulti.protocols rows) outside tailSeed ownCoins
    let Dbig := randCarrier W rows fallback entry st0 simStart cost charges serialize exposed env n p outside tailSeed C side0 rel ownLaw
    let Dsmall := WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP0 env n rest wallet
      (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges serialize exposed env n rest C) C
    (MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet).mass
      (fun d => test (pobservation (pexecution RP0 env w () C d))) =
    (MultiCampaign.law (WireMulti.protocols rows) Dsmall n rest wallet).mass
      (fun d => test (pobservation (pexecution RP0 env w () C d))) := by
  intro RP0 wallet rest Dbig Dsmall
  have hsub : Dsmall ⊆ Dbig :=
    Finset.subset_biUnion_of_mem (u := fun oc =>
      let r := Own3.restOf (WireMulti.protocols rows) outside tailSeed oc
      WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP0 env n r wallet
        (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges serialize exposed env n r C) C) hown
  rw [MultiCampaign.law_mass, MultiCampaign.law_mass]
  simp only [MultiCampaign.drawOf_oracle]
  have hswap : ∀ D : Finset Bytes,
      average (fun table : ↥D → State =>
        tapeExpect (expectation (Multi.tableSeedLaw (WireMulti.protocols rows) wallet)) n
          (fun seeds => indicator (test (pobservation (pexecution RP0 env w () C
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds
              (extendTable D rest.outside table))))))) =
      expectation (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n)
        (fun seeds => average (fun table : ↥D → State =>
          indicator (test (pobservation (pexecution RP0 env w () C
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds
              (extendTable D rest.outside table))))))) := by
    intro D
    rw [expectation_average]
    apply average_congr_enum
    intro table
    rw [expectation_tapeLaw]
  rw [hswap Dbig, hswap Dsmall]
  apply expectation_congr_support
  intro seeds hseeds
  apply Own3.average_extend_mono Dsmall Dbig hsub rest.outside
    (fun H => indicator (test (pobservation (pexecution RP0 env w () C
      (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H)))))
  intro H₁ H₂ hagree
  have hfun : (fun q : ↥Dsmall => H₁ q.val) = (fun q : ↥Dsmall => H₂ q.val) := by
    funext q; exact hagree q.val q.property
  have hres : ∀ j : Fin (n + 1),
      (pscheduled RP0 env (cutoff j.val)
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₁)
        C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₁ OracleState.empty =
      (pscheduled RP0 env (cutoff j.val)
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₂)
        C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₂ OracleState.empty := by
    intro j
    have h1 := CampaignCarrier.hybrid_receipt_restrict RP0 env
      (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n)
      (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges serialize exposed env n rest C)
      (fun j : Fin (n + 1) => cutoff j.val)
      (fun other => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside)
      C () seeds hseeds j rest.outside H₁
    have h2 := CampaignCarrier.hybrid_receipt_restrict RP0 env
      (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n)
      (MsFinal.Cut.candU W rows fallback entry side0 rel st0 simStart cost charges serialize exposed env n rest C)
      (fun j : Fin (n + 1) => cutoff j.val)
      (fun other => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside)
      C () seeds hseeds j rest.outside H₂
    have hdraw1 : {MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds rest.outside with oracle := H₁} =
        MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₁ := rfl
    have hdraw2 : {MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds rest.outside with oracle := H₂} =
        MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₂ := rfl
    dsimp only at h1 h2
    dsimp only [Dsmall, WireMulti.Campaign.commonCarrier] at hfun
    rw [hdraw1, hfun] at h1
    rw [hdraw2] at h2
    convert h1.symm.trans h2
  have hpexec : pexecution RP0 env w () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₁) =
      pexecution RP0 env w () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₂) := by
    cases w with
    | real =>
      have hmode1 := Own3.pscheduled_congr_mode_bounded RP0 env
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₁) C
        (fun _ => .real) (cutoff n) q k n p () RP0.base.initial RP0.base.simInitial 0 0 0 hclass
        (fun i hi => by simp only [cutoff, Nat.zero_add] at hi ⊢; simp [hi])
      have hmode2 := Own3.pscheduled_congr_mode_bounded RP0 env
        (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest seeds H₂) C
        (fun _ => .real) (cutoff n) q k n p () RP0.base.initial RP0.base.simInitial 0 0 0 hclass
        (fun i hi => by simp only [cutoff, Nat.zero_add] at hi ⊢; simp [hi])
      change (pscheduled RP0 env (fun _ => .real) _ C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₁ OracleState.empty =
        (pscheduled RP0 env (fun _ => .real) _ C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₂ OracleState.empty
      rw [hmode1, hmode2]
      exact hres ⟨n, Nat.lt_succ_self n⟩
    | simulated =>
      have hcut0 : (fun _ : Nat => World.simulated) = cutoff 0 := by
        funext i; simp [cutoff]
      change (pscheduled RP0 env (fun _ => .simulated) _ C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₁ OracleState.empty =
        (pscheduled RP0 env (fun _ => .simulated) _ C () RP0.base.initial RP0.base.simInitial 0 0 0).runFrom H₂ OracleState.empty
      rw [hcut0]
      exact hres ⟨0, Nat.zero_lt_succ n⟩
  rw [hpexec]

/-- Unrounded many-payment privacy bound on `MultiCampaign.law ... randCarrier`
for `MsFinal.provider` at each `ownCoins ∈ support ownLaw` (with `simStart.nonces = []`). -/
theorem multiOwn_unrounded_on_randCarrier
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (st0 simStart : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (q k n p : Nat) (outside : Bytes → State) (tailSeed : WireMulti.Seed rows)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hblank : simStart.nonces = [])
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (ownLaw : HonestCall.Law (Fin p → PC50))
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (ownCoins : Fin p → PC50) (hown : ownCoins ∈ support ownLaw)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let wallet := PublicCampaign.walletLaw mu nu side0.keys
    let rest := Own3.restOf (WireMulti.protocols rows) outside tailSeed ownCoins
    let Dbig := randCarrier W rows fallback entry st0 simStart cost charges serialize exposed env n p outside tailSeed C side0 rel ownLaw
    let L_own := MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet
    distributionDistance
      (L_own.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L_own.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
        (st0.nonces.length + st0.nonces.length)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) := by
  intro RP0 wallet rest Dbig L_own
  rw [law_mass_eq_small_carrier_all W rows fallback entry st0 simStart cost charges serialize exposed
      env q k n p outside tailSeed C side0 rel ownLaw hclass ownCoins hown .real test,
    law_mass_eq_small_carrier_all W rows fallback entry st0 simStart cost charges serialize exposed
      env q k n p outside tailSeed C side0 rel ownLaw hclass ownCoins hown .simulated test]
  have hbase := MsFinal.multiOwn_unrounded_of_env_simStart W rows fallback entry st0 simStart
    cost charges serialize exposed env q k n p rest C side0 rel distinct hV hO hclass test
  have hlen : st0.nonces.length + simStart.nonces.length ≤ st0.nonces.length + st0.nonces.length := by
    rw [hblank, List.length_nil]; omega
  exact hbase.trans (manyPaymentBound_mono_init _ _ _ _ _ _ _ _ _ _ _ hlen)

#print axioms randCarrier_covers_candU
#print axioms multiOwn_unrounded_on_randCarrier

end ManySpend.Quick.AllSlots
end
