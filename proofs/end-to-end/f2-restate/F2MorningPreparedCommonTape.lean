import F2MorningCommonCampaignLaw

/-! The receipt-backed prepared lift recovers both the original dependent
protocol tag and its correctly typed view of the common ROM tape. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall F2Night F2Average F2Fac
open ManySpend ManySpend.Multi ManySpend.RrFix
open PTOP.R2L PTOP.Satisfier PVSim.Causal Aeneas.Std
open AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

def projectROMCoins {D n : Nat} (P : ProtSig) (cover : ∀ j, (rowDraw (P.2 j)).Covered D)
    (coins : ROMCoins D n) : Fin n → ReplayCoin P.2 :=
  fun i => fromCommonOrdinals P.2 cover (coins i)

private theorem projectROMCoins_congr {D n : Nat} (P Q : ProtSig) (e : P = Q)
    (cover : ∀ j, (rowDraw (Q.2 j)).Covered D) (coins : ROMCoins D n) :
    ∃ h : ∀ j, (rowDraw (P.2 j)).Covered D,
      HEq (projectROMCoins P h coins) (projectROMCoins Q cover coins) := by
  cases e
  exact ⟨cover, HEq.rfl⟩

/-- Public reconstruction can choose the actual deterministic projection
of the common tape once the existing challenge answers fill the mask. -/
theorem chronological_common_tape {I : Type} (Phi : Law I) (H : I → List U8 → DeliveryDigest)
    (ctrl : Native.Policy) (choose : Live.Propose) (n : Nat) (hist : List Native.Receipt)
    (raw : I → Native.Tape n) (fb : Fin (2^20) → PreparedWalletPlan)
    (eg : List Q4 → Bool) (tg g4 : PublicChallenges7 → Bool) (calls : Nat) :
    let issued := fun i => Live.output (H i) ctrl choose n hist (raw i)
    let sched := fun i => Live.rows (issued i)
    let tags := fun i => Live.tag (issued i)
    let D := campaignDemand Phi (Sim.protocolsAt sched)
    ∀ (hn : ∀ i, 0 < (sched i).length) (u : Fin (2^20)) (i : I)
      (hi : i ∈ Phi.weights.map Prod.fst) (coins : ROMCoins D calls),
    let p := Live.plans sched hn H tags fb u i
    let nfs := p.salts.map (R0P.nullifierHash (scheduleTraceKey sched hn i u))
    let P := restoreProtocols eg tg g4 p nfs
    (∀ j : Fin (sched i).length, I3.CompileReturn32 (sched i)[j].payment (sched i)[j].compiled) →
    (∀ j : Fin (sched i).length, (sched i)[j].effects.earlyGuard = eg ∧
      (sched i)[j].effects.traceGuard = tg ∧ (sched i)[j].effects.guard4 = g4) →
    ∃ cover : ∀ j, (rowDraw (P.2 j)).Covered D,
      HEq (projectROMCoins P cover coins)
        (projectROMCoins (Sim.protocolsAt sched i)
          (campaignDemand_covers Phi (Sim.protocolsAt sched) i hi) coins) := by
  intro issued sched tags D hn u i hi coins p nfs P hReturn hGuards
  exact projectROMCoins_congr P (Sim.protocolsAt sched i)
    ((chronological_selector Phi H ctrl choose n hist raw fb eg tg g4 hn u i hReturn hGuards).2)
    (campaignDemand_covers Phi (Sim.protocolsAt sched) i hi) coins

#print axioms chronological_common_tape
end AspisE2E.F2Morning.Probe
