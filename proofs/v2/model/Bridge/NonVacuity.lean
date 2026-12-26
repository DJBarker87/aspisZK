import model.NonVacuity
import model.Bridge.Fixture

/- The concrete transfer is prior history. We use a single oracle
request and an invalid submission. No PIN-2 replay witness is used. -/
noncomputable section
namespace V2Model.Bridge

open V2.Redirect V2.Redirect2 V2.Redirect2.Joint V2.Campaign V2.SimSound V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.P15 V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ProverRefine2 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


def one : Schedule 1 1 := ⟨id,fun _ => demoDep0.salt⟩

def buildOne (_ : Public 1 1) : Plan Empty Bool 0 1 1 :=
  ⟨Empty.elim, .ask [] fun d => .done (PMF.pure (decide (d = 0))), fun _ _ => demoOffer⟩

def history : Setting one buildOne where
  redirectTarget _ i := i.elim
  redirectTarget_same_nullifier _ i := i.elim
  honestData _ i := i.elim
  honestGeom _ i := i.elim
  honestExtra _ i := i.elim
  honestLink _ i := i.elim
  poolDeposits _ _ := [demoDep0,demoDep1]
  poolDepositsValid _ _ := demoPoolDeposits_valid
  priorSpends _ _ := [demoSpend0]
  priorSpendsValid _ _ := demoPriorSpends_valid
  acceptedSpends _ _ := []
  acceptedSpendsValid _ _ _ h := by simp at h
  acceptedSpendsDistinctNf _ _ _ _ h := by simp at h
  acceptedSpendsDisjointPrior _ _ _ _ _ h := by simp at h
  dupClaim _ := none

def inputs : RunningModellingPremises one buildOne history.honestData
    (V2.ZK.uniformOfFintype (Keys 1)) where
  keysUniform := rfl
  seedLaw _ := demoProductLaw _ _
  seedEntropy _ := rfl
  rustMasked _ i := i.elim

private theorem noneOnEmpty (z : Exchange.Trace) (i : Fin 1) :
    (runBatch z (fun _ : Fin 1 => demoOffer)).val i = none := by
  unfold runBatch
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val]
  dsimp only
  unfold demoOffer V2.Cost3.extractFromByteIndexV3M V2.Cost3.replayByteTranscriptM
  rw [V2.Cost.CostM.bind_val, V2.Cost.CostM.bind_val]
  have hfmt : (V2.Cost3.checkFormatM
      (publicBytes (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).data
        (pubPayment (owner (fun _ => 0)) (nf (keyInput (fun _ => 0)))).envelope) []).val = false := by
    unfold V2.Cost3.checkFormatM
    simp [V2.Cost.CostM.bind_val]
  rw [hfmt]
  simp


theorem noOpening (p : Public 1 1) (sw : Tape 0 1) (i : Fin 1) :
    algorithm buildOne p sw i = none := by
  unfold algorithm candidates
  exact congrArg (Option.map V2.Redirect.opening)
    (noneOnEmpty (sim (buildOne p).family (buildOne p).client sw).tr_pure_final i)

private theorem ownerBound_nonneg_all (t h m : ℕ) : (0 : ℚ) ≤ ownerBound t h m := by
  unfold ownerBound
  split_ifs with hc
  · have h1 : (0 : ℚ) ≤ pM ^ 10 - t := by linarith [hc.2]
    have h2 : (0 : ℚ) ≤ pM ^ 14 - t := by
      have : (pM : ℚ) ^ 10 ≤ pM ^ 14 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
      linarith [hc.2]
    have h3 : (0 : ℚ) ≤ pM ^ 24 - t - h - 2 * m := by
      have : (pM : ℚ) ^ 10 * 2 ≤ pM ^ 24 := by norm_num [pM]
      have hm : ((h : ℚ) + 2 * (m : ℚ)) ≤ (t : ℚ) := by exact_mod_cast hc.1
      linarith [hc.2]
    have h4 : (0 : ℚ) ≤ pM ^ 24 - t := by
      have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
      linarith [hc.2]
    exact le_min zero_le_one (by positivity)
  · norm_num

private theorem crBound_nonneg_all (t : ℕ) : (0 : ℚ) ≤ crBound t := by
  unfold crBound
  split_ifs with hc
  · have : (pM : ℚ) ^ 10 ≤ pM ^ 24 := pow_le_pow_right₀ (by norm_num [pM]) (by decide)
    have h4 : (0 : ℚ) ≤ pM ^ 24 - t := by linarith
    exact le_min zero_le_one (by positivity)
  · norm_num

def ownerMeter : Meter 1 1 1 (Tape 0 1) :=
  fun _ _ a cost => (∀ p sw i, a p sw i = none) ∧ ∀ p sw, 1 ≤ cost p sw

def nfMeter : WorkMeter (Keys 1 × Tape 0 1) NullifierPair :=
  fun _ a cost => (∀ ω pr, a ω = some pr → ¬ pr.valid) ∧ ∀ ω, 1 ≤ cost ω

def saltMeter : WorkMeter (Keys 1 × Tape 0 1) SaltCollisionPair :=
  fun _ a cost => (∀ ω pr, a ω = some pr → ¬ pr.valid v2FaerieSaltSpec) ∧ ∀ ω, 1 ≤ cost ω

theorem consistent :
    CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter where
  ownerNfPre d μ a t hmet := by
    obtain ⟨_, ⟨hnone, _⟩, _⟩ := hmet
    have h0 : V2.Redirect2.avg (fun x : Keys 1 =>
        V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω))) = 0 := by
      have hzero : ∀ x : Keys 1,
          V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω)) = 0 := by
        intro x
        have hf : (fun ω => guessed x (a (publish d x) ω)) = fun _ => False := by
          funext ω
          apply propext
          refine ⟨?_, False.elim⟩
          rintro ⟨i, y, hy, _⟩
          rw [hnone (publish d x) ω i] at hy
          cases hy
        rw [hf]
        unfold V2.Campaign.mass V2.ZK.yes; simp
      rw [show (fun x : Keys 1 =>
          V2.Campaign.mass μ (fun ω => guessed x (a (publish d x) ω))) = fun _ => 0 from funext hzero,
        V2.Redirect2.avg_const]
    rw [h0]
    exact_mod_cast ownerBound_nonneg_all t 1 1
  nullifierCR μ a t hmet := by
    obtain ⟨_, ⟨hinv, _⟩, _⟩ := hmet
    have hf : (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) = fun _ => False := by
      funext ω
      apply propext
      refine ⟨fun ⟨pr, h1, h2⟩ => hinv ω pr h1 h2, False.elim⟩
    rw [hf]
    have h0 : V2.Campaign.mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    rw [h0]
    exact_mod_cast crBound_nonneg_all t
  faerieSaltCR μ a t hmet := by
    obtain ⟨_, ⟨hinv, _⟩, _⟩ := hmet
    have hf : (fun ω => ∃ pr, a ω = some pr ∧ pr.valid v2FaerieSaltSpec) = fun _ => False := by
      funext ω
      apply propext
      refine ⟨fun ⟨pr, h1, h2⟩ => hinv ω pr h1 h2, False.elim⟩
    rw [hf]
    have h0 : V2.Campaign.mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    rw [h0]
    exact_mod_cast saltCRBound_nonneg t


theorem paid : WorkAccounting one buildOne (derivedLedgerOfTape history) history.dupClaim
    ownerMeter nfMeter saltMeter 1 where
  ownerAccounted := ⟨noOpening, fun _ _ => Nat.le_add_right 1 _⟩
  nfAccounted _ := by
    refine ⟨fun _ => 1, ⟨?_, fun _ => le_rfl⟩, fun _ => (by decide : 1 ≤ work 0 1 1 1)⟩
    intro ⟨x,sw⟩ pr hp
    have a := noOpening (publish one x) sw 0
    simp [nfReduction,List.finRange_succ,a,history] at hp
  saltAccounted _ := by
    refine ⟨fun _ => 1, ⟨?_, fun _ => le_rfl⟩, fun _ => (by decide : 1 ≤ work 0 1 1 1)⟩
    intro ⟨x,sw⟩ pr hp
    cases hp

/-- An empty query log cannot describe the single-request client. This
witness to failure is outside the support of the simulation. -/
theorem failurePossible :
    ∃ p : Keys 1 × CampaignOut Empty Bool, badDupNoteEvent history p := by
  refine ⟨(fun _ _ => 0, ([], [], false)), ?_⟩
  rintro ⟨sw,_,eq,_⟩
  have traceEq := congrArg (fun v : View Empty => v.1.length) eq
  dsimp only [projectView] at traceEq
  unfold V2.Campaign.seen V2.Campaign.sim buildOne at traceEq
  dsimp only at traceEq
  unfold execSim at traceEq
  split at traceEq <;> simp [execSim] at traceEq

/-- All arguments of the running theorem are instantiated. The six extra
links are checked separately on the transfer from the prior ledger. -/
theorem nonvacuous_secure :
    let μ := runningCampaign (V2.ZK.uniformOfFintype (Keys 1)) one buildOne history.honestData inputs.seedLaw
    (∀ x sw, derivedLedgerOfTape history x sw = demoPin3Ledger) ∧
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) demoPin3Ledger ∧
    Pin3TraceExtra {demoOffer.pay.toStatement with transfer := true} fixtureRows ∧
    V2.Campaign.mass μ (fun p =>
      badSoundEvent one buildOne history.honestData p ∨
      badRedirectEvent one buildOne history.redirectTarget p ∨
      badDupNoteEvent history p) ≤ min 1 (modelBound 0 1 1 1 1 1) := by
  have sec := V2Model.secure_bridge_pin2 history paid _ inputs consistent
  exact ⟨fun _ _ => rfl, demoPin3Ledger_valid, (fixture_valid _).2, sec.2.2.2.2⟩

#print axioms failurePossible
#print axioms nonvacuous_secure
end V2Model.Bridge
