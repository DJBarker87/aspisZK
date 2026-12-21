import Priv3.Core

noncomputable section
namespace V2Model
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Both distributions include wallet keys, the oracle trace, the list of honest
payment requests and the final client output. Only the real law takes witnesses. -/
theorem secure {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Live.Plan I V n Q k}
    {ownerMeter : Meter h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) Live.D1SaltPair}
    (S : Live.Setting schedule build)
    (W : Live.WorkAccountingD1 schedule build (Live.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : Live.RunningModellingPremises schedule build S.honestData keyLaw)
    (C : Live.CryptoAssumptionsD1 ownerMeter nfMeter saltMeter) :
    let μ_run := Live.runningCampaign keyLaw schedule build S.honestData M.seedLaw
    let μ_sim := Live.simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_run (Live.badSoundEvent schedule build S.honestData) ≤ min 1 (Live.overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_run (Live.badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) V2-PIN-5 running-counter privacy on the joint distribution
    Close μ_run μ_sim (pin3PrivacyBound n Q 0 0) ∧
    -- (d) Option B3 / FG.d1 duplicate-note bound
    (mass μ_run (Live.badDupNoteEvent S) ≤
      min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Joint upper bound
    (mass μ_run (fun p =>
        Live.badSoundEvent schedule build S.honestData p ∨
        Live.badRedirectEvent schedule build S.redirectTarget p ∨
        Live.badDupNoteEvent S p) ≤
      min 1 (Live.modelBound n Q k U h m)) :=
  Live.secure_of_close S W keyLaw M.keysUniform
    (fun x => V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x))
    (fun x => V2.MultiRho3.runningPrivacy v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x) (M.seedEntropy x)
      Q 0 0 (by omega) (M.rustMasked x))
    C

#print axioms secure
end V2Model
