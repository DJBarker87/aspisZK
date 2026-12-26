import model4.Wire
import priv3.Secure
import Priv3.Aborts

noncomputable section
namespace V2Model
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

namespace Live
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.ZK3.Campaign.Seeded.Online.Wire.Attempted V2.Helper3

def sourceCampaign {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (srcLaw : ∀ x, PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publish d x)).family
      (record (build (publish d x)).client [] []) (w x)))
    (actual : ∀ x, V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publish d x)).family
      (record (build (publish d x)).client [] []) (w x) →
      PMF (CampaignOut I V)) :
    PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x =>
    ((srcLaw x).bind (actual x)).map fun out => (x, out)

structure SourceModellingPremises {I V : Type} {h m n Q k : ℕ}
    (schedule : Schedule h m) (build : Public h m → Plan I V n Q k)
    (honestData : ∀ x, HonestData (build (publish schedule x)).family)
    (keyLaw : PMF (Keys h)) where
  keysUniform : WalletKeysIndependentUniform keyLaw
  srcLaw : ∀ x, PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x))
  srcEntropy : ∀ x, V2.MultiRho3.CSPRNGUniform (srcLaw x)
  actual : ∀ x, V2.MultiRho3.SourceCoins v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x) →
    PMF (Exchange.Trace × List I × V)
  refines : ∀ x, V2.MultiRho3.RefinesUntilFailure v2EquivF_comp
    (build (publish schedule x)).family
    (record (build (publish schedule x)).client [] []) (honestData x) (actual x)
  rustMasked : ∀ x j,
    IsRealMasked v2EquivF_comp
      (statement ((build (publish schedule x)).family j))
      (coeffWitness (honestData x j).2.1.1)
      (rustActOf (statement ((build (publish schedule x)).family j)).statement
        (coeffWitness (honestData x j).2.1.1))
      (honestData x j).2.2.2

end Live

theorem secure_source {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Live.Plan I V n Q k}
    {ownerMeter : Meter h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Live.Setting schedule build)
    (W : Live.WorkAccounting schedule build (Live.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : Live.SourceModellingPremises schedule build S.honestData keyLaw)
    (C : Live.CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_src := Live.sourceCampaign keyLaw schedule build S.honestData M.srcLaw M.actual
    let μ_sim := Live.simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_src (Live.badSoundEvent schedule build S.honestData) ≤ min 1 (Live.overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_src (Live.badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) PIN-3 source privacy on the joint distribution
    Close μ_src μ_sim (pin3PrivacyBound n Q 0 0) ∧
    -- (d) PIN-3 empty-slot exclusion and duplicate-note bound
    (mass μ_src (Live.badDupNoteEvent S) ≤
      min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Joint upper bound
    (mass μ_src (fun p =>
        Live.badSoundEvent schedule build S.honestData p ∨
        Live.badRedirectEvent schedule build S.redirectTarget p ∨
        Live.badDupNoteEvent S p) ≤
      min 1 (Live.modelBound n Q k U h m)) :=
  Live.secure_of_close S W keyLaw M.keysUniform
    (fun x => (M.srcLaw x).bind (M.actual x))
    (fun x => V2.MultiRho3.sourcePrivacy v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x)
      (M.srcLaw x) (M.srcEntropy x) (M.actual x) (M.refines x)
      Q 0 0 (by omega) (M.rustMasked x))
    C

#print axioms secure_source
end V2Model
