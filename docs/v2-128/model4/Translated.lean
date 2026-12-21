import model4.Source
import model4.Helper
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

namespace Faerie
open V2.Sound V2.Sound.IOP V2.Helper3 V2.ZK3.Campaign.Seeded.Online.Wire.Joint
variable {s : Payment.Statement} {t : IOP.Witness M} (a : Inputs s t)

def translated : ActiveFn := fun x z k =>
  let get := Function.invFun (@Aeneas.Std.Result.ok Column)
  if h : k.val < 211 then
    decode (atRow (get (call a x z.1)) (Payment.number (Payment.perm.symm (rustActiveRow ⟨k.val,h⟩))))
  else
    decode (atRow (get (call a x z.2)) (Payment.number (Payment.perm.symm (rustActiveRow ⟨k.val-211,by omega⟩))))

theorem translatedEq (law : LocalSteps a) : translated a = rustActOf s t := by
  funext x z k
  obtain ⟨u,h₁,v₁⟩ := helperRows a law x z.1
  obtain ⟨v,h₂,v₂⟩ := helperRows a law x z.2
  simp only [translated,h₁,h₂,Function.leftInverse_invFun Aeneas.Std.Result.ok_injective _]
  split
  · rw [v₁]
    unfold rustActOf rustHelperOne
    rw [dite_eq_left (by assumption)]
    rfl
  · rw [v₂]
    unfold rustActOf rustHelperOne
    rw [dite_eq_right (by assumption)]
    rfl

#print axioms translatedEq
end Faerie

open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire.Joint
theorem secure_translated {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Live.Plan I V n Q k}
    {ownerMeter : Meter h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Live.Setting schedule build)
    (W : Live.WorkAccounting schedule build (Live.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (srcLaw : ∀ x, PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x)))
    (srcEntropy : ∀ x, V2.MultiRho3.CSPRNGUniform (srcLaw x))
    (actual : ∀ x, V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x) →
      PMF (Live.CampaignOut I V))
    (refines : ∀ x, V2.MultiRho3.RefinesUntilFailure v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x) (actual x))
    (args : ∀ x j, Faerie.Inputs
      (statement ((build (publish schedule x)).family j)).statement
      (Attempted.coeffWitness (S.honestData x j).2.1.1))
    (steps : ∀ x j, Faerie.LocalSteps (args x j))
    (masked : ∀ x j, IsRealMasked v2EquivF_comp
      (statement ((build (publish schedule x)).family j))
      (Attempted.coeffWitness (S.honestData x j).2.1.1)
      (Faerie.translated (args x j))
      (S.honestData x j).2.2.2)
    (C : Live.CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_src := Live.sourceCampaign keyLaw schedule build S.honestData srcLaw actual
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
  secure_source S W keyLaw
    { keysUniform := hkeys
      srcLaw := srcLaw
      srcEntropy := srcEntropy
      actual := actual
      refines := refines
      rustMasked := fun x j => by
        rw [← Faerie.translatedEq (args x j) (steps x j)]
        exact masked x j }
    C

#print axioms secure_translated
end V2Model
