import model5.Secure
import model5.HelperRefine
import model4.Translated

/-!
# Unconditional Translated PIN-3 Composed Theorem (`V2Model.Model5.secure_translated`)

Combines `V2Model.Model5.secure_source` (with `GoodKey`, `PublicPin3`, uniform `keyLaw`
averaging, and explicit `sentinelAbortMass`) with `HelperRefine.localSteps_proved`
(discharging `Faerie.LocalSteps` against frozen `FGProver.Funs`, SHA-256 `54792cd6`).

Removes BOTH `Faerie.LocalSteps` (added in `MODEL4`) AND `ArrayIntoIterSpec` (PIN-2)
AND `Pin2ToPin3RelationBridge` (PIN-2), yielding an unconditional PIN-3 copy-helper
refinement theorem with standard Lean axioms only.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5

open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK3
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Unconditional equality between the frozen PIN-3 translated copy helper
(`FGProver.Funs`, SHA-256 `54792cd6`) and the model helper `rustActOf`. -/
theorem translatedEq_proved {s : V2.Sound.IOP.Payment.Statement}
    {t : V2.Sound.IOP.Witness V2.Sound.M} (a : Faerie.Inputs s t) :
    Faerie.translated a = V2.Helper3.rustActOf s t :=
  Faerie.translatedEq a (HelperRefine.localSteps_proved a)

/-- Unconditional translated PIN-3 composed security theorem: no `Faerie.LocalSteps`,
no `ArrayIntoIterSpec`, no `Pin2ToPin3RelationBridge`, `GoodKey`-guarded honest setup,
`PublicPin3` owner game, uniform `keyLaw` averaging, and explicit `sentinelAbortMass`. -/
theorem secure_translated {I V : Type} {h m n Q k U : ℕ}
    {schedule : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 schedule goodKey build)
    (W : WorkAccounting5 schedule build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (srcLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 schedule x)).family
      (record (build (publishPin3 schedule x)).client [] []) (S.honestData x hx)))
    (srcEntropy : ∀ x (hx : goodKey x), V2.MultiRho3.CSPRNGUniform (srcLaw x hx))
    (actual : ∀ x (hx : goodKey x), V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 schedule x)).family
      (record (build (publishPin3 schedule x)).client [] []) (S.honestData x hx) →
      PMF (Live.CampaignOut I V))
    (refines : ∀ x (hx : goodKey x), V2.MultiRho3.RefinesUntilFailure v2EquivF_comp
      (build (publishPin3 schedule x)).family
      (record (build (publishPin3 schedule x)).client [] []) (S.honestData x hx) (actual x hx))
    (args : ∀ x (hx : goodKey x) j, Faerie.Inputs
      (statement ((build (publishPin3 schedule x)).family j)).statement
      (Attempted.coeffWitness (S.honestData x hx j).2.1.1))
    (masked : ∀ x (hx : goodKey x) j, IsRealMasked v2EquivF_comp
      (statement ((build (publishPin3 schedule x)).family j))
      (Attempted.coeffWitness (S.honestData x hx j).2.1.1)
      (Faerie.translated (args x hx j))
      (S.honestData x hx j).2.2.2)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_src := sourceCampaign5 keyLaw schedule goodKey build S.honestData srcLaw actual
    let μ_sim := simCampaign5 keyLaw schedule goodKey build
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw schedule build
    let q := sentinelAbortMass keyLaw goodKey
    let t := work n Q k U
    (mass μ_src (badSoundEvent5 S) ≤ min 1 (Live.overhead n Q) ∧
      mass μ_src (fun p => badSoundEvent5 S p ∨ isAbort p) ≤ min 1 (Live.overhead n Q + q)) ∧
    (mass μ_src (badRedirectEvent5 S) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ)) ∧
      mass μ_src (fun p => badRedirectEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_src μ_sim (pin3PrivacyBound n Q 0 0) ∧
      Close μ_src μ_sim_noAbort (pin3PrivacyBound n Q 0 0 + q)) ∧
    (mass μ_src (badDupNoteEvent5 S) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      mass μ_src (fun p => badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (mass μ_src (fun p => badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ≤
        min 1 (Live.modelBound n Q k U h m) ∧
      mass μ_src (fun p =>
          badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.modelBound n Q k U h m + q) ∧
      mass μ_src isAbort = q) :=
  secure_source S W keyLaw
    { keysUniform := hkeys
      srcLaw := srcLaw
      srcEntropy := srcEntropy
      actual := actual
      refines := refines
      rustMasked := fun x hx j => by
        rw [← translatedEq_proved (args x hx j)]
        exact masked x hx j }
    C

#print axioms translatedEq_proved
#print axioms secure_translated
end V2Model.Model5
