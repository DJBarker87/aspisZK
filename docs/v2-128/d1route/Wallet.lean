import d1sound.Adaptive

noncomputable section
namespace V2Model.D1Route
open Redirect3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.MultiRho3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open Joint Attempted
open V2.Helper3 V2.Sound.RO V2.ZK3.Campaign.Seeded
open V2.Cost V2.Cost.CostM V2.Cost3
/- Guarded averaging adapted from MODEL5, independent of the payment schedule. -/
inductive Outcome (I V : Type) where
  | sentinelAbort
  | run (out : Live.CampaignOut I V)

/-- Event that the campaign terminated with a sentinel abort (`¬ goodKey x`). -/
def isAbort {I V : Type} {h : ℕ} : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => True
  | (_, .run _) => False

/-- Exact probability mass of keys failing `goodKey` under `keyLaw`. -/
def sentinelAbortMass {h : ℕ} (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop) : ℝ :=
  mass keyLaw (fun x => ¬ goodKey x)

theorem sentinelAbortMass_nonneg {h : ℕ} (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop) :
    0 ≤ sentinelAbortMass keyLaw goodKey := by
  unfold sentinelAbortMass V2.Campaign.mass V2.ZK.yes
  exact ENNReal.toReal_nonneg

/-- Joint guarded campaign distribution: samples `x ~ keyLaw`, runs `dist x hx`
wrapped in `Outcome.run` when `hx : goodKey x`, and emits `Outcome.sentinelAbort`
otherwise. -/
def guarded {I V : Type} {h : ℕ} (keyLaw : PMF (Keys h))
    (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V)) :
    PMF (Keys h × Outcome I V) :=
  keyLaw.bind fun x =>
    if hx : goodKey x then
      (dist x hx).map fun out => (x, Outcome.run out)
    else
      PMF.pure (x, Outcome.sentinelAbort)

theorem abortMass {I V : Type} {h : ℕ}
    (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V)) :
    mass (guarded keyLaw goodKey dist) isAbort =
      sentinelAbortMass keyLaw goodKey := by
  unfold sentinelAbortMass guarded V2.Campaign.mass V2.ZK.yes
  congr 1
  rw [PMF.map_bind, PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : goodKey x
  · rw [dite_eq_left hx, PMF.map_comp, PMF.map_apply]
    have hF : ∀ a : Live.CampaignOut I V,
        decide (isAbort (x, Outcome.run a)) = false := fun _ => decide_eq_false id
    simp [Function.comp_apply, hF, hx]
  · rw [dite_eq_right hx, PMF.map_apply, tsum_eq_single (x, Outcome.sentinelAbort)]
    · have hT : decide (isAbort (x, (Outcome.sentinelAbort : Outcome I V))) = true :=
        decide_eq_true trivial
      simp [hT, hx]
    · intro b hb
      simp [PMF.pure_apply, hb]

/-- Exact uniform average of any run-only event (`E (x, .sentinelAbort) = False`)
under `guarded` with uniform `keyLaw`. -/
theorem averageRun {I V : Type} {h : ℕ}
    {keyLaw : PMF (Keys h)} (hkeys : WalletKeysIndependentUniform keyLaw)
    (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (E : Keys h × Outcome I V → Prop)
    (ev : ∀ x, goodKey x → View I → Prop)
    (habort : ∀ x, ¬ E (x, Outcome.sentinelAbort))
    (hrun : ∀ x (hx : goodKey x) out, E (x, Outcome.run out) ↔ ev x hx (projectView out)) :
    mass (guarded keyLaw goodKey dist) E =
      V2.Redirect2.avg (fun x => if hx : goodKey x then
        mass ((dist x hx).map projectView) (ev x hx) else 0) := by
  unfold WalletKeysIndependentUniform at hkeys
  rw [hkeys]
  unfold V2.Redirect2.avg guarded V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : Keys h,
      (V2.ZK.uniformOfFintype (Keys h)) x *
        ((if hx : goodKey x then (dist x hx).map fun out => (x, Outcome.run out)
          else PMF.pure (x, Outcome.sentinelAbort)).map (fun p => decide (E p))) true =
      (if hx : goodKey x then
        (((dist x hx).map projectView).map fun v => decide (ev x hx v)) true
       else 0) * (Fintype.card (Keys h) : ENNReal)⁻¹ := by
    intro x
    rw [V2.ZK.uniformOfFintype_apply, mul_comm]
    congr 1
    by_cases hx : goodKey x
    · rw [dite_eq_left hx, dite_eq_left hx, PMF.map_comp, PMF.map_comp]
      congr 2
      funext out
      exact decide_eq_decide.mpr (hrun x hx out)
    · rw [dite_eq_right hx, dite_eq_right hx, PMF.map_apply]
      rw [tsum_eq_single (x, Outcome.sentinelAbort)]
      · simp [habort x]
      · intro b hb
        simp [PMF.pure_apply, hb]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun x _ => by split_ifs; exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top),
    div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : goodKey x
  · rw [dite_eq_left hx, dite_eq_left hx]
  · rw [dite_eq_right hx, dite_eq_right hx, ENNReal.toReal_zero]

variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)

/-- Under Option B3 (V2-PIN-5), every canonical commitment in `M31^10` is accepted
unconditionally, so the sentinel preflight collapses to `True` (`δ = 0`). -/
def GoodKey (_g : Game d1 I V h n r k) (_value : Keys h → I → Fin (2^30)) (_x : Keys h) : Prop := True

theorem sentinelAbortMass_true {h : ℕ} (keyLaw : PMF (Keys h)) :
    sentinelAbortMass keyLaw (fun _ => True) = 0 := by
  unfold sentinelAbortMass V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_apply, tsum_fintype]
  simp

structure Wallet where
  verifier : g.accept = V2.Campaign.Pin3.accepts r
  value : Keys h → I → Fin (2^30)
  data : ∀ x, Live.HonestData (g.wallet x)
  geom : ∀ x j, (data x j).1 = v2Geometry
  link : ∀ x j, opening (data x j).2.1.val = (g.spend x j).input d1 x
  input : ∀ x j, Bridge.cellM (data x j).2.1.val 44 6 = ((value x j).val : V2.Sound.M)
  seeds : ∀ x, PMF (Randomness (universeFor traceOrder v2EquivF_comp (g.wallet x)
    (data x) (record (plan g x).client [] [])) n)
  entropy : ∀ x, CSPRNGUniform (seeds x)
  masked : ∀ x j, IsRealMasked v2EquivF_comp (statement (g.wallet x j))
    (coeffWitness (data x j).2.1.1)
    (rustActOf (statement (g.wallet x j)).statement (coeffWitness (data x j).2.1.1))
    (data x j).2.2.2

variable (W : Wallet g)
def good : Keys h → Prop := GoodKey g W.value
def dist (x : Keys h) :=
  runWith traceOrder v2EquivF_comp (g.wallet x) (W.data x)
    (record (plan g x).client [] []) (W.seeds x)

variable (law : PMF (Keys h))
abbrev run := guarded law (good g W) (fun x _ => dist g W x)
def matched := guarded law (good g W) (fun x _ => Pin.simulated g x)
def alwaysRun := law.bind fun x =>
  (Pin.simulated g x).map fun out => (x,Outcome.run out)

def event (P : Keys h → View I → Prop) : Keys h × Outcome I V → Prop
  | (_, .sentinelAbort) => False
  | (x, .run out) => P x (projectView out)

theorem abortMass_zero : mass (run g W law) isAbort = 0 :=
  (abortMass law (good g W) (fun x _ => dist g W x)).trans (sentinelAbortMass_true law)

theorem perKey (x : Keys h) :
    Close (dist g W x) (Pin.simulated g x) (Joint.campaignBound n r 0 0) :=
  runningPrivacy v2EquivF_comp (g.wallet x) (W.data x)
    (record (plan g x).client [] []) (W.seeds x) (W.entropy x) r 0 0
    (by omega) (W.masked x)

theorem privacyNonneg (n r : ℕ) : 0 ≤ pin3PrivacyBound n r 0 0 := by
  rw [Live.pin3PrivacyBound_eq]
  refine le_trans ?_ (Joint.campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
  simp [Joint.campaignBound, Joint.badBound]

theorem privacy : Close (run g W law) (matched g W law) (pin3PrivacyBound n r 0 0) := by
  unfold run matched guarded good GoodKey
  refine PrivateDraws.constant law _ _ fun x => ?_
  rw [dif_pos trivial, dif_pos trivial, Live.pin3PrivacyBound_eq]
  exact Close.map (perKey g W x) (fun out => (x,Outcome.run out))

theorem commonDisclosure {B : Type} (f : Keys h × Outcome I V → B) :
    Close ((run g W law).map fun a => (a,f a)) ((matched g W law).map fun a => (a,f a))
      (pin3PrivacyBound n r 0 0) :=
  Close.map (privacy g W law) (fun a => (a,f a))

theorem privacyNoAbort : Close (run g W law) (alwaysRun g law)
    (pin3PrivacyBound n r 0 0) := by
  unfold run alwaysRun guarded good GoodKey
  refine PrivateDraws.constant law _ _ fun x => ?_
  rw [dif_pos trivial, Live.pin3PrivacyBound_eq]
  exact Close.map (perKey g W x) (fun out => (x, Outcome.run out))

theorem chargeAbort (P : Keys h × Outcome I V → Prop) {B : ℝ}
    (cost : mass (run g W law) P ≤ B) :
    mass (run g W law) (fun z => P z ∨ isAbort z) ≤ min 1 B := by
  refine le_min (yes_le_one _) ((splitMass _ _ P isAbort (fun _ h => h)).trans ?_)
  rw [abortMass_zero, add_zero]
  exact cost

#print axioms sentinelAbortMass_true
#print axioms abortMass
#print axioms abortMass_zero
#print axioms averageRun
#print axioms perKey
#print axioms privacy
#print axioms privacyNoAbort
#print axioms commonDisclosure
#print axioms chargeAbort
end V2Model.D1Route
