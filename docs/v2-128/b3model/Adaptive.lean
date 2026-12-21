import b3model.Cover

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.IOP V2.Sound.Geom V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k Q u m : ℕ} (g : Game d1 I V h n r k)
    (R : Recovery g) (H : HistoryB3 g R) (E : SpendsB3 g R)
    (law : PMF (Keys h)) (W : Wallet g) (A : Experiment g)

local notation "μ" => Live.simTapeJoint law n r
local notation "actual" => Live.jointCampaign law A.real

/-- Require the whole public payment of every accepted offer. -/
def BoundEntries :=
  ∀ z, R.ok z.1 z.2 → ∀ i, let a := (plan g z.1).submit (view g R z) i
    g.accept (view g R z).1 a →
      ∃ hv : Payment.validate a.pay = some a.pay.toStatement,
        (E.extractB3 z i).pub = publicPaymentOfValidated _ _ hv

def unsound (x : Keys h) (v : View I) :=
  ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    view g R (x,sw) = v ∧ R.ok x sw ∧
    ∀ i, let a := (plan g x).submit v i
         g.accept v.1 a → ∃ hv : Payment.validate a.pay = some a.pay.toStatement,
           let e := E.extractB3 (x,sw) i
           e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit

theorem sound (s : SimulationB3 g R law A.real Q) (entries : BoundEntries g R E) :
    mass actual (liftEvent (V := V) (unsound g R E)) ≤ min 1 (error n Q) := by
  refine le_min (yes_le_one _) ?_
  have t := transferB3 g R law A.real s (unsound g R E) (fun _ => False) (by
    intro x sw hs fail ok
    refine fail ⟨sw,hs,rfl,ok,?_⟩
    intro i a acc
    obtain ⟨hv,eq⟩ := entries (x,sw) ok i acc
    exact ⟨hv,eq,(E.correct (x,sw) ok i acc).2⟩)
  simpa [V2.Campaign.mass,V2.ZK.yes,PMF.map_apply] using t

/-- Bounds on the searches on a single simulation tape. -/
structure Risk (Q u m : ℕ) (curve : ℕ → ℚ) : Prop where
  games : mass μ (gamesB3 g R H) ≤
    keyCost (h+5*m) h k (Q+u) 6 + ((crBound (Q+u+4) : ℝ) + (saltCRBound (Q+u+6) : ℝ))
  binding : mass μ (bindingHitB3 g R H E) ≤ (curve (Q+u+6) : ℝ)

theorem routed {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (checks : ChecksB3 g R H law Q u 6)
    (binding : BindingB3 g R H E law Q u curve)
    (ideal : D1Route.Model μ (answers g R) S O m (Q+u)) :
    Risk g R H E law Q u m curve := by
  refine ⟨gameCostsB3 g R H law checks _ (D1Route.estimate _ _ ideal),?_⟩
  have b := budget binding.secure binding.calls
  simpa only [bindingHitB3,inRange,binding.range,↓reduceIte] using b

theorem secureD1Adaptive [NeZero h] {curve : ℕ → ℚ}
    (entries : BoundEntries g R E) (reg : Complete g R H)
    (a : Meter g A law Q) (b : Replay g A R Q)
    (risk : Risk g R H E law Q u m curve) (hsupp : ∀ x ∈ law.support, GoodKey x) (cap : Q ≤ 2^96) :
    let K := keyCost (h+5*m) h k (Q+u) 6
    let F := fullBoundB3 n Q u 6 K curve
    let sim := Live.jointCampaign law (simulated g A)
    mass actual (liftEvent (V := V) (unsound g R E)) ≤ min 1 (error n Q) ∧
    mass actual (liftEvent (V := V) (win g)) ≤ boundB3 n Q u 6 K ∧
    mass actual (liftEvent (V := V) (joint g R H E)) ≤ F ∧
    mass actual (liftEvent (V := V) fun x v => altered g x v ∨ joint g R H E x v) ≤
      min 1 (F + mass actual (liftEvent (V := V) (conflict g))) ∧
    D1Route.sentinelAbortMass law GoodKey = 0 ∧
    Close actual sim (D n r) ∧
    Close ((actual).map (history g (openings g W))) (sim.map (history g (derived g))) (D n r) ∧
    D n r ≤ D (2^20) (2^96) ∧ D (2^20) (2^96) < 1/(2:ℝ)^130 := by
  intro K F sim
  have s := simulation g A law R a b
  have winCost : mass actual (liftEvent (V := V) (win g)) ≤ boundB3 n Q u 6 K := by
    refine le_min (yes_le_one _) ?_
    have red := reduceB3 g R H law A.real s
    refine (yes_pure_decide_le _ _ (liftEvent (V := V) (lossB3 g R H))
      (fun _ e => Or.inl e)).trans (red.trans ?_)
    exact (add_le_add le_rfl risk.games).trans_eq (by unfold K; ring)
  have jointCost : mass actual (liftEvent (V := V) (joint g R H E)) ≤ F := by
    refine le_min (yes_le_one _) ?_
    have red := combinedReductionB3 g R H E law A.real s
    refine (yes_pure_decide_le _ _ (liftEvent (V := V) (fullLossB3 g R H E))
      (fun z e => cover g R H E reg z.1 _ e)).trans (red.trans ?_)
    have sep := splitMass μ (extendedB3 g R H E) (gamesB3 g R H) (bindingHitB3 g R H E)
      (fun _ e => e)
    exact (add_le_add le_rfl (sep.trans (add_le_add risk.games risk.binding))).trans_eq
      (by unfold K; ring)
  refine ⟨sound g R E law A s entries,winCost,jointCost,?_,
    campaign g W A law hsupp ((reads g A law a).trans cap)⟩
  refine le_min (yes_le_one _) ((splitMass _ _ _ _ ?_).trans (add_le_add jointCost le_rfl))
  rintro z (diff|bad)
  · exact (alternatives g z.1 _ diff).imp_left Or.inl
  · exact .inl bad

#print axioms sound
#print axioms routed
#print axioms secureD1Adaptive
end V2Model.B3
