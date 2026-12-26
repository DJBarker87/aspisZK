import Couple.Interface
import b3model.Settlement

noncomputable section
namespace V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Sum the integer equations for all entries, including earlier spends. -/
def conserved (L : CampaignLedgerB3) :=
  (L.spends.map fun e => e.wit.inputValue.val).sum =
    (L.spends.map fun e => e.wit.outputValue.val + e.wit.changeValue.val + e.pub.feeAmount.val).sum

theorem balance {L : CampaignLedgerB3} (valid : LedgerValidB3 d1 L) : conserved L := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (valid.spendsValid i hi).1.balanceEq

/-- The five searches may share a tape and may be correlated. -/
structure Costs where
  serial : ℕ → ℝ
  salt : ℕ → ℝ
  opening : ℕ → ℝ

/-- Linear attack-work curve `min(1, t / 2^M)` for design level `M`. -/
def workCurve (level t : ℕ) : ℝ := min 1 ((t : ℝ) / 2^level)
def workDesign (level : ℕ) : Costs := ⟨workCurve level, workCurve level, workCurve level⟩

/-- Linear attack-work curve scaled to the ten-limb Mersenne-31 sponge ceiling `p^5`. -/
def workCurveP5 (t : ℕ) : ℝ := min 1 ((t : ℝ) / (V2.Sound.p : ℝ)^5)

/-- Exact ideal-permutation collision curves (`crBound` for nullifiers, `saltCRBound`
for derived salts and openings). -/
def idealCosts : Costs :=
  ⟨fun v => (crBound v : ℝ), fun v => (saltCRBound v : ℝ), fun v => (saltCRBound v : ℝ)⟩

/-- Superseded quadratic curve `(t / 2^M)^2` retained only for comparison with `JOINT.md`. -/
def birthday (level t : ℕ) : ℝ := min 1 (((t : ℝ) / 2^level)^2)
def design (level : ℕ) : Costs := ⟨birthday level,birthday level,birthday level⟩

theorem workCurve_nonneg (level t : ℕ) : 0 ≤ workCurve level t :=
  le_min zero_le_one (by positivity)

theorem birthday_le_workCurve (level t : ℕ) : birthday level t ≤ workCurve level t := by
  unfold birthday workCurve
  by_cases h : (t : ℝ) / 2^level ≤ 1
  · rw [min_eq_right h, min_eq_right (by nlinarith [show 0 ≤ (t : ℝ) / 2^level by positivity])]
    nlinarith [show 0 ≤ (t : ℝ) / 2^level by positivity]
  · push Not at h
    rw [min_eq_left h.le]
    exact min_le_left _ _

def searches (c : Costs) (t : ℕ) :=
  2*c.serial (t+4) + c.salt (t+6) + 2*c.opening (t+6)

def ceiling (c : Costs) (h n r k Q u m : ℕ) : ℝ :=
  D n r + min 1 (error n Q + keyCost (h+5*m) h k (Q+u) 6 + searches c (Q+u))

variable {I V : Type} {h n r k Q u m : ℕ} (g : Game d1 I V h n r k)
    (R : Recovery g) (H : HistoryB3 g R) (E : SpendsB3 g R)
    (report : Sample h n r → Claim) (law : PMF (Keys h))
local notation "μ" => Live.simTapeJoint law n r

structure Searches (c : Costs) (Q u m : ℕ) : Prop where
  keys : mass μ (ownerHit g R) ≤ keyCost (h+5*m) h k (Q+u) 6
  serial : mass μ (nfHit g R) ≤ c.serial (Q+u+4)
  salt : mass μ (saltHitB3 g R H) ≤ c.salt (Q+u+6)
  opening : mass μ (bindingHitB3 g R H E) ≤ c.opening (Q+u+6)
  claim : mass μ (fun z => NullifierHashCR_24 (report z).pair) ≤ c.serial (Q+u+4)
  spent : mass μ (success (Settlement.scan g R H) Opening.collide) ≤ c.opening (Q+u+6)

variable {c : Costs}

/-- Generalise the last union bound of Settlement.combined to variable
nullifier and salt prices. The pointwise reduction is unchanged. -/
theorem settlement (A : Experiment g) (reg : Complete g R H) (bound : BoundEntries g R E)
    (a : Meter g A law Q) (b : Replay g A R Q)
    (risk : Searches g R H E report law c Q u m) :
    mass (Live.jointCampaign law A.real)
      (liftEvent (V := V) (Settlement.failure g R H E report)) ≤
      min 1 (error n Q + keyCost (h+5*m) h k (Q+u) 6 + searches c (Q+u)) := by
  refine le_min (yes_le_one _) ?_
  have t := transferB3 g R law A.real (simulation g A law R a b)
    (Settlement.failure g R H E report) (Settlement.losses g R H E report)
    (Settlement.reduce g R H E report reg bound)
  have union (p q : Sample h n r → Prop) :
      mass μ (fun z => p z ∨ q z) ≤ mass μ p + mass μ q :=
    splitMass μ _ p q (fun _ e => e)
  have first := (union (ownerHit g R) _).trans (add_le_add risk.keys
    ((union (nfHit g R) (saltHitB3 g R H)).trans (add_le_add risk.serial risk.salt)))
  have left := (union (gamesB3 g R H) (bindingHitB3 g R H E)).trans
    (add_le_add first risk.opening)
  have right := (union (fun z => NullifierHashCR_24 (report z).pair)
    (success (Settlement.scan g R H) Opening.collide)).trans (add_le_add risk.claim risk.spent)
  refine (t.trans (add_le_add le_rfl ((union (extendedB3 g R H E) _).trans
    (add_le_add left right)))).trans_eq ?_
  unfold searches
  ring

#print axioms balance
#print axioms settlement
end V2Model.B3.Together
