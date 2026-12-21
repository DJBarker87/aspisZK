import redirect3.Consumption

noncomputable section
namespace V2Model.Redirect3
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Sound.IOP V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2Model.FG
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k : ℕ} {I V : Type} {f : Derive} (g : Game f I V h n r k)

variable (R : Recovery g) (H : History g R) (E : Spends g R) (law : PMF (Keys h))
  (dist : Keys h → PMF (Live.CampaignOut I V)) {Q u c : ℕ} {curve : ℕ → ℚ}

local notation "μ" => Live.simTapeJoint law n r
local notation "τ" => simWorldLaw v2EquivF_comp n r

structure Binding (Q u : ℕ) (curve : ℕ → ℚ) where
  execution : Runs (Sample h n r) (Opening × Opening) k
  secure : CR execution Opening.collide 6 (inRange curve)
  calls : Costed execution μ (findOpening g R H E) Q u
  range : Q+u+6 < 2^128

def fullBound (n Q u c : ℕ) (keys : ℝ) (B : ℕ → ℚ) :=
  min 1 (Work.error n Q + keys + (crBound (Q+u+4) : ℝ) + (saltCRBound (Q+u+c) : ℝ) +
    (B (Q+u+6) : ℝ))

def extended (z : Sample h n r) := games g R H z ∨ bindingHit g R H E z

theorem combinedReduction (s : Simulation g R law dist Q) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (fullLoss g R H E)) ≤
      Work.error n Q + mass μ (extended g R H E) := by
  refine transfer g R law dist s _ _ ?_
  intro x sw hs bad ok
  rcases bad with red | fail
  · exact .inl (classify g R H _ ok red)
  · by_cases dup : repeated (H.ledger (x,sw))
    · exact .inl (.inr (.inr (extract (H.valid _ ok) dup)))
    have stolen : theft g R H E (x,sw) :=
      Classical.byContradiction fun no => fail ⟨sw,hs,rfl,ok,dup,no⟩
    exact (consumption g R H E _ ok stolen).imp_left (classify g R H _ ok)

theorem allSpends (s : Simulation g R law dist Q) (w : Checks g R H law Q u c)
    (binding : Binding g R H E law Q u curve) (B : ℝ) (keys : mass μ (ownerHit g R) ≤ B) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (fullLoss g R H E)) ≤ fullBound n Q u c B curve := by
  refine le_min (yes_le_one _) ((combinedReduction g R H E law dist s).trans ?_)
  have more := splitMass μ (extended g R H E) (games g R H) (bindingHit g R H E) (fun _ m => m)
  have extra := budget binding.secure binding.calls
  simp only [inRange,binding.range,↓reduceIte] at extra
  refine (add_le_add le_rfl (more.trans (add_le_add
    (gameCosts g R H law w B keys) extra))).trans_eq ?_
  ring


variable {S O : Type} [Fintype S] [NeZero h]

theorem d1Spends (d : Game d1 I V h n r k) (recov : Recovery d)
    (history : History d recov) (e : Spends d recov) (s : Simulation d recov law dist Q)
    (w : Checks d recov history law Q u 6) (b : Binding d recov history e law Q u curve)
    (ideal : D1.Model μ (answers d recov) S O (Q+u)) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (fullLoss d recov history e)) ≤
      fullBound n Q u 6 (keyCost (6*h) h k (Q+u) 6) curve :=
  allSpends d recov history e law dist s w b _ (D1.estimate _ _ ideal)

#print axioms combinedReduction
#print axioms allSpends
#print axioms d1Spends
end V2Model.Redirect3
