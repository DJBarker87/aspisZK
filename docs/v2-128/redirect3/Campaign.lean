import redirect3.Instances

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

variable (R : Recovery g) (H : History g R) (law : PMF (Keys h))
  (dist : Keys h → PMF (Live.CampaignOut I V)) {Q u c : ℕ}

local notation "μ" => Live.simTapeJoint law n r
local notation "τ" => simWorldLaw v2EquivF_comp n r

def liftEvent (P : Keys h → View I → Prop) (z : Keys h × Live.CampaignOut I V) :=
  P z.1 (projectView z.2)

def safe (x : Keys h) (v : View I) :=
  ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    view g R (x,sw) = v ∧ R.ok x sw ∧ ¬ repeated (H.ledger (x,sw))

def loss (x : Keys h) (v : View I) := win g x v ∨ ¬ safe g R H x v

/-- Simulation soundness applies to every test on the recorded campaign. -/
structure Simulation (Q : ℕ) : Prop where
  keys : WalletKeysIndependentUniform law
  reads : r ≤ Q
  transfer : ∀ x (P : View I → Prop), mass ((dist x).map projectView) P ≤
    mass τ (fun sw => P (view g R (x,sw)) ∧ R.ok x sw) + Live.overhead n r

def inRange (B : ℕ → ℚ) (t : ℕ) : ℝ :=
  if t < 2^128 then (B t : ℝ) else 1

/-- Both collision games check their final output. The extra allowance also
includes every evaluation in the search and all setup and extraction calls. -/
structure Checks (Q u c : ℕ) where
  salt : Runs (Sample h n r) (Tag × Tag) k
  null : Runs (Sample h n r) NullifierPair k
  salts : CR salt (SaltFamilyCR_24 f) c (inRange saltCRBound)
  serials : CR null NullifierHashCR_24 4 (inRange crBound)
  saltCalls : Costed salt μ (reduceSalt ∘ H.ledger) Q u
  nullCalls : Costed null μ (collision ∘ inputs g R) Q u
  saltRange : Q+u+c < 2^128
  nullRange : Q+u+4 < 2^128

def bound (n Q u c : ℕ) (keys : ℝ) :=
  min 1 (Work.error n Q + keys + (crBound (Q+u+4) : ℝ) + (saltCRBound (Q+u+c) : ℝ))

private theorem restrict {α : Type} (p : PMF α) (P B : α → Prop)
    (sub : ∀ z ∈ p.support, P z → B z) : mass p P ≤ mass p B := by
  unfold V2.Campaign.mass V2.ZK.yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply,PMF.map_apply]
  apply tsum_le_tsum
  intro z
  by_cases hz : p z = 0
  · simp [hz]
  by_cases hp : P z
  · simp [hp,sub z hz hp]
  · simp [hp]

def games (z : Sample h n r) := ownerHit g R z ∨ nfHit g R z ∨ saltHit g R H z

theorem transfer (s : Simulation g R law dist Q)
    (bad : Keys h → View I → Prop) (hit : Sample h n r → Prop)
    (sub : ∀ x sw, sw ∈ (τ).support → bad x (view g R (x,sw)) → R.ok x sw → hit (x,sw)) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (bad)) ≤
      Work.error n Q + mass μ (hit) := by
  change mass (Live.jointCampaign law dist) (liftEvent (V := V) (bad)) ≤
    Work.error n Q + mass μ (fun z => hit (z.1,z.2))
  rw [Live.mass_jointCampaign_of_iff law dist (liftEvent (V := V) (bad)) (bad) (fun _ => Iff.rfl),
    jointMass_eq_avg s.keys,Live.mass_simTapeJoint_eq_avg s.keys
      (fun x sw => hit (x,sw))]
  have per (x : Keys h) : mass ((dist x).map projectView) (bad x) ≤
      mass τ (fun sw => hit (x,sw)) + Live.overhead n r := by
    refine (s.transfer x _).trans (add_le_add (restrict _ _ _ ?_) le_rfl)
    rintro sw hs ⟨bad,ok⟩
    exact sub x sw hs bad ok
  refine (avg_mono per).trans ?_
  rw [avg_add,avg_const,Work.exactError,add_comm]
  exact add_le_add (Work.increase n s.reads) le_rfl

theorem reduce (s : Simulation g R law dist Q) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (loss g R H)) ≤
      Work.error n Q + mass μ (games g R H) := by
  refine transfer g R law dist s _ _ ?_
  intro x sw hs bad ok
  rcases bad with red | fail
  · exact classify g R H _ ok red
  · have dup : repeated (H.ledger (x,sw)) :=
      Classical.byContradiction fun no => fail ⟨sw,hs,rfl,ok,no⟩
    exact .inr (.inr (extract (H.valid _ ok) dup))

theorem gameCosts (w : Checks g R H law Q u c)
    (B : ℝ) (keys : mass μ (ownerHit g R) ≤ B) :
    mass μ (games g R H) ≤ B + ((crBound (Q+u+4) : ℝ) + (saltCRBound (Q+u+c) : ℝ)) := by
  have split := splitMass μ (games g R H) (ownerHit g R)
    (fun z => nfHit g R z ∨ saltHit g R H z) (fun _ m => m)
  have rest := splitMass μ _ (nfHit g R) (saltHit g R H) (fun _ m => m)
  have costs := add_le_add (budget w.serials w.nullCalls) (budget w.salts w.saltCalls)
  simp only [inRange,w.nullRange,w.saltRange,↓reduceIte] at costs
  exact split.trans (add_le_add keys (rest.trans costs))

theorem campaign (s : Simulation g R law dist Q) (w : Checks g R H law Q u c)
    (B : ℝ) (keys : mass μ (ownerHit g R) ≤ B) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (loss g R H)) ≤ bound n Q u c B := by
  refine le_min (yes_le_one _) ((reduce g R H law dist s).trans ?_)
  refine (add_le_add le_rfl (gameCosts g R H law w B keys)).trans_eq ?_
  ring

theorem redirect (s : Simulation g R law dist Q) (w : Checks g R H law Q u c)
    (B : ℝ) (keys : mass μ (ownerHit g R) ≤ B) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (win g)) ≤ bound n Q u c B :=
  (yes_pure_decide_le _ _ (liftEvent (V := V) (loss g R H)) (fun _ m => Or.inl m)).trans
    (campaign g R H law dist s w B keys)

variable {S O : Type} [Fintype S] [NeZero h]

theorem d1Campaign (d : Game d1 I V h n r k) (recov : Recovery d)
    (history : History d recov) (s : Simulation d recov law dist Q)
    (w : Checks d recov history law Q u 6)
    (ideal : D1.Model μ (answers d recov) S O (Q+u)) :
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (win d)) ≤
      bound n Q u 6 (keyCost (6*h) h k (Q+u) 6) ∧
    mass (Live.jointCampaign law dist) (liftEvent (V := V) (loss d recov history)) ≤
      bound n Q u 6 (keyCost (6*h) h k (Q+u) 6) :=
  ⟨redirect d recov history law dist s w _ (D1.estimate _ _ ideal),
    campaign d recov history law dist s w _ (D1.estimate _ _ ideal)⟩

#print axioms transfer
#print axioms gameCosts
#print axioms reduce
#print axioms campaign
#print axioms redirect
#print axioms d1Campaign
end V2Model.Redirect3
