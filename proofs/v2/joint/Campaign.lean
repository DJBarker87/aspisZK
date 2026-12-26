import joint.Bound

noncomputable section
namespace V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k Q u m : ℕ} (g : Game d1 I V h n r k)
    (menu : Menu g v2Geometry)
    (normalised : ∀ x i, normal (coeffWitness (menu.rows x i)))
    (R : Recovery g) (H : HistoryB3 g R) (E : SpendsB3 g R)
    (report : Sample h n r → Claim) (law : PMF (Keys h))
local notation "A" => Retry.experiment g menu normalised
local notation "actual" => Live.jointCampaign law (Retry.real g menu)
local notation "ideal" => Live.jointCampaign law (Sample.sim g)

/-- A single supported recovery tape must explain the entire ledger and
every accepted offer, including replays. -/
def bad (x : Keys h) (v : View I) :=
  win g x v ∨ (altered g x v ∧ ¬ conflict g x v) ∨
  ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    let z := (x,sw)
    let L := H.ledger z
    view g R z = v ∧ R.ok x sw ∧ LedgerValidB3 d1 L ∧ conserved L ∧
    ¬ repeatedB3 L ∧ intact g R H E z ∧ ¬ Settlement.spentTwice L ∧
    ¬ Settlement.reported L (report z) ∧
    ∀ i, let a := (plan g x).submit v i
         g.accept v.1 a → ∃ hv : V2.Sound.IOP.Payment.validate a.pay = some a.pay.toStatement,
           let e := E.extractB3 z i
           e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit

theorem subset (x : Keys h) (v : View I) (hit : bad g R H E report x v) :
    Settlement.failure g R H E report x v := by
  rcases hit with red | ⟨diff,no⟩ | missing
  · exact .inl red
  · exact .inl ((alternatives g x v diff).resolve_right no)
  right
  rintro ⟨sw,hs,eq,ok,valid,rest⟩
  exact missing ⟨sw,hs,eq,ok,valid,balance valid,rest⟩

/-- Include all k submissions as a deterministic function of the recorded
queries and payment indices. Retain the client output and disclosure history. -/
def transcript (read : Keys h → I → Key × Key × Option Key)
    (z : Keys h × Live.CampaignOut I V) :=
  (history g read z,(plan g z.1).submit (projectView z.2))

def result (limit : ℝ) (Q : ℕ) : Prop :=
  let left := (actual).map (transcript g (openings g (walletOfAir g menu)))
  let right := (ideal).map (transcript g (derived g))
  mass actual (liftEvent (V := V) (unsound g R E)) ≤ min 1 (error n Q) ∧
  Close left right (D n r) ∧
  ∀ test, |yes (left.bind test) - yes (right.bind test)| +
    mass actual (liftEvent (V := V) (bad g R H E report)) ≤ limit

theorem addPrivacy {cost : ℝ}
    (snd : mass actual (liftEvent (V := V) (unsound g R E)) ≤ min 1 (error n Q))
    (privacy : Close actual ideal (D n r))
    (costed : mass actual (liftEvent (V := V) (Settlement.failure g R H E report)) ≤ cost) :
    result g menu R H E report law (D n r + cost) Q := by
  have close := Close.map privacy (transcript g (derived g))
  have eq : openings g (walletOfAir g menu) = derived g :=
    funext fun x => funext fun i => delivery g _ x i
  unfold result
  rw [eq]
  refine ⟨snd,close,fun test => add_le_add (close test) ?_⟩
  exact (yes_pure_decide_le _ _ (liftEvent (V := V) (Settlement.failure g R H E report))
    (fun z e => subset g R H E report z.1 _ e)).trans costed

/-- The real distribution is the seeded, retrying B3 prover. The game,
key law, client, oracle log and submission function are common to both terms. -/
theorem joint {c : Costs}
    (reg : Complete g R H) (bound : BoundEntries g R E)
    (a : Meter g A law Q) (b : Replay g A R Q)
    (risk : Searches g R H E report law c Q u m) (_cap : Q ≤ 2^96) :
    result g menu R H E report law (ceiling c h n r k Q u m) Q := by
  have privacy : Close actual ideal (D n r) :=
    Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun y _ =>
      Close.map (Retry.perKey g menu y (normalised y)) (fun o => (y, o))
  exact addPrivacy g menu R H E report law
    (sound g R E law A (simulation g A law R a b) bound) privacy
    (settlement g R H E report law A reg bound a b risk)

/-- Direct specialisation for the original nullifier and salt assumptions.
Both imported theorems receive exactly the same experiment and recovery. -/
theorem original [NeZero h] {curve : ℕ → ℚ}
    (reg : Complete g R H) (bound : BoundEntries g R E)
    (a : Meter g A law Q) (b : Replay g A R Q)
    (risk : Risk g R H E law Q u m curve)
    (claim : mass (Live.simTapeJoint law n r) (fun z => NullifierHashCR_24 (report z).pair) ≤
      (crBound (Q+u+4) : ℝ))
    (spent : mass (Live.simTapeJoint law n r) (success (Settlement.scan g R H) Opening.collide) ≤
      (curve (Q+u+6) : ℝ)) (_cap : Q ≤ 2^96) :
    result g menu R H E report law
      (D n r + Figures.total n Q u (keyCost (h+5*m) h k (Q+u) 6) curve) Q := by
  have s := simulation g A law R a b
  have privacy : Close actual ideal (D n r) :=
    Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun y _ =>
      Close.map (Retry.perKey g menu y (normalised y)) (fun o => (y, o))
  exact addPrivacy g menu R H E report law (sound g R E law A s bound) privacy
    (Settlement.combined g R H E report law A reg bound a b risk claim spent)

#print axioms subset
#print axioms addPrivacy
#print axioms joint
#print axioms original
end V2Model.B3.Together
