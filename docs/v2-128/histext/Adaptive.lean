import histext.Batch

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Cost2 V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted

variable {I V : Type} {h n r k Q : ℕ} (g : Game d1 I V h n r k)

abbrev Submit := g.start → View I → List Disclosure → V → Fin k → Offer

/-- The client can retain the entire dialogue in V, including the last
response. Labels are added to the record after the interaction. -/
def label (o : Live.CampaignOut I V) : Live.CampaignOut (I × Option V) V :=
  (o.1,o.2.1.map (fun i => (i,some o.2.2)),o.2.2)

def erase (v : View (I × Option V)) : View I := (v.1,v.2.map Prod.fst)

def relabel : {n r : ℕ} → Dialogue I V n r → Dialogue (I × Option V) V n r
  | _,_,.done p => .done p
  | _,_,.ask b f => .ask b fun d => relabel (f d)
  | _,_,.pay i f => .pay (i,none) fun d a => relabel (f d a)

variable (send : Submit g)

def extended : Game d1 (I × Option V) V h n r k where
  start := g.start
  initialView := g.initialView
  wallet x i := g.wallet x i.1
  spend x i := g.spend x i.1
  recipient i := g.recipient i.1
  plaintext x i := g.plaintext x i.1
  strategy s := relabel (g.strategy s)
  submit s v ds :=
    match v.2.head?.bind Prod.snd with
    | none => g.submit s (erase v) ds
    | some y => send s (erase v) ds y
  accept := g.accept
  inventory x v := g.inventory x (erase v)
  serial x i := g.serial x i.1
  limit := g.limit

local notation "G" => extended g send

def rows (m : Menu g v2Geometry) : Menu G v2Geometry :=
  ⟨fun x i => m.rows x i.1,fun x i => m.valid x i.1,
   fun x i => m.key x i.1,fun x i => m.salt x i.1⟩

def offers (x : Keys h) (o : Live.CampaignOut I V) :=
  send (g.initialView x) (projectView o) (o.2.1.map (answer g x)) o.2.2

theorem submits (x : Keys h) (o : Live.CampaignOut I V) (someRequest : o.2.1 ≠ []) :
    (plan G x).submit (projectView (label o)) = offers g send x o := by
  rcases o with ⟨tr,is,y⟩
  cases is with
  | nil => exact (someRequest rfl).elim
  | cons i is =>
    simp only [plan,projectView,label,List.map_cons,List.head?_cons,Option.bind_some,
      offers,List.map_map,Function.comp_def,extended,erase]
    rw [show is.map (fun i => i) = is from List.map_id _]
    rfl

theorem requested (x : Keys h) (o : Live.CampaignOut I V) :
    targets G x (projectView (label o)) = targets g x (projectView o) := by
  simp only [targets,projectView,label,extended,erase,List.map_map,Function.comp_def]
  rw [show o.2.1.map (fun i => i) = o.2.1 from List.map_id _]

def transcript (read : Keys h → I → Key × Key × Option Key)
    (z : Keys h × Live.CampaignOut I V) :=
  (history g read z,offers g send z.1 z.2)

variable (m : Menu g v2Geometry) (normalised : ∀ x i, normal (coeffWitness (m.rows x i)))
    (law : PMF (Keys h))
local notation "A" => Retry.experiment g m normalised
local notation "real" => Live.jointCampaign law (Retry.real g m)
local notation "ideal" => Live.jointCampaign law (Sample.sim g)

theorem privacy (_meter : Meter g A law Q) (_cap : Q ≤ 2^96) :
    Close ((real).map (transcript g send (openings g (walletOfAir g m))))
      ((ideal).map (transcript g send (derived g))) (D n r) := by
  have eq : openings g (walletOfAir g m) = derived g :=
    funext fun x => funext fun i => delivery g _ x i
  rw [eq]
  have close : Close real ideal (D n r) :=
    Close.bind_right law _ _ _ ((sampling_nn n).trans (sampling_le n r)) fun y _ =>
      Close.map (Retry.perKey g m y (normalised y)) (fun o => (y, o))
  exact Close.map close _

def labelled (x : Keys h) := (Retry.real g m x).map label

variable (R : Recovery (extended g send))
local notation "τ" => simWorldLaw v2EquivF_comp n r

def projection (R : Recovery (extended g send)) : Prop := ∀ x : Keys h, (Sample.sim g x).map (projectView ∘ label) =
    (τ).map (fun sw => Redirect3.view (extended g send) R (x,sw))

def compareViews (slack : ℝ) :=
  ∀ x : Keys h, ∀ P, mass ((Sample.sim g x).map (projectView ∘ label)) P ≤
    mass τ (fun sw => P (view G R (x,sw))) + slack

theorem exactViews (proj : projection g send R) {slack : ℝ} (nn : 0 ≤ slack) :
    compareViews g send R slack := by
  intro x P
  rw [proj x]
  unfold V2.Campaign.mass
  rw [PMF.map_comp]
  exact le_add_of_nonneg_right nn

theorem transport (meter : Meter g A law Q) {slack : ℝ} (proj : compareViews g send R slack)
    (failure : ∀ x, mass τ (fun sw => ¬ R.ok x sw) + slack ≤ overhead n Q) :
    SimulationB3 G R law (labelled g m) Q where
  keys := meter.keys
  reads := reads g A law meter
  transferB3 x P := by
    unfold labelled
    rw [PMF.map_comp]
    have le : mass ((Retry.real g m x).map (projectView ∘ label)) P ≤
        mass ((Sample.sim g x).map (projectView ∘ label)) P + D n r := by
      have test := Close.map (Retry.perKey g m x (normalised x)) (projectView ∘ label)
        (fun v => PMF.pure (decide (P v)))
      unfold V2.Campaign.mass
      exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp test).1
    have project := proj x P
    have split := splitMass τ (fun sw => P (view G R (x,sw)))
      (fun sw => P (view G R (x,sw)) ∧ R.ok x sw) (fun sw => ¬ R.ok x sw)
      (by intro sw hp; by_cases ok : R.ok x sw; exact .inl ⟨hp,ok⟩; exact .inr ok)
    unfold error
    linarith only [le,project,split,failure x,monotone (le_refl n) (reads g A law meter)]

theorem realOffers (pos : 0 < n) (x : Keys h) (o : Live.CampaignOut I V)
    (supported : o ∈ ((A).real x).support) :
    (plan G x).submit (projectView (label o)) = offers g send x o := by
  apply submits
  intro empty
  have len := ((A).shape x o supported).2
  rw [empty,List.length_nil] at len
  exact pos.ne len

theorem ignores (x : Keys h) (o : Live.CampaignOut I V) :
    offers g (fun s v ds _ => g.submit s v ds) x o = (plan g x).submit (projectView o) := rfl

#print axioms realOffers
#print axioms ignores
#print axioms submits
#print axioms requested
#print axioms privacy
#print axioms exactViews
#print axioms transport
end V2Model.B3.Hist
