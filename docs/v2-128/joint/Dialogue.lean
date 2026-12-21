import joint.Campaign

noncomputable section
namespace V2Model.B3.Together.Example
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Sound.RO V2.Sound.RO.Exchange V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Redirect

abbrev Out := Result × Digest

/-- Query the common oracle before requesting a withdrawal. Retain the
response, including any prover error, alongside the digest. -/
def game : Game d1 Unit Out 1 1 1 1 :=
  { Build.game with strategy := fun _ => .ask [] fun d => .pay () fun _ res => .done (PMF.pure (res,d)) }

def menu : Menu game v2Geometry where
  rows := Build.menu.rows
  valid := Build.menu.valid
  key := Build.menu.key
  salt := Build.menu.salt

theorem normalised : ∀ x i, normal (coeffWitness (menu.rows x i)) :=
  fun x _ => Build.wTraceCoeff_normal (x 0)

def experiment := Retry.experiment game menu normalised
def seen (d : Digest) : View Unit := ([([],d)],[()])

def batch : Batch game v2Geometry where
  observe _ sw := seen (sw.2 0)
  extract _ _ _ := none
  ok _ _ := True
  validate x _ _ := fun _ _ => (Build.request (x 0)).valid
  fresh _ _ _ := by
    intro b v i _ fresh
    exact (fresh () (List.mem_singleton_self _) rfl).elim

def recover := recovery game batch

theorem accepts (x : Keys 1) (v : View Unit) (i : Fin 1) :
    game.accept v.1 ((plan game x).submit v i) := ⟨x 0,rfl⟩

theorem shape (x : Keys 1) (o : Live.CampaignOut Unit Out)
    (h : o ∈ (experiment.real x).support) : projectView o = seen o.2.2.2 := by
  obtain ⟨w,_,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  simp only [Sample.script,game,plan,Redirect3.compile,Sample.logClient,Retry.play,
    PMF.pure_map,PMF.mem_support_pure_iff] at hw
  have pair (d : Digest) (y : Result) (eq : o = ([([],d)],[()],y,d)) :
      projectView o = seen o.2.2.2 := by rw [eq]; rfl
  exact pair _ _ hw

def law := One.law
def logged (z : Keys 1 × Live.CampaignOut Unit Out) : List (Work.Call 1) :=
  [.sha .outside [] z.2.2.2.2]

def meter : Meter game experiment law 1 where
  keys := rfl
  runs := (Live.jointCampaign law experiment.real).map fun z => (z,logged z)
  projection := by rw [PMF.map_comp]; exact PMF.map_id _
  log := by
    rintro z hz
    rw [PMF.support_map] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨x,_,ho⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [PMF.support_map] at ho
    obtain ⟨o,ho,rfl⟩ := ho
    exact (congrArg Prod.fst (shape x o ho)).symm
  budget := by
    intro z hz
    rw [PMF.support_map] at hz
    obtain ⟨v,_,rfl⟩ := hz
    exact le_refl 1

theorem firstWord (k : ℕ) :
    (uniformOfFintype (Words (k+1))).map (fun w => seen (w 0)) =
    (uniformOfFintype Digest).map seen := by
  have e := uniform_words_succ (k := k) (fun d _ => PMF.pure (seen d))
  simp only [PMF.bind_const] at e
  exact e

theorem projection (x : Keys 1) :
    (simulated game experiment x).map projectView = (uniformOfFintype Digest).map seen := by
  change (Sample.sim game x).map projectView = _
  simp only [Sample.sim,Sample.simulatePublic,game,plan,Redirect3.compile,Sample.logClient,
    V2.ZK5.Campaign.Seeded.Online.Wire.interact,V2.ZK5.Campaign.Seeded.Online.start,
    Option.getD_none,PMF.pure_map,PMF.bind_const,PMF.map_bind,projectView]
  rfl

theorem replay : Replay game experiment recover 1 where
  projection x := by
    rw [projection,simWorldLaw,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,Redirect3.view,recover,recovery,batch,PMF.bind_const]
    exact (firstWord 1124).symm
  failure x := by
    simp [recover,recovery,batch,V2.Campaign.mass,V2.ZK.yes,PMF.map_apply]
    exact overhead_nn 1 1

#print axioms normalised
#print axioms accepts
#print axioms meter
#print axioms replay
end V2Model.B3.Together.Example
