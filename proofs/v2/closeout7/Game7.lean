import funds12.ComposedSoundness
import Client7
import ByteRunEquiv9

noncomputable section
namespace V2.Closeout7
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online.Wire
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model Funds12
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

abbrev Seeds (n : ℕ) := Fin n → Digest

/-- n payments, r visible requests, L entries in the byte log and k submission slots. -/
structure Game (I V : Type) (h m n r L k : ℕ) where
  schedule : Schedule h m
  family : Public h m → I → PublicPayment
  client : Public h m → Client I V n r
  submittedCalls : Public h m → View I → Fin k → Option Call
  fallbackOffer : Public h m → View I → Fin k → Offer
  queries : Seeds n → Keys h → User
  observe : Seeds n → Keys h → Trace → Live.CampaignOut I V
  pool : Pool
  execution : Live.CampaignOut I V → Execution
  target : Fin m

namespace Game
variable {I V : Type} {h m n r L k : ℕ} (G : Game I V h m n r L k)

def build (p : Public h m) : Live.Plan I V n r k where
  family := G.family p
  client := G.client p
  submit v i := match G.submittedCalls p v i with
    | some c => offerOfCall c
    | none => G.fallbackOffer p v i

abbrev plan (x : Keys h) := G.build (publish G.schedule x)
abbrev payOf (x : Keys h) := (G.plan x).family
abbrev recordedClient (x : Keys h) := record (G.plan x).client [] []

def simulated := Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) G.schedule G.build

-- The funds interface stores a client field but projects only family and submit.
-- Fill the unused field without requiring any additional wallet execution.
private def terminal : {a b : ℕ} → Client I V a b → PMF V
  | _, _, .done v => v
  | _, _, .ask _ f => terminal (f 0)
  | _, _, .pay _ f => terminal (f .failedSeed)

private def unused (j : I) (v : PMF V) : (a b : ℕ) → Client I V a b
  | 0, 0 => .done v
  | 0, b+1 => .ask [] fun _ => unused j v 0 b
  | a+1, b => .pay j fun _ => unused j v a b

variable [Nonempty I]

def ledger : ExecutedExperiment (Seeds n) I V h m L k where
  coins := V2.ZK3.uniformOfFintype (Seeds n)
  schedule := G.schedule
  family := G.family
  client p := unused (Classical.arbitrary I) (terminal (G.client p)) _ _
  submittedCalls := G.submittedCalls
  fallbackOffer := G.fallbackOffer
  queries := G.queries
  observe := G.observe
  pool := G.pool
  execution := G.execution
  target := G.target

abbrev experiment := G.ledger.toExperiment

theorem same_offers (x : Keys h) :
    (G.experiment.plan x).family = (G.plan x).family ∧
    (G.experiment.plan x).submit = (G.plan x).submit := ⟨rfl, rfl⟩

open ClientProof.ByteRun9 Coupling
theorem eager
    (U : Keys h → Finset Bytes)
    (hcov : ∀ s x, CoversUser (U x) (G.experiment.queries s x) L []) :
    (G.experiment.law.map fun s => (s.2.1, G.experiment.out s)) =
      (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        (Coupling.coins (U x) n).bind fun z =>
          PMF.pure (x, G.experiment.observe z.2 x
            (oracleRun (G.experiment.queries z.2 x) (Fourteen.Adaptive.oracle U x z) L [])) := by
  unfold Experiment.law Experiment.out Experiment.trace
  rw [show G.experiment.coins = V2.ZK3.uniformOfFintype (Seeds n) from rfl]
  simp only [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext x
  unfold Coupling.coins
  simp only [PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext s
  have hbr :
      (V2.ZK.uniformOfFintype (Words L)).map (fun y => (x, G.experiment.observe s x (byteRun (G.experiment.queries s x) L [] y))) =
      ((V2.ZK.uniformOfFintype (Words L)).map (byteRun (G.experiment.queries s x) L [])).map
        (fun tr => (x, G.experiment.observe s x tr)) := by
    rw [PMF.map_comp]; rfl
  change (V2.ZK.uniformOfFintype (Words L)).map
      (fun y => (x, G.experiment.observe s x (byteRun (G.experiment.queries s x) L [] y))) = _
  rw [hbr, byteRun_eq_deferred (U x) (G.experiment.queries s x) L (hcov s x), PMF.map_comp]
  rfl


omit [Nonempty I] in
theorem simulation_eq :
    G.simulated = Fourteen.Adaptive.simulation v2EquivF_comp
      (V2.ZK.uniformOfFintype (Keys h)) G.payOf G.recordedClient := by
  unfold simulated Live.simCampaign Fourteen.Adaptive.simulation
  apply congrArg (PMF.bind _)
  funext x
  rw [Fifteen.simulation_eq]

#print axioms same_offers
#print axioms eager
#print axioms simulation_eq
end Game
end V2.Closeout7
