import compose.Adapter
import compose.Games
import compose.SoundPerProof
import compose.Live
import Priv3.Pin3.Campaign
import BCHLink.Proximity

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

namespace V2.Compose
open V2.Redirect2 V2.Campaign V2Model V2.Sound.RO.Exchange
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10
open V2.SimSound3 V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Cost2

abbrev Npriv : ℕ := 2^20
abbrev Qpriv : ℕ := 2^96
def privacyLimit := V2.ZK3.Pin3.privacyBoundOfFree 8246 Npriv Qpriv Npriv Npriv
def seedCollisionLoss : ℝ := 1 / 2^211
def privacyLimitWithSeed : ℝ := 620901 / 10^45 + seedCollisionLoss

theorem privacyLimitWithSeed_bounds :
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 ∧
    privacyLimitWithSeed < dy 128 := by
  unfold privacyLimitWithSeed seedCollisionLoss dy
  norm_num

structure Pool where
  pid : PK
  sys : PK
  cb : PoolCellBytes24
  rb : PoolRefBytes24
  cl : PoolCellLamports24
  vault : Vault

structure Execution where
  initial : V2.Funds5P.State
  final : V2.Funds5P.State
  events : List V2.Funds10.Event

abbrev Sample (R : Type) (h Q : ℕ) := R × Keys h × Words Q

/-- The client picks offers from its view. The full byte log also contains
internal requests. Public execution data must be recoverable from the observed
output on both sides of the privacy comparison. -/
structure Experiment (R I V : Type) (h m Q k : ℕ) where
  coins : PMF R
  schedule : Schedule h m
  build : Public h m → Live.Plan I V Npriv Qpriv k
  queries : R → Keys h → User
  observe : R → Keys h → Trace → Live.CampaignOut I V
  pool : Pool
  execution : Live.CampaignOut I V → Execution
  target : Fin m

namespace Experiment
variable {R I V : Type} {h m Q k : ℕ} (E : Experiment R I V h m Q k)

def law : PMF (Sample R h Q) :=
  E.coins.bind fun r => (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
    (V2.ZK.uniformOfFintype (Words Q)).map fun y => (r,x,y)

def trace (s : Sample R h Q) := byteRun (E.queries s.1 s.2.1) Q [] s.2.2
def out (s : Sample R h Q) := E.observe s.1 s.2.1 (E.trace s)
def run (s : Sample R h Q) := E.execution (E.out s)
def plan (x : Keys h) := E.build (publish E.schedule x)
def offer (s : Sample R h Q) := (E.plan s.2.1).submit (projectView (E.out s))
def spends (s : Sample R h Q) := logOf (E.run s).events
def matchesCall (s : Sample R h Q) (c : Call) (i : Fin k) : Prop :=
  let a := E.offer s i
  V2.Refine.Iff.CommonCaller c.pub (some c.slices) a.pay a.env ∧
  V2.Refine.bytes c.proof.val = a.proof ∧
  V2.Sound.IOP.Payment.validate a.pay = some a.pay.toStatement

def authorised (s : Sample R h Q) (q : Query) (i : Fin k) : Prop :=
  q ∈ E.spends s ∧ AcceptedW24 E.pool.pid q ∧
    ∃ c, Invoked q c ∧ c.actual ∧ E.matchesCall s c i ∧ c.recorded (E.trace s)

def extracted (s : Sample R h Q) (i : Fin k) (w : V2.Sound.IOP.Witness V2.Sound.M) :=
  let a := E.offer s i
  Extracts a.pay a.env Q (E.trace s) a.proof w

/-- A payment settled for which the extractor on the accepted bytes and
recorded queries fails to return a valid D1 spend witness. -/
def starkFailure (s : Sample R h Q) : Prop :=
  ∃ q ∈ E.spends s, ¬ ∃ i w, E.authorised s q i ∧ E.extracted s i w

def redirect (s : Sample R h Q) : Prop :=
  ∃ q i, E.authorised s q i ∧
    Live.fresh (E.plan s.2.1).family (projectView (E.out s)) (E.offer s i) ∧
    (E.offer s i).pay.nullifier = (publish E.schedule s.2.1).serial E.target

def reveal (p : Keys h × Live.CampaignOut I V) :=
  (p, E.execution p.2)

def observed := E.law.map fun s => E.reveal (s.2.1,E.out s)
def simulated :=
  (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build).map E.reveal

structure Coupling where
  honest : ∀ x, Live.HonestData (E.plan x).family
  model : Live.RunningModellingPremises E.schedule E.build honest
    (V2.ZK.uniformOfFintype (Keys h))
  marginal : Close (E.law.map fun s => (s.2.1,E.out s))
    (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build honest model.seedLaw)
    seedCollisionLoss
  asks : ∀ s, (E.out s).1.Sublist (E.trace s)

theorem privacy_of_sim
    (compare : Close (E.law.map fun s => (s.2.1,E.out s))
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build)
      privacyLimitWithSeed) :
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 := by
  refine ⟨?_, privacyLimitWithSeed_bounds.1, privacyLimitWithSeed_bounds.2.1,
    privacyLimitWithSeed_bounds.2.2.1⟩
  have hmap := V2.SimSound3.Close.map compare E.reveal
  rw [PMF.map_comp] at hmap
  exact hmap

theorem privacy (C : E.Coupling) :
    Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10^45 < privacyLimitWithSeed ∧
    privacyLimitWithSeed < 620902 / 10^45 ∧
    privacyLimitWithSeed < dy 130 := by
  apply E.privacy_of_sim
  have hrun : Close (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build C.honest C.model.seedLaw)
      (Live.simCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build) privacyLimit := by
    unfold Live.runningCampaign Live.simCampaign
    refine V2.ZK3.Hybrid.Lazy.PrivateDraws.constant _ _ _ fun x => ?_
    exact V2.SimSound3.Close.map
      (V2.MultiRho3.runningPrivacy v2EquivF_comp (E.plan x).family (C.honest x)
        (record (E.plan x).client [] []) (C.model.seedLaw x) (C.model.seedEntropy x)
        Qpriv Npriv Npriv (by omega) (C.model.rustMasked x)) (fun out => (x,out))
  have htrans := C.marginal.trans hrun
  intro test
  have h1 := htrans test
  have h2 : privacyLimit < 620901 / 10^45 := V2.ZK3.Pin3.campaign.2.1
  unfold privacyLimitWithSeed
  linarith

#print axioms privacyLimitWithSeed_bounds
#print axioms privacy_of_sim
#print axioms privacy
end Experiment
end V2.Compose
