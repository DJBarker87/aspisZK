import Logged
import FiniteOracle
import PinnedCall
import Setup
import Priv3.Pin3.Campaign
import Priv3.Priv.P16.SimOracle
import Cost2.Decode

/- The privacy projection of compose/Experiment.lean. The key law, public
payment menu, client and execution map are parameters. Keep the observed
sample and the full SHA log separate from the client's visible requests. -/
noncomputable section
namespace V2.ComposeCoupled
open V2.Coupling V2.Cost2 V2.Sound.RO.Exchange V2.ZK3
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

abbrev Npriv : ℕ := 2^20
abbrev Qpriv : ℕ := 2^96
def privacyLimit := V2.ZK3.Pin3.privacyBoundOfFree 8246 Npriv Qpriv Npriv Npriv
abbrev Out (I V : Type) := Trace × List I × V

variable {K S I V X : Type} [Fintype K]
  (o : Coupling.Order) (keys : PMF K) (family : K → I → PublicPayment) (user : K → Client I V Npriv Qpriv)
  (w : ∀ x j, Witness (statement (family x j)))
  (input : K → I → InputPair) (other : Retry5.Output → Wire.Result)
  (execution : Out I V → X)

def clientAt (x : K) := V2.SimSound3.record (user x) [] []
def issued := keys.bind fun x =>
  (Coupling.published o.perm v2EquivF_comp (family x) (w x) (input x) other (clientAt user x)).map
    fun out => (x,out)
def capped := keys.bind fun x =>
  (Coupling.model o.perm v2EquivF_comp (family x) (w x) (clientAt user x)).map fun out => (x,out)
def simulated := keys.bind fun x =>
  (Wire.interact v2EquivF_comp (family x) (clientAt user x) start).map fun out => (x,out)
def reveal (p : K × Out I V) := (p,execution p.2)

theorem comparison (a : Tables)
    (localSteps : ∀ x, Local o.perm v2EquivF_comp (family x) (w x) (input x) a.lo a.hi)
    (mask : ∀ x, Masked v2EquivF_comp (family x) (w x)) :
    Close (issued o keys family user w input other) (capped o keys family user w) privacyLimit ∧
    Close (issued o keys family user w input other) (simulated keys family user) privacyLimit := by
  have point (x : K) := distance o.perm v2EquivF_comp (family x) (w x) (input x) other
    (clientAt user x) a.lo a.hi a.readyLo a.readyHi (localSteps x)
    Qpriv Npriv Npriv (by omega) (mask x)
  constructor
  · exact Hybrid.Lazy.PrivateDraws.constant _ _ _
      fun x => V2.SimSound3.Close.map (point x).1 (fun out => (x,out))
  · exact Hybrid.Lazy.PrivateDraws.constant _ _ _
      fun x => V2.SimSound3.Close.map (point x).2 (fun out => (x,out))

/-- The marginal here is the distribution of translated calls. The two
comparisons above use the same monitor, so the simulator bound is charged once. -/
theorem privacy (lib : Prover11.Pinned11)
    (pay : ∀ x j, Coupling.Payment (family x j) (input x j))
    (reached : ∀ x, Reached o v2EquivF_comp (family x) (w x) (input x) lib)
    (mask : ∀ x, Masked v2EquivF_comp (family x) (w x))
    (law : PMF S) (key : S → K) (out : S → Out I V) (trace : S → Trace)
    (marginal : (law.map fun s => (key s,out s)) = issued o keys family user w input other)
    (asks : ∀ s, (out s).1.Sublist (trace s)) :
    (∀ s, (out s).1.Sublist (trace s)) ∧
    Close (law.map fun s => reveal execution (key s,out s))
      ((simulated keys family user).map (reveal execution)) privacyLimit ∧
    620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130 := by
  refine ⟨asks,?_,V2.ZK3.Pin3.campaign⟩
  have bound := (comparison o keys family user w input other (tables lib)
    (fun x => fromAttempts o _ _ _ _ lib (pay x) (reached x)) mask).2
  rw [← marginal] at bound
  have h := V2.SimSound3.Close.map bound (reveal execution)
  rw [PMF.map_comp] at h
  exact h

variable (extra : K → MultiRho3.Hash → I → Sound.RO.Digest → List Bytes)

def loggedLaw := keys.bind fun x =>
  let D := MultiRho3.universeFor o.perm v2EquivF_comp (family x) (w x)
    (MultiRho3.monitor (clientAt user x) False)
  (coins D Npriv).bind fun z =>
    (logged (input x) other (extra x) (Campaign.Deferred.oracle D start z.1)
      (user x) z.2 [] [] [] (.slnil)).map fun y => (x,y)

theorem marginal :
    (loggedLaw o keys family user w input other extra).map (fun s => (s.1,s.2.out)) =
      issued o keys family user w input other := by
  unfold loggedLaw issued
  rw [PMF.map_bind]
  apply congrArg (PMF.bind keys)
  funext x
  unfold Coupling.published
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  rw [PMF.map_comp]
  unfold Coupling.actual clientAt
  rw [← Coupling.erase (input x) other (extra x) _ _ _ [] [] [] .slnil,PMF.map_comp]
  rfl

theorem loggedPrivacy (lib : Prover11.Pinned11)
    (pay : ∀ x j, Coupling.Payment (family x j) (input x j))
    (reached : ∀ x, Reached o v2EquivF_comp (family x) (w x) (input x) lib)
    (mask : ∀ x, Masked v2EquivF_comp (family x) (w x)) :
    (∀ s : K × Recorded I V, s.2.out.1.Sublist s.2.full) ∧
    Close ((loggedLaw o keys family user w input other extra).map
      fun s => reveal execution (s.1,s.2.out))
      ((simulated keys family user).map (reveal execution)) privacyLimit ∧
    620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130 :=
  privacy o keys family user w input other execution lib pay reached mask
    (loggedLaw o keys family user w input other extra) Prod.fst (fun s => s.2.out)
    (fun s => s.2.full) (marginal o keys family user w input other extra) (fun s => s.2.asks)

#print axioms marginal
#print axioms loggedPrivacy

#print axioms comparison
#print axioms privacy
end V2.ComposeCoupled
