import Physical
import SettlementLog
import ColumnValues
import Priv3.Pin3.Campaign

noncomputable section
namespace V2.Coupling.CampaignLog
open Aeneas Aeneas.Std AspisV2Prover aspis_statement.pool_v1.f5w24_types
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Cost2 Universal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash) (u : InputPair) (s : Digest) (a : Tables)

def reached := (List.finRange 8).filter fun i => decide (∀ j < i,
  trial H u.pub u.trace s a.lo a.hi j = .ok (.Err .Rejected))

def seedRequests (i : Fin 8) : List Bytes := if i = 0 then [] else [retryKey s i]

theorem retry (i : Fin 8) :
    (i ∈ reached H u s a ↔ ∀ j < i, trial H u.pub u.trace s a.lo a.hi j = .ok (.Err .Rejected)) ∧
    OpenHash.V2.Retry5.seedAt (host H) (fast H) (block s) (idx i) =
      .ok (block (((seedRequests s i).map H).headD s)) ∧
    OpenHash.V2.Retry5.schedule (host H) (fast H) u.pub u.trace (block s)
      a.lo a.hi 0#u8 8 rfl i = (idx i,trial H u.pub u.trace s a.lo a.hi i) := by
  refine ⟨by simp [reached],?_,row _ _ _ _ _ _ _⟩
  rw [seed]
  by_cases h : i = 0 <;> simp [MultiRho3.attemptSeed,seedRequests,h,retryKey]

abbrev Body := MultiRho3.Hash → InputPair → Digest → Fin 8 → List Bytes

def internal (body : Body) :=
  ((reached H u s a).flatMap fun i => seedRequests s i ++ body H u s i).reverse

variable {K I V E Q : Type} [Fintype K] (o : Order) (keys : PMF K)
    (family : K → I → PublicPayment)
    (w : ∀ x j, Online.Witness (statement (family x j)))
    (pub : K → I → PairForestTerminalStatement24) (rows : K → I → Prover7.Rows)
    (lib : Prover11.Pinned11) (other : Retry5.Output → Wire.Result)
    (user : K → Client I V (2^20) (2^96)) (body : Body)
    (execute : (Trace × List I × V) → List E) (queries : E → List Q) (invoke : Q → Settlement.Call)

def client (x : K) := SimSound3.record (user x) [] []
def wit (x : K) := witnesses v2EquivF_comp (family x) (w x)
def oracleLog (x : K) (h : MultiRho3.Hash) (j : I) (master : Digest) :=
  internal h (inputs (pub x) (rows x) j) master (tables lib) body

def law := keys.bind fun x =>
  let D := MultiRho3.universeFor o.perm v2EquivF_comp (family x) (wit family w x)
    (MultiRho3.monitor (client user x) False)
  (coins D (2^20)).bind fun z =>
    let h := Campaign.Deferred.oracle D start z.1
    (logged (inputs (pub x) (rows x)) other (oracleLog pub rows lib body x) h
      (user x) z.2 [] [] [] .slnil).map fun y => (x,Settlement.attach h execute queries invoke y)

def issued := keys.bind fun x =>
  (Coupling.published o.perm v2EquivF_comp (family x) (wit family w x)
    (inputs (pub x) (rows x)) other (client user x)).map fun y => (x,y)

def simulated := keys.bind fun x =>
  (Wire.interact v2EquivF_comp (family x) (client user x) start).map fun y => (x,y)

def reveal (p : K × (Trace × List I × V)) := (p,execute p.2)
local notation "experiment" => law o keys family w pub rows lib other user body execute queries invoke

omit [Fintype K] in
theorem marginal :
    (experiment).map (fun s => (s.1,s.2.out)) = issued o keys family w pub rows other user := by
  unfold law issued
  rw [PMF.map_bind]
  apply congrArg (PMF.bind keys)
  funext x
  unfold Coupling.published
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  rw [PMF.map_comp]
  unfold Coupling.actual client
  rw [← Settlement.marginal _ (inputs (pub x) (rows x)) other
    (oracleLog pub rows lib body x) execute queries invoke (user x) z.2,PMF.map_comp,PMF.map_comp]
  rfl

def limit := ZK3.Pin3.privacyBoundOfFree 8246 (2^20) (2^96) (2^20) (2^20)

theorem comparison (fields : ∀ x j, PublicFields (family x j) (pub x j))
    (valid : ∀ x j, (w x j).2.1.1 = logical (rows x j))
    (rest : ∀ x, Remaining o v2EquivF_comp (family x) (w x) (pub x) (rows x) lib) :
    (∀ y : Recorded I V, y.out.1.Sublist y.full) ∧
    Close ((experiment).map fun y => reveal execute (y.1,y.2.out))
      ((simulated keys family user).map (reveal execute)) limit ∧
    limit < dy 130 := by
  refine ⟨fun y => y.asks,?_,ZK3.Pin3.campaign.2.2⟩
  have h : Close (issued o keys family w pub rows other user) (simulated keys family user) limit :=
    Hybrid.Lazy.PrivateDraws.constant _ _ _ fun x =>
      SimSound3.Close.map (Universal.privacy o v2EquivF_comp (family x) (w x) (pub x) (rows x)
        lib (fields x) (valid x) (rest x) other (client user x) (2^96) (2^20) (2^20) (by omega))
        (fun y => (x,y))
  rw [← marginal o keys family w pub rows lib other user body execute queries invoke] at h
  have revealStep := SimSound3.Close.map h (reveal execute)
  rw [PMF.map_comp] at revealStep
  exact revealStep

#print axioms retry
#print axioms marginal
#print axioms comparison
end V2.Coupling.CampaignLog
