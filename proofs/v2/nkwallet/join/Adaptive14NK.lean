import nkwallet.join.Worker14NK
import nkwallet.join.Log14NK

noncomputable section
namespace V2.Coupling.NK.Fourteen.Adaptive
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3 R3.Stop12 AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash)
    (request : I → Request) (input : I → InputPair)
    (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result)

def digestAt (j : I) := H (List.ofFn (request j).publicInput.bytes)
def tape (j : I) (s : Digest) :=
  MultiRho3.permSeed π e (request j).publicInput (digestAt H request j) H s
def model (j : I) (s : Digest) :=
  let w := tape e π H request j s
  Wire.serialise (finish12 e w (log12 e (request j) w H))

def steps (j : I) (s : Digest) :=
  schedule H s (digestAt H request j) (input j) lo hi (fun _ => [])

-- External queries and the master seed vector are shared between the runs.
def reference : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask key k,s => reference (k (H key)) s
  | _,_,.pay j k,s => reference (k (model e π H request j (s 0))) (Fin.tail s)

def wallet : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → List Bytes → PMF V
  | _,_,.done v,_,_ => v
  | _,_,.ask key k,s,file => wallet (k (H key)) s file
  | _,_,.pay j k,s,file =>
    let receipt := reserveRun H 8 (steps H request input lo hi j (s 0)) file
    wallet (k (observe other receipt.out)) (Fin.tail s) receipt.disk

-- Each term in the event refers to the actual tape at this visit.
def good : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → List Bytes → Prop
  | _,_,.done _,_,_ => True
  | _,_,.ask key k,s,file => good (k (H key)) s file
  | _,_,.pay j k,s,file =>
    let x := steps H request input lo hi j (s 0)
    let w := tape e π H request j (s 0)
    let ans := model e π H request j (s 0)
    (∃ z, scan file = z.map pair ∧ (inserted (reached 8 x) z).Nodup) ∧
    ans ≠ .failedSeed ∧
    stages H (input j).pub (input j).trace (s 0) lo hi e w (log12 e (request j) w H) ∧
    good (k ans) (Fin.tail s) (reserveRun H 8 x file).disk

variable (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
attribute [local irreducible] model steps log12 reserveRun trial stages

include large small in
theorem equal (t : Wire.Client I V n r) (s : Fin n → Digest) (file : List Bytes)
    (h : good e π H request input lo hi t s file) :
    wallet H request input lo hi other t s file = reference e π H request t s := by
  induction t generalizing file with
  | done => rfl
  | ask key k ih => exact ih _ s file h
  | pay j k ih =>
    rw [good] at h
    obtain ⟨⟨z,init,unique⟩,seed,check,tail⟩ := h
    let w := tape e π H request j (s 0)
    let l := log12 e (request j) w H
    let ans := model e π H request j (s 0)
    have matched : Matches ans (driver H (input j).pub (input j).trace (s 0)) := by
      unfold ans model
      exact Stop12.stopped e w l _
        ((stageIff H (input j).pub (input j).trace (s 0) lo hi e w l).mp check) _
        (running H _ _ _ lo hi large small)
    have view := (project other _ _ matched).resolve_right seed
    let x := steps H request input lo hi j (s 0)
    have out : (reserveRun H 8 x file).out = driver H (input j).pub (input j).trace (s 0) := by
      unfold x steps
      unfold steps at unique
      exact (reserved H (s 0) (digestAt H request j) (input j) lo hi
        (fun _ => []) file z init unique large small).1
    rw [wallet,reference]
    rw [out,← view]
    exact ih ans _ _ tail

variable {K : Type} [Fintype K] (keys : PMF K) (U : K → Finset Bytes)
    (law : ∀ x, PMF (MultiRho3.Randomness (U x) n))
    (req : K → I → Request) (rust : K → I → InputPair) (client : K → Wire.Client I V n r)

def oracle (x : K) (z : MultiRho3.Randomness (U x) n) :=
  Campaign.Deferred.oracle (U x) start z.1

local notation "h₀" => oracle U
def real := keys.bind fun x => (law x).bind fun z =>
  (wallet (h₀ x z) (req x) (rust x) lo hi other (client x) z.2 []).map (fun y => (x,y))

def balanced := keys.bind fun x => (law x).bind fun z =>
  (reference e π (h₀ x z) (req x) (client x) z.2).map (fun y => (x,y))

def residual := avg keys fun x => Honest.chance (law x) fun z =>
  ¬good e π (h₀ x z) (req x) (rust x) lo hi (client x) z.2 []

local notation "A" => real lo hi other keys U law req rust client
local notation "B" => balanced e π keys U law req client
local notation "ε" => residual e π lo hi keys U law req rust client
include large small

theorem distance : Close A B ε := by
  unfold real balanced residual
  apply mixture
  intro x
  unfold Honest.chance
  apply mixture
  intro z
  split
  · exact Close.one _ _
  · rename_i ok
    rw [equal e π _ _ _ _ _ _ large small _ _ _ (not_not.mp ok)]
    exact Close.same _

-- The model comparison is a separate inequality, applicable only to its
-- particular valid payment family, table, entropy law and budget.
theorem compose (sim : PMF (K × V)) (modelBound : Close B sim (620901/10^45)) :
    Close A sim (620901/10^45 + ε) := by
  rw [add_comm]
  exact (distance e π lo hi other large small keys U law req rust client).trans modelBound

#print axioms equal
#print axioms distance
#print axioms compose
end V2.Coupling.NK.Fourteen.Adaptive
