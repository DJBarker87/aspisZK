import nkwallet.join.Adaptive14NK
import nkwallet.join.ChargeNK
import nkwallet.join.LedgerLawNK

noncomputable section
namespace V2.Coupling.NK.Fourteen.Adaptive
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3 R3.Stop12 AspisV2Prover f5w24_prover Worker
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash)
    (request : I → Request) (input : I → InputPair)
    (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result)

structure Pool where
  jobs : I → Digest → List Bytes → Fin 8 → Session
  plans : I → Digest → List Bytes → PMF (Fin 8 → Plan)
  link : ∀ j s d i, serial (jobs j s d i) = trial H (input j).pub (input j).trace s lo hi i

variable (workers : Pool H input lo hi)
def parallel : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → List Bytes → PMF V
  | _,_,.done v,_,_ => v
  | _,_,.ask key k,s,file => parallel (k (H key)) s file
  | _,_,.pay j k,s,file =>
    let w := worker H (s 0) (digestAt H request j) (input j) lo hi (workers.jobs j (s 0) file)
    ((workers.plans j (s 0) file).map (fun p => reserveRun H 8 (w p) file)).bind fun a =>
      parallel (k (observe other a.out)) (Fin.tail s) a.disk

theorem serialise (t : Wire.Client I V n r) (s : Fin n → Digest) (file : List Bytes) :
    parallel H request input lo hi other workers t s file =
      wallet H request input lo hi other t s file := by
  induction t generalizing file with
  | done => rfl
  | ask key k ih => exact ih _ s file
  | pay j k ih =>
    rw [parallel,law _ _ _ _ _ _ _ _ _ (workers.link j (s 0) file),PMF.pure_bind,wallet]
    exact ih _ _ _

-- This event has no reservation or schedule condition.
def accurate : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → Prop
  | _,_,.done _,_ => True
  | _,_,.ask key k,s => accurate (k (H key)) s
  | _,_,.pay j k,s =>
    let w := tape e π H request j (s 0)
    let ans := model e π H request j (s 0)
    ans ≠ .failedSeed ∧
    stages H (input j).pub (input j).trace (s 0) lo hi e w (log12 e (request j) w H) ∧
    accurate (k ans) (Fin.tail s)

variable (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
attribute [local irreducible] model steps log12 reserveRun trial stages

include large small in
theorem sufficient (t : Wire.Client I V n r) (s : Fin n → Digest) (file : List Bytes)
    (z : Ledger) (init : scan file = z.map pair)
    (fresh : clean input (digestAt H request) lo hi other H t s z)
    (ok : accurate e π H request input lo hi t s) :
    good e π H request input lo hi t s file := by
  induction t generalizing file z with
  | done => trivial
  | ask key k ih => exact ih _ s file z init fresh ok
  | pay j k ih =>
    rw [R3.clean] at fresh
    rw [accurate] at ok
    obtain ⟨seed,check,more⟩ := ok
    obtain ⟨unique,tail⟩ := fresh
    rw [good]
    unfold steps
    refine ⟨⟨z,init,unique⟩,seed,check,?_⟩
    let w := tape e π H request j (s 0)
    let l := log12 e (request j) w H
    have matched : Matches (model e π H request j (s 0))
        (driver H (input j).pub (input j).trace (s 0)) := by
      unfold model
      exact Stop12.stopped e w l _ ((stageIff H (input j).pub (input j).trace (s 0) lo hi e w l).mp check)
          _ (running H _ _ _ lo hi large small)
    rw [← (project other _ _ matched).resolve_right seed] at tail
    exact ih _ _ _ _ (Fourteen.reserved H (s 0) (digestAt H request j) (input j)
      lo hi (fun _ => []) file z init unique large small).2.1 tail more

variable {K : Type} [Fintype K] (keys : PMF K) (U : K → Finset Bytes)
    (req : K → I → Request) (rust : K → I → InputPair) (client : K → Wire.Client I V n r)
    (pool : ∀ x z, Pool (oracle U x (n := n) z) (rust x) lo hi)
local notation "C" => (fun x => coins (U x) n)

def threaded := keys.bind fun x => (coins (U x) n).bind fun z =>
  (parallel (oracle U x z) (req x) (rust x) lo hi other (pool x z) (client x) z.2 []).map (fun y => (x,y))

def error := avg keys fun x => Honest.chance (coins (U x) n) fun z =>
  ¬accurate e π (oracle U x z) (req x) (rust x) lo hi (client x) z.2

private theorem union {A : Type} [Fintype A] (p : PMF A) (a b c : A → Prop)
    (h : ∀ x, a x → b x → c x) :
    Honest.chance p (fun x => ¬c x) ≤
      Honest.chance p (fun x => ¬a x) + Honest.chance p (fun x => ¬b x) := by
  simp only [Honest.chance,avg,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases ha : a i
  · by_cases hb : b i
    · simp [ha,hb,h i ha hb]
    · simp [ha,hb]; split <;> norm_num
  · simp [ha]; split_ifs <;> norm_num

include large small other
theorem separate (inc : ∀ x, Covers (U x)) :
    residual e π lo hi keys U C req rust client ≤
      birthday 0 (8*n) + error e π lo hi keys U req rust client := by
  unfold residual error
  rw [← Wire.constantMean keys (birthday 0 (8*n))]
  simp only [avg,← Finset.sum_add_distrib,← mul_add]
  apply Wire.meanMono
  intro x
  have charge := allAttempts (U x) (inc x) ∅ n
  rw [Finset.card_empty] at charge
  rw [← charge]
  apply union
  intro z clear ok
  exact sufficient e π _ _ _ _ _ other large small _ _ [] [] rfl
    (toClean _ _ _ _ _ _ _ _ _ List.nodup_nil (safe _ _ _ _ _ _ _ _ _ clear)) ok

theorem campaign (inc : ∀ x, Covers (U x)) (size : n = 2^20)
    (sim : PMF (K × V)) (modelBound : Close (balanced e π keys U C req client) sim (620901/10^45)) :
    Close (threaded lo hi other keys U req rust client pool) sim
      (620901/10^45 + (1 / 2^211 + error e π lo hi keys U req rust client)) := by
  unfold threaded
  simp only [serialise]
  apply (compose e π lo hi other large small keys U C req rust client sim modelBound).mono
  apply add_le_add_right
  refine (separate e π lo hi other large small keys U req rust client inc).trans ?_
  apply add_le_add_left
  rw [size]
  exact (unionBound _ _).trans emptyCampaign.le

#print axioms serialise
#print axioms sufficient
#print axioms separate
#print axioms campaign
end V2.Coupling.NK.Fourteen.Adaptive
