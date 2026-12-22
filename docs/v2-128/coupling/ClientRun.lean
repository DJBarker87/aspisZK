import Stopping
import Monitor

noncomputable section
namespace V2.Coupling
open AspisV2Prover f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

structure InputPair where
  pub : PairForestTerminalStatement24
  trace : Trace24

/-- Project the proof and attempt number. A client can choose any wire
response on a private sampling failure. -/
def observe (other : Retry5.Output → Wire.Result) (o : Retry5.Output) : Wire.Result :=
  match o.match with
  | .ok (.Ok (v,_,i)) =>
    if h : i.val < 8 then .proof ⟨i.val,h⟩ (ProverRefine2.bytes v.val) else other o
  | .ok (.Err .Transcript) => .failedScan
  | .ok (.Err .AttemptsExhausted) => .exhausted
  | _ => other o

theorem project (other : Retry5.Output → Wire.Result) (r : Wire.Result) (o : Retry5.Output)
    (m : Matches r o) : r = observe other o ∨ r = .failedSeed := by
  cases r with
  | failedSeed => exact .inr rfl
  | exhausted | failedScan => left; rw [show o = _ from m]; rfl
  | proof i b =>
    obtain ⟨v,r,rfl,rfl⟩ := m
    left
    simp only [observe,Aeneas.Std.Result.match.ok,dite_eq_left (show (idx i).val < 8 from i.isLt)]
    rfl

variable {I V : Type} {n r : ℕ} (o : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (other : Retry5.Output → Wire.Result)

def bundle (H : MultiRho3.Hash) (c : Request) (s : Digest) :=
  permSeed o e c.publicInput (H (List.ofFn c.publicInput.bytes)) H s

def play (H : MultiRho3.Hash) : {n r : ℕ} → Client I V n r → (Fin n → Digest) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask k contn,seeds => play H (contn (H k)) seeds
  | _,_,.pay j contn,seeds =>
    let p := input j
    play H (contn (observe other (driver H p.pub p.trace (seeds 0)))) (Fin.tail seeds)

def Local (lo hi : SharedLoPoints) :=
  ∀ (H : MultiRho3.Hash) (s : Digest) (j : I),
    let c := Online.request (w j)
    let b := bundle o e H c s
    AtLive e b (MultiRho3.logOf e H c b) (trial H (input j).pub (input j).trace s lo hi)

variable (lo hi : SharedLoPoints)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (steps : Local o e family w input lo hi)

theorem marked (H : MultiRho3.Hash) (t : Client I V n r) (seeds : Fin n → Digest) :
    executeWith o e H (calls family w (monitor t True)) seeds = PMF.pure none := by
  unfold calls
  induction t with
  | done => simp only [monitor,client,instantiate,executeWith,ite_true]
  | ask k contn ih => simp only [monitor,client,instantiate,executeWith]; exact ih _ _
  | pay j contn ih => simp only [monitor,client,instantiate,executeWith,true_or]; exact ih _ _


#print axioms marked
end V2.Coupling
