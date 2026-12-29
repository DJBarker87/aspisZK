import nkwallet.join.Client15NK
import nkwallet.join.Seeded15NK

noncomputable section
namespace V2.Coupling.NK.Fifteen.Client
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open ZK3.Campaign.Seeded Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online
open R3 Fourteen Fourteen.Worker
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {I V : Type} {n r : ℕ}

-- Results after converting the argument and return types of the client.
structure Hooks (I : Type) where
  buildInput : I → Result (Option InputPair)
  attempt : I → Digest → Disk → Fin 8 → Plan → Result Retry5.NK.Trial
  store : Disk → Key → Result (Bool × Disk × List Bytes)
  plans : I → Digest → Disk → PMF (Fin 8 → Plan)

variable (H : MultiRho3.Hash) (a : Hooks I) (pub : I → Wire.PublicPayment)
    (req : I → Online.Request) (hpub : ∀ j, (req j).publicInput = (Wire.statement (pub j)).bytes)
    (rows : I → R3.Witness.Rows)
    (u : I → InputPair) (lo hi : SharedLoPoints) (jobs : Jobs I) (valid : Disk → Prop)
    (other : Retry5.NK.Output → Wire.Result)
local notation "R" => req

-- Separate hypotheses on the three call boundaries, with no distance premise.
def built := build a.buildInput id id pub u rows
def linked := parallel H u lo hi (fun j s d i p => (j,s,d,i,p))
  (fun x => a.attempt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) id jobs
def stored := reservation H Prod.mk (fun x => a.store x.1 x.2) id valid

def get {A : Type} (x : Result A) (fallback : A) : A :=
  if h : ∃ v, x = .ok v then h.choose else fallback

private theorem get_ok {A : Type} (v f : A) : get (.ok v) f = v := by
  have h : ∃ b, Result.ok v = .ok b := ⟨v,rfl⟩
  rw [get,dite_eq_left h]
  exact (Result.ok_injective h.choose_spec).symm

def statementKey (j : I) : Digest :=
  match get (a.buildInput j) none with
  | none => 0
  | some x =>
    match (x.pub.encode_public_bytes).match with
    | .ok (.Ok v) => H (ProverRefine2.bytes v.val)
    | _ => 0

def stepAt (j : I) (s : Digest) (d : Disk) (plans : Fin 8 → Plan) (i : Fin 8) : Step :=
  ⟨(statementKey H a j,MultiRho3.attemptSeed H s i),idx i,
   get (a.attempt j s d i (plans i)) .div,R3.retry s i,[]⟩

def receipt (j : I) (s : Digest) (d : Disk) (plans : Fin 8 → Plan) :=
  get (execute (fun file k => Std.bind (a.store file k) (fun b => Result.ok (id b))) 8 (stepAt H a j s d plans) d) ⟨.div,d,[]⟩

def drive : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → Disk → PMF V
  | _,_,.done v,_,_ => v
  | _,_,.ask k f,s,d => drive (f (H k)) s d
  | _,_,.pay j f,s,d => (a.plans j (s 0) d).bind fun plan =>
    let z := receipt H a j (s 0) d plan
    drive (f (observe other z.out)) (Fin.tail s) z.disk

variable (builder : built a pub rows u) (coordinator : linked H a u lo hi jobs)
    (storage : stored H a valid)

include storage in
theorem preserved (n : ℕ) (x : Fin n → Step) (d : Disk) (hd : valid d) :
    valid (reserveRun H n x d).disk := by
  induction n generalizing d with
  | zero => exact hd
  | succ n ih =>
    obtain ⟨b,_,hv,next⟩ := storage.2 d hd (x 0).key
    rw [hv] at next
    rw [reserveRun]
    by_cases dup : has d (x 0).key
    · simpa only [dup,ite_true] using hd
    simp only [reserve,dup,ite_false] at next ⊢
    cases Retry5.NK.classify (item (x 0)) with
    | inl => exact ih _ _ next
    | inr => exact next

include hpub builder coordinator storage in
theorem same (j : I) (s : Digest) (d : Disk) (hd : valid d) (plan : Fin 8 → Plan) :
    receipt H a j s d plan = reserveRun H 8 (Adaptive.steps H R u lo hi j s) d := by
  have key : statementKey H a j = Adaptive.digestAt H R j := by
    obtain ⟨b,h,e⟩ := (builder j).1
    change b = some (u j) at e
    change a.buildInput j = .ok b at h
    obtain ⟨v,enc,eq⟩ := digest builder H req hpub j
    rw [statementKey,h,get_ok,e]
    dsimp only
    rw [enc,Result.match.ok]
    exact eq
  have steps : stepAt H a j s d plan = Adaptive.steps H R u lo hi j s := by
    funext i
    obtain ⟨b,h,e⟩ := (coordinator j s d i).1 (plan i)
    change a.attempt j s d i (plan i) = .ok b at h
    change b = Worker.run _ _ at e
    rw [stepAt,h,get_ok,e,session,(coordinator j s d i).2,key]
    by_cases zero : i = 0 <;>
      simp [Adaptive.steps,schedule,R3.retry,MultiRho3.attemptSeed,retryKey,zero]
  have eq := reserved H storage 8 (Adaptive.steps H R u lo hi j s) d hd
  change execute (fun file k => Std.bind (a.store file k) (fun b => Result.ok (id b))) _ _ _ = _ at eq
  rw [receipt,steps,eq,get_ok]

include hpub builder coordinator storage in
theorem adapt (t : Wire.Client I V n r) (s : Fin n → Digest) (d : Disk) (hd : valid d) :
    drive H a other t s d = Adaptive.wallet H R u lo hi other t s d := by
  induction t generalizing d with
  | done => rfl
  | ask k f ih => exact ih _ _ _ hd
  | pay j f ih =>
    rw [drive,Adaptive.wallet]
    simp only [same H a pub req hpub rows u lo hi jobs valid builder coordinator storage j (s 0) d hd,
      PMF.bind_const]
    exact ih _ _ _ (preserved H a valid storage _ _ _ hd)
#print axioms preserved
#print axioms same
#print axioms adapt
end V2.Coupling.NK.Fifteen.Client
