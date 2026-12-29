import nkwallet.join.Reserve14NK
noncomputable section
namespace V2.Coupling.NK.Fourteen.Worker
open R3 Sound.RO Sound.RO.Exchange AspisV2Prover f5w24_prover
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 380000

abbrev Buffer := Fin 262144 → UInt8
inductive Phase where | c1 | c2 | folded
def units : Phase → ℕ | .folded => 8192 | _ => 2048
def chunk : Phase → ℕ | .c1 => 16 | .c2 => 32 | .folded => 64
def stride : Phase → ℕ | .folded => 32 | _ => 128
def width (p : Phase) := chunk p * stride p
def count (p : Phase) := units p / chunk p

theorem partition (p : Phase) : count p * chunk p = units p ∧
    count p * width p = 262144 ∧ 0 < width p ∧ 0 < chunk p := by
  cases p <;> decide

-- Ticket k comes from the kth successful fetch-and-add. Completion order is free.
theorem claim (p : Phase) (k : ℕ) :
    (k * chunk p < units p ↔ k < count p) ∧
    (k < count p → min (k * chunk p + chunk p) (units p) = (k+1) * chunk p) := by
  rw [← (partition p).1,Nat.mul_lt_mul_right (partition p).2.2.2]
  exact ⟨Iff.rfl,fun h => by rw [← Nat.succ_mul,min_eq_left (Nat.mul_le_mul_right _ h)]⟩

def owner (p : Phase) (i : Fin 262144) : Fin (count p) :=
  ⟨i.val / width p, (Nat.div_lt_iff_lt_mul (partition p).2.2.1).mpr
    (by rw [(partition p).2.1]; exact i.isLt)⟩

def localByte (p : Phase) (i : Fin 262144) : Fin (width p) :=
  ⟨i.val % width p,Nat.mod_lt _ (partition p).2.2.1⟩

theorem address (p : Phase) (i : Fin 262144) :
    (owner p i).val * chunk p * stride p + (localByte p i).val = i.val := by
  rw [Nat.mul_assoc,← width,Nat.mul_comm]
  exact Nat.div_add_mod _ _

structure Sweep (p : Phase) where
  sequential : Buffer
  part : Fin (count p) → Fin (width p) → UInt8
  -- Range contract for these exact packed coefficients and salt.
  same : ∀ k j i, k.val * chunk p * stride p + j.val = i.val →
    part k j = sequential i

structure Order (p : Phase) where
  previous : Buffer
  done : List (Fin (count p))
  complete : ∀ k, k ∈ done

def write {p : Phase} (job : Sweep p) (old : Buffer) (k : Fin (count p)) : Buffer :=
  fun i => if owner p i = k then job.part k (localByte p i) else old i

theorem sweep {p : Phase} (job : Sweep p) (order : Order p) :
    order.done.foldl (write job) order.previous = job.sequential := by
  funext i
  suffices ∀ ks : List (Fin (count p)), ∀ initial : Buffer,
      ks.foldl (write job) initial i =
        if owner p i ∈ ks then job.sequential i else initial i by
    rw [this,ite_eq_left (order.complete _)]
  intro ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    intro initial
    simp only [List.foldl_cons,ih,List.mem_cons]
    by_cases eq : owner p i = k
    · subst k
      simp [write,job.same _ _ _ (address p i)]
    · simp [write,eq]

-- The coordinator may stop before any sweep, including on a Rust error.
inductive Session where
  | stop (answer : Retry5.NK.Trial)
  | submit (p : Phase) (job : Sweep p) (next : Buffer → Session)

def serial : Session → Retry5.NK.Trial
  | .stop a => a
  | .submit _ job next => serial (next job.sequential)

abbrev Plan := (p : Phase) → Sweep p → Order p
def run (plan : Plan) : Session → Retry5.NK.Trial
  | .stop a => a
  | .submit p job next =>
    let o := plan p job
    run plan (next (o.done.foldl (write job) o.previous))

theorem session (plan : Plan) (s : Session) : run plan s = serial s := by
  induction s with
  | stop => rfl
  | submit p job next ih => rw [run,serial,sweep]; apply ih

variable (H : MultiRho3.Hash) (master d : Digest) (u : InputPair)
  (lo hi : SharedLoPoints) (jobs : Fin 8 → Session)
local notation "X" => schedule H master d u lo hi (fun _ => [])

def worker (plan : Fin 8 → Plan) (i : Fin 8) : Step :=
  { X i with result := run (plan i) (jobs i) }

-- Equality includes refused reservations, exhaustion and the final file.
theorem law (file : List Bytes) (plans : PMF (Fin 8 → Plan))
    (link : ∀ i, serial (jobs i) = trial H u.pub u.trace master lo hi i) :
    plans.map (fun plan => reserveRun H 8 (worker H master d u lo hi jobs plan) file) =
      PMF.pure (reserveRun H 8 X file) := by
  have h (plan) : worker H master d u lo hi jobs plan = X := by
    funext i
    rw [worker,session,link]
    rfl
  simp only [h,PMF.map,Function.comp_def,PMF.bind_const]

#print axioms partition
#print axioms claim
#print axioms address
#print axioms sweep
#print axioms session
#print axioms law
end V2.Coupling.NK.Fourteen.Worker
