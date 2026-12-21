import runsmeter.Tables

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.Cost2.Security V2.SimSound3
variable {h k n r Q D T : ℕ} {I V α Ω : Type}

def calls (k count : ℕ) : List (Work.Call k) :=
  List.replicate count (.permute .outside)

theorem price_calls (count : ℕ) : Work.charge (calls k count) = count := by
  simp [Work.charge, calls, Work.price]

theorem split_calls (a b : ℕ) : calls k (a + b) = calls k a ++ calls k b :=
  List.replicate_add ..

private theorem uniform {β : Type} (xs : List β) (c : ℕ) :
    xs.flatMap (fun _ => calls k c) = calls k (c * xs.length) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.mul_succ, Nat.add_comm, split_calls]

theorem log_null (xs : List Input20) : calls k (2 * xs.length) = nfCalls k xs :=
  (uniform xs 2).symm

theorem log_open (xs : List Opening) : calls k (3 * xs.length) = openingCalls k xs :=
  (uniform xs 3).symm

inductive Phase where
  | caller | sim | setup | batch

/-- The incoming execution can interleave phases. A SHA reply belongs to
the sampled tape. The permutation interpreter computes each block reply. -/
inductive Front (h k : ℕ) where
  | ready (a : Frame h k)
  | permute (phase : Phase) (who : Work.Caller k) (s m : StateM) (next : StateM → Front h k)
  | sha (phase : Phase) (who : Work.Caller k) (b : RO.Exchange.Bytes) (reply : RO.Digest)
      (next : RO.Digest → Front h k)
  | compress (phase : Phase) (who : Work.Caller k) (next : Front h k)

structure Record (h k : ℕ) where
  data : Frame h k
  caller : List (Work.Call k)
  sim : List (Work.Call k)
  setup : List (Work.Call k)
  batch : List (Work.Call k)

def record (p : Phase) (c : Work.Call k) (a : Record h k) : Record h k :=
  match p with
  | .caller => {a with caller := c :: a.caller}
  | .sim => {a with sim := c :: a.sim}
  | .setup => {a with setup := c :: a.setup}
  | .batch => {a with batch := c :: a.batch}

def start : Front h k → Record h k
  | .ready a => ⟨a, [], [], [], []⟩
  | .permute p who s m next => record p (.permute who) (start (next (eval (block s m)).1))
  | .sha p who b y next => record p (.sha who b y) (start (next y))
  | .compress p who next => record p (.compress who) (start next)

def Record.total (a : Record h k) :=
  Work.charge a.caller + Work.charge a.sim + Work.charge a.setup + Work.charge a.batch

theorem price_record (p : Phase) (c : Work.Call k) (a : Record h k) :
    (record p c a).total = Work.price c + a.total := by
  cases p <;> simp only [Record.total, record, Work.charge, List.map_cons, List.sum_cons] <;> omega

theorem price_permute (p : Phase) (who : Work.Caller k) (s m : StateM)
    (next : StateM → Front h k) :
    (start (.permute p who s m next)).total =
      1 + (start (next (blockState s m 11))).total := by
  rw [start, price_record, eval_block]
  rfl

def finish (f : Step h k α) (a : Record h k) : Option α × Work.Receipt k :=
  let (out, count) := eval (execute f a.data)
  (out, ⟨a.caller, a.sim ++ a.setup ++ calls k count, a.batch⟩)

theorem finish_total (f : Step h k α) (a : Record h k) :
    (finish f a).2.total = a.total + (eval (execute f a.data)).2 := by
  simp only [finish, Work.Receipt.total, Record.total, charge_append, price_calls]
  omega

/-- Fix the input law and the program before quantifying over the proposed
output and receipt. Check all samples, including those outside the support. -/
def operational (law : PMF Ω) (front : Ω → Front h k) (f : Step h k α) : Runs Ω α k :=
  fun μ out log => μ = law ∧ ∀ z, finish f (start (front z)) = (out z, log z)

def setupCalls (a : Record h k) := a.setup ++ calls k (pathWork a.data)

/-- These are size bounds on the upstream execution and the target list.
Setup includes every traversal of a target path. -/
structure Limits (n Q D T : ℕ) (a : Record h k) : Prop where
  caller : Work.charge a.caller ≤ Q
  sim : Work.charge a.sim ≤ 2972 * n
  setup : Work.charge a.setup + pathWork a.data ≤ 3 * D + h + 6 * n
  batch : Work.charge a.batch ≤ 57 * k
  targets : a.data.wanted.length ≤ T

theorem setup_le {a : Record h k} (l : Limits n Q D T a) :
    Work.charge (setupCalls a) ≤ 3 * D + h + 6 * n := by
  rw [setupCalls, charge_append, price_calls]
  exact l.setup

variable (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g) (reg : Registry g W p)
local notation "R" => recovery g W
local notation "H" => history g W p reg
local notation "E" => spends g W
variable (law : PMF (Keys h)) (front : Redirect3.Sample h n r → Front h k)
    (data : ∀ z, (start (front z)).data = frame g W p z)
    (size : ∀ z, Limits n Q D T (start (front z)))
local notation "μ" => Live.simTapeJoint law n r

def aux (z : Redirect3.Sample h n r) : AuxReceipt g R Q D T z where
  caller := (start (front z)).caller
  sim := (start (front z)).sim
  setup := setupCalls (start (front z))
  batch := (start (front z)).batch
  callerLe := (size z).caller
  simLe := (size z).sim
  setupLe := setup_le (size z)
  batchLe := (size z).batch
  targetsLe := by
    have le := (size z).targets
    rw [data z] at le
    exact le

theorem runSalt :
    operational μ front saltStep μ (active g W (reduceSalt ∘ (H).ledger))
      (fun z => saltReceipt g R (aux g W p front data size z)) := by
  refine ⟨rfl, fun z => ?_⟩
  simp only [finish, data, salt_exact g W p reg, saltReceipt, aux, setupCalls, List.append_assoc]

theorem runNull :
    operational μ front nullStep μ (active g W (collision ∘ inputs g R))
      (fun z => nfReceipt g R (aux g W p front data size z)) := by
  refine ⟨rfl, fun z => ?_⟩
  simp only [finish, data, null_exact, split_calls, log_null, nfReceipt, aux, setupCalls,
    collisionCalls, List.append_assoc]

theorem runBind :
    operational μ front bindStep μ (active g W (findOpening g R H E))
      (fun z => openingReceipt g R H E (aux g W p front data size z)) := by
  refine ⟨rfl, fun z => ?_⟩
  have eq : calls k (3 * (k + (targetOpenings g R H z).length)) =
      findOpeningCalls g R H E z := by
    rw [findOpeningCalls, ← log_open, ← log_open, spentOpenings_length, Nat.mul_add, split_calls]
  simp only [finish, data, bind_exact g W p reg, split_calls, eq, openingReceipt, aux,
    setupCalls, List.append_assoc]

def checks {curve : ℕ → ℚ}
    (salts : CR (operational μ front saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (operational μ front nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (operational μ front bindStep) Opening.collide 6 (inRange curve))
    (range : Q + auxCeiling n h k D T + 6 < 2 ^ 128) :
    Checks g W p reg law Q (auxCeiling n h k D T) curve :=
  BudgetModel.checks_of_auxReceipt g W p reg law _ _ _ salts serials binding
    (aux g W p front data size) (runSalt g W p reg law front data size)
    (runNull g W p law front data size) (runBind g W p reg law front data size) range

#print axioms price_calls
#print axioms log_null
#print axioms log_open
#print axioms price_record
#print axioms price_permute
#print axioms finish_total
#print axioms setup_le
#print axioms aux
#print axioms runSalt
#print axioms runNull
#print axioms runBind
#print axioms checks
end V2Model.D1Route.RunsMeter
