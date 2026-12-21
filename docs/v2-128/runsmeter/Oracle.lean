import redirect3.Consumption

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- A request absorbs a rate block and returns the full post-permutation state.
The continuation may choose the next request from the reply. -/
inductive Program (α : Type) where
  | done (a : α)
  | ask (state msg : StateM) (next : StateM → Program α)

variable {α β : Type}

def Program.thenDo (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .done a => f a
  | .ask s m next => .ask s m fun t => (next t).thenDo f

instance : Monad Program where
  pure := .done
  bind := Program.thenDo

def block (s m : StateM) : Program StateM := .ask s m .done

/-- Only the interpreter evaluates a Poseidon2-24 block. -/
def eval : Program α → α × ℕ
  | .done a => (a, 0)
  | .ask s m next =>
    let (a, n) := eval (next (blockState s m 11))
    (a, n + 1)

theorem eval_pure (a : α) : eval (pure a) = (a, 0) := rfl

theorem eval_bind (p : Program α) (f : α → Program β) :
    eval (p >>= f) = ((eval (f (eval p).1)).1, (eval p).2 + (eval (f (eval p).1)).2) := by
  change eval (p.thenDo f) = _
  induction p with
  | done => simp [Program.thenDo, eval]
  | ask s m next ih =>
    simp only [Program.thenDo, eval, ih, Nat.succ_add]

theorem eval_block (s m : StateM) : eval (block s m) = (blockState s m 11, 1) := rfl

def walk (f : α → Program β) : List α → Program (List β)
  | [] => pure []
  | a :: xs => do
    let b ← f a
    let bs ← walk f xs
    return b :: bs

theorem eval_walk (f : α → Program β) (g : α → β) (cost : α → ℕ)
    (step : ∀ a, eval (f a) = (g a, cost a)) (xs : List α) :
    eval (walk f xs) = (xs.map g, (xs.map cost).sum) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [walk, eval_bind, step, ih, eval_pure, Nat.add_zero, List.map_cons, List.sum_cons]

theorem eval_table (f : α → Program β) (g : α → β) (c : ℕ)
    (step : ∀ a, eval (f a) = (g a, c)) (xs : List α) :
    eval (walk f xs) = (xs.map g, c * xs.length) := by
  rw [eval_walk f g (fun _ => c) step]
  simp [List.map_const', Nat.mul_comm]

def firstTen (s : StateM) : Digest24 := fun i => s i.val

def serialState (x : Input20) : Program StateM := do
  let mid ← block initial25 (first x)
  block mid (second x)

def serial (x : Input20) : Program Digest24 := do
  return firstTen (← serialState x)

def account (key : Key) : Program Digest24 := do
  let init : StateM := fun i => if i = 14 then 0x41530001 else if i = 15 then 10 else 0
  let msg : StateM := fun i => if hi : i < 10 then key ⟨i,hi⟩ else 0
  return firstTen (← block init msg)

def digest (o : Opening) : Program Digest24 := do
  let pk ← account o.sk
  let init : StateM := fun i => if i = 14 then 0x41530003 else if i = 15 then 22 else 0
  let a : StateM := fun i =>
    if hi : i < 10 then pk ⟨i, hi⟩
    else if hi2 : i < 14 then o.salt ⟨i - 10, by omega⟩ else 0
  let mid ← block init a
  let b : StateM := fun i =>
    if hi : i < 6 then o.salt ⟨i + 4, by omega⟩
    else if i = 6 then o.value.val else if i = 7 then o.asset else 0
  return firstTen (← block mid b)

def derive : Tag → Program Digest24
  | .pool l i => do
    let init : StateM := fun j => if j = 14 then 0x41530006 else if j = 15 then 2 else 0
    let msg : StateM := fun j => if j = 0 then l else if j = 1 then i else 0
    return firstTen (← block init msg)
  | .output role key salt => do
    let s ← serialState (joinInput key salt)
    return packed (← block s (fun j => if j = 0 then domain role else 0))

def tagCost : Tag → ℕ
  | .pool .. => 1
  | .output .. => 3

theorem eval_serial (x : Input20) : eval (serial x) = (nf x, 2) := rfl
theorem eval_account (key : Key) : eval (account key) = (owner key, 1) := rfl
theorem eval_digest (o : Opening) : eval (digest o) = (o.digest, 3) := rfl
theorem eval_derive (t : Tag) : eval (derive t) = (t.eval d1, tagCost t) := by
  cases t <;> rfl

variable {h : ℕ}

def resolve (x : Keys h) : Path h → Program Key
  | .deposit l i => derive (.pool l i)
  | .external s => pure s
  | .output p j b => do derive (.output b (x j) (← resolve x p))

def pathCost : Path h → ℕ
  | .deposit .. => 1
  | .external .. => 0
  | .output p .. => pathCost p + 3

theorem eval_resolve (x : Keys h) (p : Path h) :
    eval (resolve x p) = (p.salt d1 x, pathCost p) := by
  induction p with
  | deposit | external => rfl
  | output p j b ih =>
    erw [resolve, eval_bind, ih]
    rfl

#print axioms eval_bind
#print axioms eval_block
#print axioms eval_walk
#print axioms eval_table
#print axioms eval_serial
#print axioms eval_account
#print axioms eval_digest
#print axioms eval_derive
#print axioms eval_resolve
end V2Model.D1Route.RunsMeter
