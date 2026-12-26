import privd1.Bounds
import d1route.Chain

noncomputable section
namespace V2Model.PrivD1
open D1Route Redirect3 FG FG.Routed V2.Redirect2 V2.ZK3
open V2.Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k m : ℕ} {I V : Type}

/-- Distinguish an inactive recipient from a recipient with a zero salt. -/
structure Salts where
  input : Key
  change : Key
  recipient : Option Key

def derive (x : Keys h) (a : Note h) (transfer : Bool) : Salts :=
  let s := a.path.salt d1 x
  ⟨s, d1 false (x a.key) s, if transfer then some (d1 true (x a.key) s) else none⟩

variable (g : Game d1 I V h n r k) (W : D1Route.Wallet g)
  (x : Keys h) (hx : good g W x)

def cells (i : I) : Salts :=
  let w := (W.data x hx i).2.1.val
  ⟨Bridge.noteSalt w 28, Bridge.noteSalt w 492,
    if (g.wallet x i).data.transfer then some (Bridge.noteSalt w 444) else none⟩

def salts (i : I) := derive x (g.spend x i) (g.wallet x i).data.transfer

theorem fromTrace (i : I) : cells g W x hx i = salts g x i := by
  have air := Payment.Pin3.extractTrace (W.data x hx i).2.1.property
  obtain ⟨sk,s⟩ := joinInput_injective ((Bridge.openedWords air.1).symm.trans (W.link x hx i))
  obtain ⟨change,recipient⟩ := Bridge.derivedSalts air
  unfold cells salts derive
  dsimp only
  rw [change,sk,s]
  split
  · next on => rw [recipient on,sk,s]
  · rfl

/-- A recipient observing a transfer gets the same salt as in the trace. -/
theorem delivery (i : I) (enabled : g.recipient i = true) :
    (answer g x i).received =
      (cells g W x hx i).recipient.map (fun s => (s, g.plaintext x i)) := by
  rw [fromTrace]
  simp [answer,enabled,salts,derive]
  split <;> rfl

/-- This covers either choice of output, with any next spending account. -/
theorem nextInput (i j : I) (b : Bool)
    (hop : (g.spend x j).path = .output (g.spend x i).path (g.spend x i).key b)
    (enabled : b = true → (g.wallet x i).data.transfer = true) :
    some (cells g W x hx j).input =
      if b then (cells g W x hx i).recipient else some (cells g W x hx i).change := by
  rw [fromTrace, fromTrace]
  cases b
  · simp [salts,derive,hop,Path.salt]
  · simp [salts,derive,hop,Path.salt,enabled rfl]

/-- The public source contains four head words and six tail words. -/
def words (s : FG.Chain.Head × FG.Chain.Tail) : Key :=
  fun i => if h : i.val < 4 then s.1 ⟨i.val,h⟩ else s.2 ⟨i.val-4,by omega⟩

theorem words_pair (s : Key) : words (FG.Chain.pair s) = s := by
  funext i
  fin_cases i <;> rfl

/-- Construct the input path from an arbitrary D1ROUTE forest. Each
recursive call follows a strictly earlier spend, even on the same account. -/
def path (R : Routing m h) (i : Fin m) : Path h :=
  match _e : R.source i with
  | .inl s => .external (words s)
  | .inr j => .output (path R j) (R.ownerAt j) false
termination_by i.val
decreasing_by exact R.past i j _e

theorem publicRoot (R : Routing m h) (i : Fin m) (s : Key)
    (e : R.source i = .inl (FG.Chain.pair s)) :
    (path R i).salt d1 x = s := by
  rw [path, e]
  exact words_pair s

theorem changeHop (R : Routing m h) (i j : Fin m) (e : R.source i = .inr j) :
    R.ownerAt i = R.changeOwner j ∧ R.inVal i = R.chgVal j ∧
    (path R i).salt d1 x = d1 false (x (R.ownerAt j)) ((path R j).salt d1 x) := by
  refine ⟨R.ownerHop i j e,R.valueHop i j e,?_⟩
  rw [path, e]
  rfl

/-- Compare a chosen sequence of requests with a routed history. A deposit
path and its external representation can have different syntax. -/
structure Follows (R : Routing m h) (request : Fin m → I) : Prop where
  account : ∀ i, (g.spend x (request i)).key = R.ownerAt i
  amount : ∀ i, W.value x (request i) = R.inVal i
  root : ∀ i s, R.source i = .inl s →
    FG.Chain.pair ((g.spend x (request i)).path.salt d1 x) = s
  child : ∀ i j, R.source i = .inr j →
    (g.spend x (request i)).path =
      .output (g.spend x (request j)).path (R.ownerAt j) false

theorem routedInput (R : Routing m h) (request : Fin m → I)
    (f : Follows g W x R request) (i : Fin m) :
    (cells g W x hx (request i)).input = (path R i).salt d1 x := by
  rw [fromTrace]
  change (g.spend x (request i)).path.salt d1 x = _
  induction i using WellFounded.induction (measure (fun i : Fin m => i.val)).wf with
  | h i ih =>
    cases e : R.source i with
    | inl s => exact (publicRoot x R i _ (e.trans (congrArg Sum.inl (f.root i s e).symm))).symm
    | inr j =>
      rw [(changeHop x R i j e).2.2, f.child i j e, Path.salt, ih j (R.past i j e)]

theorem routedChange (R : Routing m h) (request : Fin m → I)
    (f : Follows g W x R request) (i j : Fin m) (e : R.source i = .inr j) :
    (cells g W x hx (request i)).input = (cells g W x hx (request j)).change ∧
    (g.spend x (request i)).key = R.changeOwner j ∧
    W.value x (request i) = R.chgVal j := by
  refine ⟨?_, (f.account i).trans (R.ownerHop i j e), (f.amount i).trans (R.valueHop i j e)⟩
  exact Option.some.inj (nextInput g W x hx (request j) (request i) false
    (by rw [f.account]; exact f.child i j e) (by simp))

#print axioms fromTrace
#print axioms delivery
#print axioms nextInput
#print axioms words_pair
#print axioms publicRoot
#print axioms changeHop
#print axioms routedInput
#print axioms routedChange
end V2Model.PrivD1
