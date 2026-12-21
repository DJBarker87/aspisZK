import runsmeter.Receipts

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open FG.Capacity FG.Chain FG.Routed
variable {h k n Q D T : ℕ} {α O : Type}

/-- If the search returns no pair the final test issues no queries. -/
def verify (test : α → Program Prop) : Option α → Program Prop
  | none => pure False
  | some a => test a

def complete (f : Step h k α) (test : α → Program Prop) (a : Frame h k) :=
  execute f a >>= verify test

theorem check_total (f : Step h k α) (test : α → Program Prop) (win : α → Prop)
    (c : ℕ) (checked : ∀ a, (eval (test a)).1 = win a ∧ (eval (test a)).2 ≤ c)
    (a : Record h k) :
    let res := eval (complete f test a.data)
    (res.1 ↔ ∃ pair, (finish f a).1 = some pair ∧ win pair) ∧
    a.total + res.2 ≤ checkedTotal (finish f a).2 c := by
  have eq : checkedTotal (finish f a).2 c = a.total + (eval (execute f a.data)).2 + c := by
    rw [checkedTotal, finish_total]
    exact congrArg (_ + ·) (price_calls (k := k) c)
  dsimp only
  rw [eq, complete, eval_bind]
  simp only [finish]
  cases (eval (execute f a.data)).1 with
  | none => simp [verify, eval_pure]
  | some b =>
    simp only [verify, (checked b).1, Option.some.injEq, exists_eq_left']
    have := (checked b).2
    exact ⟨trivial, by omega⟩

theorem salt_total (a : Record h k) :
    let res := eval (complete saltStep testSalt a.data)
    (res.1 ↔ ∃ pair, (finish saltStep a).1 = some pair ∧ SaltFamilyCR_24 d1 pair) ∧
    a.total + res.2 ≤ checkedTotal (finish saltStep a).2 6 :=
  check_total saltStep testSalt _ 6 (fun p => by
    rw [(eval_testSalt p).1]
    exact ⟨rfl, (eval_testSalt p).2⟩) a

theorem null_total (a : Record h k) :
    let res := eval (complete nullStep testNull a.data)
    (res.1 ↔ ∃ pair, (finish nullStep a).1 = some pair ∧ NullifierHashCR_24 pair) ∧
    a.total + res.2 ≤ checkedTotal (finish nullStep a).2 4 :=
  check_total nullStep testNull _ 4 (fun p => by rw [eval_testNull]; exact ⟨rfl,le_rfl⟩) a

theorem bind_total (a : Record h k) :
    let res := eval (complete bindStep testBind a.data)
    (res.1 ↔ ∃ pair, (finish bindStep a).1 = some pair ∧ Opening.collide pair) ∧
    a.total + res.2 ≤ checkedTotal (finish bindStep a).2 6 :=
  check_total bindStep testBind _ 6 (fun p => by rw [eval_testBind]; exact ⟨rfl,le_rfl⟩) a

def both (a : Frame h k) := do
  let bs ← walk (prepare a.keys) a.wanted
  tables a bs

def searches (a : Frame h k) :=
  calls k (eval (tables a (eval (walk (prepare a.keys) a.wanted)).1)).2

theorem both_log (a : Frame h k) :
    calls k (eval (both a)).2 = calls k (pathWork a) ++ searches a := by
  simp only [both, eval_bind, eval_prepare, split_calls, searches]

theorem search_le {a : Record h k} (l : Limits n Q D T a) :
    Work.charge (searches a.data) ≤ 2 * (T + k) + 3 * (k + T) := by
  rw [searches, price_calls, eval_prepare]
  have le := tables_le a.data (a.data.wanted.map (resolved a.data.keys))
  rw [List.length_map] at le
  have := l.targets
  exact le.trans (by omega)

/-- The reader has a separate public log and private rows. Only the
additional caller work beyond those rows enters the four phase logs. -/
def routedBudget {m : ℕ} (c : Reader m h O)
    (front : PubView m h → Oracle → Front h k)
    (size : ∀ v π, Limits n Q D T (start (front v π)))
    (publicPaid : ∀ v π, (c.log (c.play v π)).length +
      Work.charge (start (front v π)).caller + (h + 5 * m) ≤ Q)
    (regime : Q + auxCeiling n h k D T < 2 ^ 128) :
    Budget c (Q + auxCeiling n h k D T) k :=
  BudgetModel.derivedBudget c
    (fun v π => (start (front v π)).caller)
    (fun v π => (start (front v π)).sim)
    (fun v π => setupCalls (start (front v π)))
    (fun v π => searches (start (front v π)).data)
    (fun v π => (start (front v π)).batch)
    publicPaid (fun v π => (size v π).sim) (fun v π => setup_le (size v π))
    (fun v π => search_le (size v π)) (fun v π => (size v π).batch) regime

theorem routed_total {m : ℕ} (c : Reader m h O)
    (front : PubView m h → Oracle → Front h k)
    (size : ∀ v π, Limits n Q D T (start (front v π)))
    (publicPaid : ∀ v π, (c.log (c.play v π)).length +
      Work.charge (start (front v π)).caller + (h + 5 * m) ≤ Q)
    (regime : Q + auxCeiling n h k D T < 2 ^ 128) (v : PubView m h) (π : Oracle) :
    let a := start (front v π)
    ((routedBudget c front size publicPaid regime).extra v π).total =
      a.total + (eval (both a.data)).2 := by
  have e := congrArg Work.charge (both_log (start (front v π)).data)
  rw [price_calls, charge_append, price_calls] at e
  simp only [routedBudget, BudgetModel.derivedBudget, Work.Receipt.total, Record.total,
    setupCalls, charge_append, price_calls, e]
  omega

#print axioms check_total
#print axioms salt_total
#print axioms null_total
#print axioms bind_total
#print axioms both_log
#print axioms search_le
#print axioms routedBudget
#print axioms routed_total
end V2Model.D1Route.RunsMeter
