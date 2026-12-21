import runsmeter.Search
import d1route.Budget

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h k n r : ℕ} {I V : Type}

/-- The reduction starts with materialised simulator and extractor outputs.
The flag records the wallet's sentinel decision. -/
structure Frame (h k : ℕ) where
  enabled : Bool
  keys : Keys h
  ledger : CampaignLedger
  wanted : List (Note h)
  recovered : Answers k
  extracted : Fin k → SpendEntry

structure Target where
  origin : NoteOrigin
  key : Key
  salt : Key

def prepare (x : Keys h) (b : Note h) : Program Target := do
  return ⟨b.origin, x b.key, ← resolve x b.path⟩

def resolved (x : Keys h) (b : Note h) : Target :=
  ⟨b.origin, x b.key, b.path.salt d1 x⟩

def pathWork (a : Frame h k) := (a.wanted.map fun b => pathCost b.path).sum

theorem eval_prepare (a : Frame h k) :
    eval (walk (prepare a.keys) a.wanted) = (a.wanted.map (resolved a.keys), pathWork a) := by
  apply eval_walk
  intro b
  rw [prepare, eval_bind, eval_resolve]
  rfl

def candidatesList (a : Frame h k) (bs : List Target) :=
  bs.map (fun b => joinInput b.key b.salt) ++ (List.finRange k).filterMap a.recovered

def spentList (a : Frame h k) : List Opening :=
  (List.finRange k).map fun i =>
    let e := a.extracted i
    ⟨e.wit.sk,e.wit.salt,e.wit.inputValue,e.pub.assetId⟩

def selected (L : CampaignLedger) (bs : List Target) : List Opening :=
  let rows := scan L
  bs.filterMap fun b =>
    (rows.find? fun c => decide (c.origin = b.origin)).map fun c =>
      ⟨b.key,b.salt,c.value,c.asset⟩

def saltStep (a : Frame h k) (_ : List Target) := recoverTags a.ledger
def nullStep (a : Frame h k) (bs : List Target) := nullSearch (candidatesList a bs)
def bindStep (a : Frame h k) (bs : List Target) :=
  bindSearch (spentList a) (selected a.ledger bs)

variable {α : Type}
abbrev Step (h k : ℕ) (α : Type) := Frame h k → List Target → Program (Option α)

/-- All three variants use the same eager setup. Refusal suppresses the
answer after tabulation, so the receipt includes even discarded work. -/
def execute (f : Step h k α) (a : Frame h k) : Program (Option α) := do
  let bs ← walk (prepare a.keys) a.wanted
  let out ← f a bs
  return if a.enabled then out else none

theorem eval_execute (f : Step h k α) (a : Frame h k) :
    let result := eval (f a (a.wanted.map (resolved a.keys)))
    eval (execute f a) =
      (if a.enabled then result.1 else none, pathWork a + result.2) := by
  simp only [execute, eval_bind, eval_prepare, eval_pure, Nat.add_zero]

/-- Run both tables on the same resolved targets in the routed budget. -/
def tables (a : Frame h k) (bs : List Target) := do
  let ns ← nullStep a bs
  let os ← bindStep a bs
  return (ns, os)

theorem tables_count (a : Frame h k) (bs : List Target) :
    (eval (tables a bs)).2 =
      2 * (candidatesList a bs).length + 3 * (k + (selected a.ledger bs).length) := by
  simp only [tables, eval_bind, nullStep, bindStep, eval_nullSearch, eval_bindSearch,
    spentList, List.length_map, List.length_finRange, eval_pure, Nat.add_zero]

theorem tables_le (a : Frame h k) (bs : List Target) :
    (eval (tables a bs)).2 ≤ 2 * (bs.length + k) + 3 * (k + bs.length) := by
  have h1 : (candidatesList a bs).length ≤ bs.length + k := by
    rw [candidatesList, List.length_append, List.length_map]
    have h2 := List.length_filterMap_le a.recovered (List.finRange k)
    rw [List.length_finRange] at h2
    omega
  have h2 : (selected a.ledger bs).length ≤ bs.length := List.length_filterMap_le _ _
  rw [tables_count]
  omega

variable (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g) (reg : Registry g W p)
local notation "R" => recovery g W
local notation "H" => history g W p reg
local notation "E" => spends g W
local notation "Z" => Sample h n r

/-- Specification of the input, independent of the three search results. -/
def frame (z : Z) : Frame h k :=
  ⟨decide (good g W z.1), z.1, ledger g W p z, targets g z.1 (view g R z),
    answers g R z, (E).extract z⟩

local notation "A" => frame g W p

theorem selected_eq (z : Z) :
    selected (A z).ledger ((A z).wanted.map (resolved (A z).keys)) = targetOpenings g R H z := by
  unfold selected targetOpenings
  rw [scan_eq, List.filterMap_map]
  apply List.filterMap_congr
  intro b _
  dsimp only [Function.comp_def]
  rw [List.find?_map, Option.map_map]
  rfl

theorem salt_exact (z : Z) :
    eval (execute saltStep (A z)) =
      (active g W (reduceSalt ∘ (H).ledger) z, pathWork (A z)) := by
  rw [eval_execute]
  simp only [saltStep, eval_recoverTags, active, Function.comp_apply, Nat.add_zero,
    frame, decide_eq_true_eq]
  rfl

theorem null_exact (z : Z) :
    eval (execute nullStep (A z)) =
      (active g W (collision ∘ inputs g R) z,
        pathWork (A z) + 2 * (inputs g R z).length) := by
  have eq : candidatesList (A z) ((A z).wanted.map (resolved (A z).keys)) = inputs g R z := by
    rw [candidatesList, List.map_map]
    rfl
  rw [eval_execute]
  simp only [nullStep, eval_nullSearch, eq, active, Function.comp_apply]
  simp only [frame, decide_eq_true_eq]

theorem bind_exact (z : Z) :
    eval (execute bindStep (A z)) =
      (active g W (findOpening g R H E) z,
        pathWork (A z) + 3 * (k + (targetOpenings g R H z).length)) := by
  have eq : spentList (A z) = spentOpenings g R E z := rfl
  have sel : selected (A z).ledger ((A z).wanted.map (resolved (A z).keys)) =
      targetOpenings g R H z := selected_eq g W p reg z
  rw [eval_execute]
  simp only [bindStep, eval_bindSearch, eq, sel, spentOpenings_length, active,
    findOpening]
  simp only [frame, decide_eq_true_eq]

#print axioms eval_prepare
#print axioms eval_execute
#print axioms tables_count
#print axioms tables_le
#print axioms selected_eq
#print axioms salt_exact
#print axioms null_exact
#print axioms bind_exact
end V2Model.D1Route.RunsMeter
