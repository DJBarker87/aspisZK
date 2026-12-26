import extract9.Preimage

noncomputable section
namespace V2Model.Extract10
open V2Model.FG V2Model.Redirect3 V2.Redirect V2.Redirect2 V2.Cost
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The distinguished coordinate is the owner digest. A side coordinate
selects a serial (none), change (some false) or recipient (some true). -/
abbrev Side := Key × Option Bool
abbrev Table := Side → Key
abbrev Port := Key × Table

def family (x : Key) : Port :=
  (owner x, fun (s,b) => match b with
    | none => nf (joinInput x s)
    | some r => d1 r x s)

variable {h k : ℕ}

def ports (p : Extract9.Interface h) : Fin h → Port :=
  fun j => (p.pk j, fun (s,b) => match b with
    | none => p.serial j s
    | some r => p.output j s r)

theorem expose_eq (x : Keys h) : ports (Extract9.expose x) = family ∘ x := rfl

abbrev Reg := Fin (2^128)
abbrev Mem := Reg → Key

/-- Fixed instructions with indirect reads, writes and account selection.
Every literal, address and wire has bounded width. -/
inductive Op
  | lit (v : Key)
  | add (a b : Reg)
  | mul (a b : Reg)
  | move (a : Reg) (i : Fin 10)
  | mux (a b c : Reg)
  | load (a : Reg)
  | hash (a : Reg)
  | pk (a : Reg)
  | query (a salt : Reg) (role : Option Bool)

def addr (x : Key) : Reg :=
  ⟨((List.finRange 5).foldl (fun v i => 2^31*v + (x i.castSucc.castSucc.castSucc.castSucc.castSucc).val)
    0) % 2^128, Nat.mod_lt _ (by decide)⟩

def Op.eval (p : Fin h → Port) (s : Mem) : Op → Key
  | .lit v => v
  | .add a b => s a + s b
  | .mul a b => s a * s b
  | .move a i => fun _ => s a i
  | .mux a b c => if s a = 0 then s b else s c
  | .load a => s (addr (s a))
  | .hash a => owner (s a)
  | .pk a => if e : (addr (s a)).val < h then (p ⟨_,e⟩).1 else 0
  | .query a b r => if e : (addr (s a)).val < h then (p ⟨_,e⟩).2 (s b,r) else 0

def Op.side : Op → ℕ
  | .query .. => 1
  | _ => 0

def Op.perms : Op → ℕ
  | .query _ _ none => 2
  | .query _ _ (some _) => 3
  | .pk _ | .hash _ => 1
  | _ => 0

structure Step where
  dst : Reg
  indirect : Bool
  op : Op

/-- Charge the instruction fetch, operands, address arithmetic, comparisons,
store and table routing at a fixed 128 units. Reserve at most one 312-bit
trie lookup and insertion plus ten fresh field words per private tape read. -/
def Step.cost (a : Step) : OpCost :=
  { memRead := 128 + a.op.perms, trieStep := 1024 * a.op.side }

def run (p : Fin h → Port) : List Step → Mem → CostM Mem
  | [], s => pure s
  | a :: l, s => do
    CostM.tick a.cost
    let dst := if a.indirect then addr (s a.dst) else a.dst
    run p l (Function.update s dst (a.op.eval p s))

def bill (l : List Step) := (l.map fun a => a.cost.total).sum
def calls (l : List Step) := (l.map fun a => a.op.side).sum

theorem charged (p : Fin h → Port) (l : List Step) (s : Mem) :
    (run p l s).cost.total = bill l := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    simp only [run,CostM.bind_cost,OpCost.total_add,CostM.tick,ih]
    rfl

theorem paidCalls (l : List Step) :
    1024 * calls l + (l.map fun a => a.op.perms).sum + 128*l.length = bill l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [calls,bill,List.map_cons,List.sum_cons,List.length_cons,Step.cost,OpCost.total] at *
    omega

structure Code (k : ℕ) where
  body : List Step
  out : Fin k → Reg

def read (c : Code k) (p : Fin h → Port) (i : Fin k) : Key :=
  (run p c.body (fun _ => 0)).val (c.out i)

/-- A bounded readout instruction for a vector of candidate registers.
Choose the first matching key, with zero as an ordinary fallback. -/
def pick (y : Key) (l : List Key) : Key :=
  (l.find? (fun v => decide (owner v = y))).getD 0

theorem pick_hit (y : Key) (l : List Key) (a : Key) (mem : a ∈ l) (eq : owner a = y) :
    owner (pick y l) = y := by
  induction l with
  | nil => simp at mem
  | cons b l ih =>
    by_cases e : owner b = y
    · simp [pick,e]
    · simp only [List.mem_cons] at mem
      have ha := mem.resolve_left (fun h => e (h ▸ eq))
      simpa [pick,e] using ih ha

/-- A single external oracle. The other slots contain explicit public
constants. No instruction can read the external key. -/
structure Machine where
  count : ℕ
  size : ℕ
  code : Code size
  slot : Fin count
  publicKeys : Keys count

def Machine.output (a : Machine) (u : Port) : Key :=
  let p := Function.update (family ∘ a.publicKeys) a.slot u
  pick u.1 ((List.finRange a.size).map (read a.code p))

/-- Include the public constants, target query, all output addresses,
candidate reads, owner checks and the final comparison. -/
def overhead (h k : ℕ) := 16*h + 64*k + 64
def Machine.work (a : Machine) := bill a.code.body + overhead a.count a.size

def embed (c : Code k) (x : Keys h) (j : Fin h) : Machine := ⟨h,k,c,j,x⟩

theorem simulate (c : Code k) (x : Keys h) (j : Fin h) (v : Key) :
    (embed c x j).output (family v) =
      pick (owner v) ((List.finRange k).map (read c (family ∘ Function.update x j v))) := by
  have e : Function.update (family ∘ x) j (family v) = family ∘ Function.update x j v := by
    funext i
    by_cases a : i = j <;> simp [a]
  unfold Machine.output embed
  dsimp only
  rw [e]
  rfl

#print axioms expose_eq
#print axioms charged
#print axioms paidCalls
#print axioms pick_hit
#print axioms simulate
end V2Model.Extract10
