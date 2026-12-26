import Identity13

noncomputable section
namespace V2.KeysProof.R13.Identity
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical

variable {p n q : ℕ} {V : Type}

/-- A public request can depend on every earlier reply, including repeated reads. -/
inductive Reader (p : Nat) (V : Type) : Nat → Type
  | finish (v : PMF V) : Reader p V 0
  | ask {k} (seed : B32) (counter : Fin 10) (cont : Row p → Reader p V k) : Reader p V (k+1)

abbrev Oracle (p : Nat) := B32 → Fin 10 → Row p

def Reader.eval (O : Oracle p) : {k : Nat} → Reader p V k → PMF V
  | _, .finish v => v
  | _, .ask s j f => Reader.eval O (f (O s j))

def Reader.path (O : Oracle p) : {k : Nat} → Reader p V k → Fin k → B32
  | _, .finish _ => Fin.elim0
  | _, .ask s j f => Fin.cons s (Reader.path O (f (O s j)))

/-- Private and public reads of a given seed and counter return the same row.
A repeated seed refers to a single chosen occurrence. -/
def table (base : Oracle p) (t : Tape p n) : Oracle p := fun s j =>
  if h : ∃ i, t.1 i = s then t.2 (Classical.choose h, j) else base s j

theorem privateRows (base : Oracle p) (t : Tape p n) (inj : Function.Injective t.1) :
    (fun z : Fin n × Fin 10 => table base t (t.1 z.1) z.2) = t.2 := by
  funext z
  have h : ∃ i, t.1 i = t.1 z.1 := ⟨z.1,rfl⟩
  rw [table, dite_eq_left h, inj (Classical.choose_spec h)]

theorem publicRows (base : Oracle p) (t : Tape p n) (r : Reader p V q)
    (avoid : ∀ i j, t.1 i ≠ Reader.path base r j) :
    Reader.eval (table base t) r = Reader.eval base r := by
  induction r with
  | finish => rfl
  | ask s j f ih =>
    have no : ¬∃ i, t.1 i = s := fun ⟨i,hi⟩ => avoid i 0 hi
    have miss : table base t s j = base s j := dite_eq_right no
    rw [Reader.eval, Reader.eval, miss]
    exact ih _ fun i k => by simpa [Reader.path] using avoid i k.succ

def execute (base : Oracle p) (r : Vector p n → Reader p V q)
    (short : PMF V) (t : Tape p n) : PMF V :=
  let ts : Tape p n := (t.1, fun z => table base t (t.1 z.1) z.2)
  if h : Sufficient ts then Reader.eval (table base t) (r (material ts h)) else short

/-- The exceptional evaluator may return any law on a short tape.
No correctness premise on the public continuation is needed. -/
theorem shared [NeZero p] (base : Oracle p) (r : Vector p n → Reader p V q) (short : PMF V) :
    Close ((uniformOfFintype (Tape p n)).bind (execute base r short))
      ((uniformOfFintype (Vector p n)).bind fun x => Reader.eval base (r x)) (loss p n q) := by
  apply generator (fun x => Reader.path base (r x))
  intro t h miss inj
  have eq : (t.1, fun z : Fin n × Fin 10 => table base t (t.1 z.1) z.2) = t :=
    Prod.ext rfl (privateRows base t inj)
  unfold execute
  rw [eq]
  simp only [dite_eq_left h]
  exact publicRows base t _ miss

#print axioms privateRows
#print axioms publicRows
#print axioms shared
end V2.KeysProof.R13.Identity
