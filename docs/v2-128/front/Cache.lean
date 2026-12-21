import runsmeter.Tables

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}

/-- The cache is local to one vector of keys. Use the entire path as the key,
including the spender index and the role at every edge. -/
structure Cache (h : ℕ) where
  keys : Finset (Path h)
  read : Path h → Key

def empty : Cache h := ⟨∅, fun _ => zeroDigest24⟩

def Correct (x : Keys h) (c : Cache h) :=
  ∀ p ∈ c.keys, c.read p = p.salt d1 x

def weight : Path h → ℕ
  | .deposit .. => 1
  | .output .. => 3
  | .external .. => 0

def work (s : Finset (Path h)) := ∑ p ∈ s, weight p

def nodes : Path h → Finset (Path h)
  | .output p j b => insert (.output p j b) (nodes p)
  | .deposit l i => {.deposit l i}
  | .external s => {.external s}

def forest (ps : List (Path h)) := ps.toFinset.biUnion nodes

def save (c : Cache h) (p : Path h) (f : Program Key) : Program (Cache h) :=
  if p ∈ c.keys then pure c else do
    let a ← f
    return ⟨insert p c.keys, Function.update c.read p a⟩

def fill (x : Keys h) (c : Cache h) : Path h → Program (Cache h)
  | .deposit l i => save c (.deposit l i) (derive (.pool l i))
  | .external s => save c (.external s) (pure s)
  | .output p j b => do
    let t ← fill x c p
    save t (.output p j b) (derive (.output b (x j) (t.read p)))

def populate (x : Keys h) (c : Cache h) : List (Path h) → Program (Cache h)
  | [] => pure c
  | p :: ps => do populate x (← fill x c p) ps

variable (x : Keys h) (c : Cache h)

def Built (s : Finset (Path h)) (a : Cache h × ℕ) :=
  Correct x a.1 ∧ a.1.keys = s ∧ work c.keys + a.2 = work s

theorem save_spec (ok : Correct x c) (p : Path h) (f : Program Key)
    (spec : eval f = (p.salt d1 x, weight p)) :
    Built x c (insert p c.keys) (eval (save c p f)) := by
  unfold save
  split
  · rename_i hit
    rw [eval_pure, Finset.insert_eq_of_mem hit]
    exact ⟨ok,rfl,rfl⟩
  · rename_i miss
    rw [eval_bind, spec, eval_pure]
    refine ⟨?_,rfl,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Function.update_self ..
      · have ne : q ≠ p := by rintro rfl; contradiction
        exact (Function.update_of_ne ne _ _).trans (ok _ hq)
    · simp only [work, Finset.sum_insert miss, Nat.zero_add, Nat.add_comm]

theorem fill_spec (ok : Correct x c) (p : Path h) :
    Built x c (nodes p ∪ c.keys) (eval (fill x c p)) := by
  induction p with
  | deposit l i =>
    rw [fill, nodes, Finset.singleton_union]
    exact save_spec x c ok _ _ rfl
  | external s =>
    rw [fill, nodes, Finset.singleton_union]
    exact save_spec x c ok _ _ rfl
  | output p j b ih =>
    obtain ⟨valid,keys,paid⟩ := ih
    have mem : p ∈ (eval (fill x c p)).1.keys := by
      rw [keys]
      apply Finset.mem_union_left
      cases p <;> simp [nodes]
    have step := save_spec x _ valid (.output p j b)
      (derive (.output b (x j) ((eval (fill x c p)).1.read p))) (by
        rw [valid p mem]; rfl)
    rw [fill, eval_bind, nodes, Finset.insert_union, ← keys]
    exact ⟨step.1,step.2.1,by rw [← Nat.add_assoc,paid,← keys]; exact step.2.2⟩

theorem populate_spec (ok : Correct x c) (ps : List (Path h)) :
    Built x c (forest ps ∪ c.keys) (eval (populate x c ps)) := by
  induction ps generalizing c with
  | nil =>
    simp [forest]
    exact ⟨ok,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨valid,keys,paid⟩ := fill_spec x c ok p
    have step := ih _ valid
    have eq : forest (p :: ps) = nodes p ∪ forest ps := by
      simp [forest]
    rw [populate, eval_bind, eq, Finset.union_comm (nodes p), Finset.union_assoc, ← keys]
    exact ⟨step.1,step.2.1,by rw [← Nat.add_assoc,paid,← keys]; exact step.2.2⟩

theorem build (ps : List (Path h)) :
    let a := eval (populate x empty ps)
    Correct x a.1 ∧ a.1.keys = forest ps ∧ a.2 = work (forest ps) := by
  have spec := populate_spec x empty (by simp [Correct,empty]) ps
  simpa only [Built, empty, work, Finset.union_empty, Finset.sum_empty, Nat.zero_add] using spec

theorem root_mem {p : Path h} {ps : List (Path h)} (hp : p ∈ ps) : p ∈ forest ps := by
  exact Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr hp,by cases p <;> simp [nodes]⟩

theorem twice (ps : List (Path h)) : work (forest (ps ++ ps)) = work (forest ps) := by
  simp [forest]

#print axioms fill_spec
#print axioms populate_spec
#print axioms build
#print axioms twice
end V2Model.D1Route.Concrete
