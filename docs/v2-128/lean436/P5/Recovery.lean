import P5.Book

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP
set_option autoImplicit false
variable {X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m

structure Absorption (X : Type) where
  pre : Log Bytes X
  path : List (Cell X)
  bytes : Bytes
  prev : Digest
  root : Digest
  answer : Answer X

def Absorption.key (a : Absorption X) (i : Test) (j : ℕ) : Key Bytes :=
  .ask i j a.bytes a.prev a.root

def Present (l : Log Bytes X) (a : Absorption X) (i : Test) (j : ℕ) :=
  parse a.bytes = a.key i j ∧ At l a.pre (a.key i j) a.answer ∧
  Linked l (a.key i j) a.path ∧ a.path.length < 246

abbrev PathData (X : Type) := Test → ℕ → Absorption X

variable (pick : Sampler (Game D Record.excluded) X) (reader : Reader D X) (calls : PathData X)

def snap (i : Test) (j : ℕ) :=
  reader (calls i j).pre (calls i j).path ((calls i j).key i j)

/-- Use the comparisons calculated at each of the sixteen different
round prefixes, including all 469 candidates in the semantic rounds. -/
def combine : Strategy S
  | .masked => fun _ => (⟨fun j _ =>
      ((snap D reader calls .masked j.val).auxiliary .masked : Rounds F).sent j 0,
    fun j v _ =>
      ((snap D reader calls .masked j.val).auxiliary .masked : Rounds F).truth j v 0⟩ : Rounds F)
  | .finalRounds => fun _ => (fun j _ =>
      ((snap D reader calls .finalRounds j.val).auxiliary .finalRounds :
        Sequence F G 6 1 2) j 0 : Sequence F G 6 1 2)
  | i => fun _ => (snap D reader calls i 0).auxiliary i

variable (l : Log Bytes X) (T : Messages M F G) (w : Coins D Record.excluded)

structure Decoded (pick : Sampler S X) (reader : Reader D X) (calls : PathData X)
    (l : Log Bytes X) (T : Messages M F G) (w : Coins D m) : Prop where
  block : ∀ i : Test, i ≠ .masked → i ≠ .finalRounds →
    Present l (calls i 0) i 0 ∧ pick i (calls i 0).answer.2 = some (w i) ∧
      Inputs D (snap D reader calls i 0) T w i
  semantic : ∀ j : Fin 10, Present l (calls .masked j.val) .masked j.val ∧
    ∃ y : Fin 10 → F, pick .masked (calls .masked j.val).answer.2 = some y ∧
      y j = (w .masked : Fin 10 → F) j
  last : ∀ j : Fin 6, Present l (calls .finalRounds j.val) .finalRounds j.val ∧
    ∃ y : Fin 6 → F, pick .finalRounds (calls .finalRounds j.val).answer.2 = some y ∧
      y j = (w .finalRounds : Fin 6 → F) j

variable (C : Codes D)

theorem reconstruct (ok : Clean (fun _ _ _ => False) l)
    (h : Decoded D pick reader calls l T w) :
    Restored D m pick (book D C reader) l w
      (register D m C (constant D T) (combine D reader calls)) := by
  have call (i : Test) (j : ℕ) (a : Present l (calls i j) i j)
      (y : (S i).coins) (hy : pick i (calls i j).answer.2 = some y) :
      Logged D m pick (book D C reader) l i j
        (pin D i (frozenMessage D C (snap D reader calls i j) i)) y := by
    obtain ⟨_,atCall,path,short⟩ := a
    refine ⟨_,_,_,_,_,atCall,hy,?_⟩
    unfold book snap Absorption.key
    have eq := parseChain ok atCall path _ short
    unfold Absorption.key at eq
    rw [eq]
  constructor
  · intro i hm hf
    obtain ⟨a,hy,hi⟩ := h.block i hm hf
    have eq : play S (combine D reader calls) i w =
        (snap D reader calls i 0).auxiliary i := by
      cases i <;> first | contradiction | rfl
    have same : ∀ v, pin D i v = v := by
      cases i <;> first | contradiction | exact fun _ => rfl
    have e := call i 0 a _ hy
    rw [same,freeze D C _ T w _ i hi eq] at e
    exact e
  · intro j
    obtain ⟨a,y,hy,eq⟩ := h.semantic j
    exact ⟨_,y,call _ _ a y hy,eq,rfl,fun _ => rfl⟩
  · intro j
    obtain ⟨a,y,hy,eq⟩ := h.last j
    exact ⟨_,y,call _ _ a y hy,eq,rfl⟩

variable (layout : Layout M F G Bytes)
def completed (u : Submission D Bytes X) := fill layout u.messages (complete layout u.roots)

def parsed (valid : Log Bytes X → Submission D Bytes X → Prop)
    (log : Log Bytes X) (u : Submission D Bytes X) :=
  valid log u ∧ ∃ b, Decoded D pick reader b log (completed D layout u) u.w

theorem restoration (valid : Log Bytes X → Submission D Bytes X → Prop)
    (algebra : ∀ log u b, valid log u → Paths D m u.w layout u.roots u.leaves log →
      Clean (fun _ _ _ => False) log → Decoded D pick reader b log (completed D layout u) u.w →
      RowLayout D u.A u.perm u.air ∧ ∃ bits perm, Tables D u.A m (completed D layout u) u.w
        (combine D reader b) bits perm) :
    Restoration D layout (parsed D pick reader layout valid) pick (book D C reader) C := by
  constructor
  rintro log u ⟨hv,b,hb⟩ hp ok
  obtain ⟨row,bits,perm,ht⟩ := algebra log u b hv hp ok hb
  exact ⟨row,constant D (completed D layout u),combine D reader b,bits,perm,
    (playback D _ _).symm,ht,reconstruct D pick reader b _ _ _ C ok hb⟩

#print axioms reconstruct
#print axioms restoration
end V2.Sound.RO.Exchange
