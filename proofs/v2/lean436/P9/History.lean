import P9.Packet
import P7.Reader

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def arity : Test → ℕ
  | .masked => 10
  | .finalRounds => 6
  | _ => 1

def label (i : Test) (k : ℕ) : Key Bytes → Bool
  | .ask j n _ _ _ => decide (j = i ∧ n = k)
  | _ => false

def prior (i : Test) (k : ℕ) (j : Test) (n : ℕ) :=
  j.ctorIdx < i.ctorIdx ∨ j = i ∧ n < k

variable {Q : ℕ} (t : Exchange.Trace) (b : Script Q)

/-- Compare positions of original hash requests. Repeated reads refer to
the same position. No grouped answers occur in this test. -/
def ordered :=
  ∀ i k, k < arity i → ∀ j n, n < arity j → prior i k j n →
    (b i k).path.find? (fun z => label j n (key t z)) = some (b j n).pos

def payload (j : Test) (x : Bytes) :=
  x.drop (if j.ctorIdx ≤ Test.ood.ctorIdx then 39 else 38)

def bodies : Body := fun j n =>
  if n < arity j then payload j (input t (b j n).pos) else []

variable {X : Type}
abbrev Archive (X : Type) := Test → ℕ → Option (Cell X)

def history (path : List (Cell X)) : Archive X :=
  fun j n => path.find? (fun c => label j n c.key)

def includeCurrent (pre : Log Bytes X) (path : List (Cell X)) (key : Key Bytes)
    (j : Test) (n : ℕ) : Option (Log Bytes X × Key Bytes) :=
  if label j n key then some (pre,key)
  else (history path j n).map fun c => (c.pre,c.key)

def bodyAt (pre : Log Bytes X) (path : List (Cell X)) (key : Key Bytes) : Body :=
  fun j n => if n < arity j then
    ((includeCurrent pre path key j n).map fun z => payload j (serial z.2)).getD []
    else []

variable (layout : Layout M F G Bytes)
def treeAt (pre : Log Bytes X) (path : List (Cell X)) (key : Key Bytes) (j : Test)
    (bs : List Bool) :=
  match includeCurrent pre path key j 0 with
  | some (l,.ask _ _ _ _ root) => read l root bs layout.zero
  | _ => layout.zero

variable (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (pick : Sampler (Game D Record.excluded) X)
def drawAt (path : List (Cell X)) (j : Test) (n : ℕ) : (S j).coins :=
  ((history path j n).bind fun c => pick j c.answer.2).getD (Classical.arbitrary _)

def previous (path : List (Cell X)) : Coins D Record.excluded
  | .masked => (fun k => (drawAt D pick path .masked k.val : Fin 10 → F) k : Fin 10 → F)
  | .finalRounds => (fun k => (drawAt D pick path .finalRounds k.val : Fin 6 → F) k : Fin 6 → F)
  | j => drawAt D pick path j 0

def inspect (pre : Log Bytes X) (path : List (Cell X)) (key : Key Bytes) : Packet D where
  body := bodyAt pre path key
  leaves := ⟨treeAt layout pre path key .copy ∘ layout.path,
    treeAt layout pre path key .theta ∘ layout.path,
    treeAt layout pre path key .fold₁ ∘ layout.foldedPath⟩
  w := previous D pick path

variable {u : User} {e : Fin orderF ≃ F} {l : Log Bytes (Raw (v2 e))}
variable (packing : Packing (v2 e) (Game D Record.excluded)) {t}
  (c : Claim D Q) (v : Lift e u Q t l)
local notation "sample" => grouped (v2 e) S packing
local notation "b₀" => c.script
local notation "a" => calls D c v
variable (i : Test) (k : ℕ)

def view := inspect layout D sample (a i k).pre (a i k).path ((a i k).key i k)

def whole : Packet D where
  body := bodies t b₀
  leaves := complete layout ⟨tree v (b₀ .copy 0),tree v (b₀ .theta 0),tree v (b₀ .fold₁ 0)⟩
  w := c.w

variable {D c i k packing} (hr : Read e D packing t c) (ho : ordered t c.script)
  (hk : k < arity i)

include hr in
theorem frame (j : Test) (n : ℕ) (hn : n < arity j) :
    framedAt e t (b₀ j n) j n := by
  by_cases hm : j = .masked
  · subst j; exact (hr.sem ⟨n,hn⟩).1
  by_cases hf : j = .finalRounds
  · subst j; exact (hr.last ⟨n,hn⟩).1
  have : arity j = 1 := by cases j <;> first | contradiction | rfl
  have : n = 0 := by omega
  subst n
  exact (hr.single j hm hf).1

include ho hk in
theorem foundEarlier (j : Test) (n : ℕ) (hn : n < arity j) (p : prior i k j n) :
    history (a i k).path j n = some (cellAt v (b₀ j n).pos) := by
  change ((b₀ i k).path.map (cellAt v)).find? _ = _
  rw [List.find?_map]
  exact congrArg (Option.map (cellAt v)) (ho i k hk j n hn p)

include hr ho hk in
theorem located (j : Test) (n : ℕ) (hn : n < arity j) (p : upto i k j n) :
    includeCurrent (a i k).pre (a i k).path ((a i k).key i k) j n =
      some ((a j n).pre,(a j n).key j n) := by
  unfold includeCurrent
  by_cases eq : i = j ∧ k = n
  · obtain ⟨rfl,rfl⟩ := eq
    simp only [Absorption.key,label,and_self,decide_true,if_true]
  have lt : prior i k j n := by
    rcases p with h | ⟨rfl,h⟩
    · exact .inl h
    · exact .inr ⟨rfl,lt_of_le_of_ne h (fun he => eq ⟨rfl,he.symm⟩)⟩
  rw [if_neg (by simpa only [Absorption.key,label,decide_eq_true_eq] using eq),
    foundEarlier v ho hk j n hn lt,Option.map_some]
  simp only [cellAt,(frame hr j n hn).2.1,calls,call,Absorption.key]

include hr ho hk in
theorem seen (j : Test) (h : j.ctorIdx ≤ i.ctorIdx) (bs : List Bool) :
    treeAt layout (a i k).pre (a i k).path ((a i k).key i k) j bs =
      (tree v (b₀ j 0)).value bs layout.zero := by
  have hp : upto i k j 0 := by
    rcases lt_or_eq_of_le h with lt | eq
    · exact .inl lt
    · have : j = i := by cases j <;> cases i <;> first | rfl | contradiction
      exact .inr ⟨this,Nat.zero_le _⟩
  rw [treeAt,located v hr ho hk j 0 (by cases j <;> decide) hp]
  rfl

#print axioms frame
#print axioms foundEarlier
#print axioms located
#print axioms seen
end V2.Sound.RO.Exchange.Strict.Sequential
