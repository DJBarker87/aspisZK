import P4.Merkle
import Sound.Decision

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO
open IOP

variable {B E K P X : Type} [Field B] [Field E] [Field K]

structure Layout (B E K P : Type) where
  zero : P
  c1 : P → Lane → (Fin 27 → B) × E
  c2 : P → Lane → Fin 2 → E
  fold : P → Lane → K
  path : Line₁ → List Bool
  height : ∀ i, (path i).length = 21
  distinct : Function.Injective path
  foldedPath : Line₂ → List Bool
  foldedHeight : ∀ i, (foldedPath i).length = 21
  foldedDistinct : Function.Injective foldedPath

structure Root (P X : Type) where
  pre : Log P X
  state : Digest
  digest : Digest
  payload : P
  answer : Answer X

def Root.absorbed (r : Root P X) (l : Log P X) (i : Test) :=
  At l r.pre (.ask i 0 r.payload r.state r.digest) r.answer

def Root.value (r : Root P X) (bs : List Bool) (zero : P) :=
  read r.pre r.digest bs zero

theorem Root.correct {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (r : Root P X) {i : Test} (h : r.absorbed l i)
    {bs : List Bool} {v : P} (op : Opens l r.digest bs v) (zero : P) :
    r.value bs zero = v :=
  authenticated ok h (by simp [refs]) op zero

structure Leaves (P : Type) where
  first : Line₁ → P
  second : Line₁ → P
  folded : Line₂ → P

structure Roots (P X : Type) where
  first : Root P X
  second : Root P X
  folded : Root P X

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (w : Coins D m) (layout : Layout B E K P)
  (T : Messages B E K) (roots : Roots P X) (leaves : Leaves P)

def fill : Messages B E K := { T with
  base := fun i => (layout.c1 (leaves.first i.1) i.2).1
  mask := fun i => (layout.c1 (leaves.first i.1) i.2).2
  helpers := fun i => layout.c2 (leaves.second i.1) i.2
  V := fun i => layout.fold (leaves.folded i.1) i.2 }

def complete : Leaves P where
  first i := roots.first.value (layout.path i) layout.zero
  second i := roots.second.value (layout.path i) layout.zero
  folded i := roots.folded.value (layout.foldedPath i) layout.zero

structure Paths (l : Log P X) : Prop where
  first : roots.first.absorbed l .copy
  second : roots.second.absorbed l .theta
  folded : roots.folded.absorbed l .fold₁
  paths : ∀ j : Fin 21, let i := index D m w j
    Opens l roots.first.digest (layout.path i) (leaves.first i) ∧
    Opens l roots.second.digest (layout.path i) (leaves.second i) ∧
    Opens l roots.folded.digest (layout.foldedPath i.1) (leaves.folded i.1)

/-- Only the two sampled residuals use the authenticated symbols. -/
theorem replace {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : Paths D m w layout roots leaves l)
    (acc : Accept D A m (fill layout T leaves) w) :
    Accept D A m (fill layout T (complete layout roots)) w := by
  let all := complete layout roots
  have same (j : Fin 21) :
      let i := index D m w j
      all.first i = leaves.first i ∧ all.second i = leaves.second i ∧
      all.folded i.1 = leaves.folded i.1 := by
    obtain ⟨a,b,c⟩ := auth.paths j
    exact ⟨Root.correct ok _ auth.first a _, Root.correct ok _ auth.second b _,
      Root.correct ok _ auth.folded c _⟩
  have eq (j : Fin 21) :
      let i := index D m w j
      left D m (fill layout T all) w i = left D m (fill layout T leaves) w i ∧
      rightValue D m (fill layout T all) w i = rightValue D m (fill layout T leaves) w i := by
    obtain ⟨ha,hb,hc⟩ := same j
    dsimp only
    simp only [left,U,mix,channels,Bword,word,fill,rightValue,Vchan,ha,hb,hc,and_self]
  have lEq : residual D m w (left D m (fill layout T all) w) =
      residual D m w (left D m (fill layout T leaves) w) :=
    congrArg (Polynomial.ofFn 21) (funext fun j => (eq j).1)
  have rEq : queryClaim D m (fill layout T all) w =
      queryClaim D m (fill layout T leaves) w := by
    unfold queryClaim residual
    rw [show (fun j => rightValue D m (fill layout T all) w (index D m w j)) =
      (fun j => rightValue D m (fill layout T leaves) w (index D m w j)) from
        funext fun j => (eq j).2]
  refine ⟨acc.semantic,acc.distinct,acc.first,acc.second,?_,?_⟩
  · rw [show complete layout roots = all from rfl,lEq]
    exact acc.check
  · rw [show complete layout roots = all from rfl,lastClaim,rEq]
    exact acc.final

#print axioms Root.correct
#print axioms replace
end V2.Sound.RO
