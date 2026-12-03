import Mathlib.Data.List.Basic

/-! Data-only partial tree, including sealed frontier nodes. The provider read
restriction below mentions no verifier or successful opening. -/
set_option autoImplicit false
namespace AspisRR.BlitzB2cW2

inductive PartialTree (D : Type) : Nat → Type
  | sealed {n : Nat} (digest : D) : PartialTree D n
  | leaf (digest : D) : PartialTree D 0
  | branch {n : Nat} (digest : D) (left right : PartialTree D n) : PartialTree D (n+1)

namespace PartialTree
variable {A D : Type}
def root : {n : Nat} → PartialTree D n → D
  | _, .sealed d => d
  | _, .leaf d => d
  | _, .branch d _ _ => d

def frontier : {n : Nat} → PartialTree D n → List D
  | _, .sealed d => [d]
  | _, .leaf _ => []
  | _, .branch _ l r => frontier l ++ frontier r

def nodes (node : D → D → A) : {n : Nat} → PartialTree D n → List A
  | _, .sealed _ => []
  | _, .leaf _ => []
  | _, .branch _ l r => node l.root r.root :: (nodes node l ++ nodes node r)

/-- Minimal read-set premise for ONE root: every auxiliary non-top node read
belongs to a node of the partial tree formed by its own opened paths. It asserts
neither validity, frontier secrecy, nor anything about a verifier's paths. -/
def ProviderNodeReadsOwnPaths (node : D → D → A) {n : Nat}
    (left right : PartialTree D n) (auxiliaryBelowRootReads : List A) : Prop :=
  ∀ a ∈ auxiliaryBelowRootReads, a ∈ nodes node left ++ nodes node right

/-- Provider construction evidence, separate from the read-set restriction.
Each expanded node is backed by a pair in the actual plain-oracle log. -/
def Recorded (node : D → D → A) (log : List (A × D)) :
    {n : Nat} → PartialTree D n → Prop
  | _, .sealed _ => True
  | _, .leaf _ => True
  | _, .branch d l r =>
      (node l.root r.root, d) ∈ log ∧ Recorded node log l ∧ Recorded node log r
end PartialTree

/-- A single verifier path, with explicit sibling values and branch choices. -/
inductive Opening (A D : Type) : Nat → Type
  | leaf (address : A) : Opening A D 0
  | left {n : Nat} (child : Opening A D n) (sibling : D) : Opening A D (n+1)
  | right {n : Nat} (sibling : D) (child : Opening A D n) : Opening A D (n+1)

namespace Opening
variable {A D : Type}
def digest (node : D → D → A) (H : A → D) : {n : Nat} → Opening A D n → D
  | _, .leaf a => H a
  | _, .left child sibling => H (node (digest node H child) sibling)
  | _, .right sibling child => H (node sibling (digest node H child))

def address (node : D → D → A) (H : A → D) : {n : Nat} → Opening A D n → A
  | _, .leaf a => a
  | _, .left child sibling => node (digest node H child) sibling
  | _, .right sibling child => node sibling (digest node H child)

def reads (node : D → D → A) (H : A → D) : {n : Nat} → Opening A D n → List A
  | _, .leaf a => [a]
  | _, .left child sibling => node (digest node H child) sibling :: reads node H child
  | _, .right sibling child => node sibling (digest node H child) :: reads node H child

/-- Positional containment, with no hash equality built into the predicate. -/
def Inside : {n : Nat} → Opening A D n → PartialTree D n → Prop
  | _, _, .sealed _ => False
  | _, .leaf _, .leaf _ => True
  | _, .left child _, .branch _ l _ => Inside child l
  | _, .right _ child, .branch _ _ r => Inside child r

theorem address_mem {n : Nat} (node : D → D → A) (H : A → D) (p : Opening A D n) :
    address node H p ∈ reads node H p := by
  cases p <;> exact List.mem_cons_self

theorem digest_eq {n : Nat} (node : D → D → A) (H : A → D) (p : Opening A D n) :
    digest node H p = H (address node H p) := by cases p <;> rfl

/-- First approach: structural descent. A recorded opening under a partial tree
must reach an opened leaf, unless it hits an sealed frontier digest. -/
theorem inside_of_no_frontier {n : Nat} (node : D → D → A) (H : A → D)
    (log : List (A × D))
    (consistent : ∀ av ∈ log, av.2 = H av.1)
    (binding : ∀ a b, (a, H a) ∈ log → (b, H b) ∈ log → H a = H b → a = b)
    (node_inj : ∀ a b c d, node a b = node c d → a = c ∧ b = d)
    (tree : PartialTree D n) (p : Opening A D n)
    (built : tree.Recorded node log)
    (logged : ∀ a ∈ reads node H p, (a, H a) ∈ log)
    (noFrontier : ∀ a ∈ reads node H p, H a ∉ tree.frontier)
    (root : digest node H p = tree.root) : Inside p tree := by
  induction tree with
  | sealed d =>
    have impossible := noFrontier _ (address_mem node H p)
    exact False.elim (impossible (by simpa only [← digest_eq node H p, root, PartialTree.root, PartialTree.frontier] using
      (List.mem_singleton_self d)))
  | leaf d => cases p; trivial
  | branch d l r il ir =>
    have stored : H (node l.root r.root) = d := (consistent _ built.1).symm
    have storedRead : (node l.root r.root, H (node l.root r.root)) ∈ log := by
      rw [stored]; exact built.1
    cases p with
    | left child sibling =>
      have eq := binding (node (digest node H child) sibling) (node l.root r.root)
        (logged _ List.mem_cons_self) storedRead (root.trans stored.symm)
      have children := node_inj _ _ _ _ eq
      exact il child built.2.1
        (fun a ha => logged a (List.mem_cons_of_mem _ ha))
        (fun a ha hm => noFrontier a (List.mem_cons_of_mem _ ha) (List.mem_append_left _ hm))
        children.1
    | right sibling child =>
      have eq := binding (node sibling (digest node H child)) (node l.root r.root)
        (logged _ List.mem_cons_self) storedRead (root.trans stored.symm)
      have children := node_inj _ _ _ _ eq
      exact ir child built.2.2
        (fun a ha => logged a (List.mem_cons_of_mem _ ha))
        (fun a ha hm => noFrontier a (List.mem_cons_of_mem _ ha) (List.mem_append_right _ hm))
        children.2

/-- Complete below-root read-set premise, including leaves. The list `own`
contains only the provider's own opened paths below this root. -/
def ProviderReadsOwnPaths {n : Nat} (node : D → D → A) (H : A → D)
    (own : List (Opening A D n)) (auxiliaryBelowRootReads : List A) : Prop :=
  ∀ a ∈ auxiliaryBelowRootReads, ∃ p ∈ own, a ∈ reads node H p

def position : {n : Nat} → Opening A D n → Nat
  | _, .leaf _ => 0
  | _, .left child _ => position child
  | n+1, .right _ child => 2^n + position child

def positions : {n : Nat} → PartialTree D n → List Nat
  | _, .sealed _ => []
  | _, .leaf _ => [0]
  | n+1, .branch _ l r => positions l ++ (positions r).map (fun j => 2^n+j)

theorem inside_position {n : Nat} (p : Opening A D n) (tree : PartialTree D n)
    (inside : Inside p tree) : position p ∈ positions tree := by
  induction tree with
  | sealed _ => cases p <;> exact False.elim inside
  | leaf _ => cases p; exact List.mem_singleton_self _
  | branch _ l r il ir =>
    cases p with
    | left child sibling => exact List.mem_append_left _ (il child inside)
    | right sibling child =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ir child inside, rfl⟩)

/-- Read containment alone gives no preimage protection. This tiny countermodel
pinpoints why frontier coverage must be a separate construction obligation. -/
theorem read_set_alone_insufficient :
    ProviderReadsOwnPaths (fun (_ _ : Unit) => ()) (fun (_ : Unit) => ())
      ([] : List (Opening Unit Unit 0)) [] ∧
    digest (fun (_ _ : Unit) => ()) (fun (_ : Unit) => ()) (.leaf ()) =
      (PartialTree.sealed (n := 0) ()).root ∧
    ¬ Inside (.leaf ()) (PartialTree.sealed (n := 0) ()) := by
  refine ⟨?_, rfl, fun h => h⟩
  intro a ha
  cases ha

#check @inside_position
#print axioms inside_position
#check @read_set_alone_insufficient
#print axioms read_set_alone_insufficient
#print ProviderReadsOwnPaths
#check @inside_of_no_frontier
#print axioms inside_of_no_frontier
#check @address_mem
#print axioms address_mem
#check @digest_eq
#print axioms digest_eq
end Opening
end AspisRR.BlitzB2cW2
