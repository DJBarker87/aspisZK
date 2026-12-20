import E2EHarvestPairs
import AspisV8R19.OracleProgramOps

/-! Persistent cache for lane roots. Only the path from the inserted leaf
to the root is recomputed. The specification tree is never an oracle input. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev State := Fin 16 → M31
abbrev Prog (A : Type) := Program State State A
abbrev Pair := DigestM31 × DigestM31
attribute [local irreducible] R0P.poseidonPermutation

inductive Tree where
  | tip (value : DigestM31)
  | fork (value : DigestM31) (left right : Tree)

def root : Tree → DigestM31
  | .tip v | .fork v _ _ => v

def combine (l r : Tree) : Tree := .fork (nodeCompress (root l) (root r)) l r

def spec : Nat → Nat → List DigestM31 → Tree
  | 0, s, xs => .tip (xs.getD s emptyLeaf)
  | d+1, s, xs => combine (spec d s xs) (spec d (s+2^d) xs)

theorem root_spec (d s : Nat) (xs : List DigestM31) :
    root (spec d s xs) = subtreeAt nodeCompress emptyLeaf d s xs := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [spec, subtreeAt]
    change nodeCompress (root _) (root _) = _
    rw [ih, ih]

theorem stable (d s : Nat) (xs : List DigestM31) (x : DigestM31)
    (out : s+2^d ≤ xs.length ∨ xs.length < s) :
    spec d s (xs ++ [x]) = spec d s xs := by
  induction d generalizing s with
  | zero =>
    change Tree.tip (subtreeAt nodeCompress emptyLeaf 0 s (xs ++ [x])) =
      Tree.tip (subtreeAt nodeCompress emptyLeaf 0 s xs)
    rcases out with h | h
    · rw [subtreeAt_append_of_le _ _ _ _ _ _ h]
    · rw [subtreeAt_append_of_gt _ _ _ _ _ _ h, subtreeAt_ge_len _ _ _ _ _ (by omega)]
  | succ d ih =>
    rw [pow_succ] at out
    have hp : 0 < 2^d := by positivity
    simp only [spec, ih s (by omega), ih (s+2^d) (by omega)]

def block (left right : DigestM31) : State := fun l =>
  if h : l.val < 8 then left ⟨l.val, h⟩
  else if l.val = 15 then right 7 - (1051521018 : M31)
  else right ⟨l.val - 8, by omega⟩

def join (l r : Tree) : Prog Tree :=
  .ask (block (root l) (root r)) fun ans => .done (.fork (digestOf ans) l r)

theorem join_spec (l r : Tree) :
    (eval R0P.poseidonPermutation (join l r)).2 = combine l r := rfl

theorem join_count (f : State → State) (l r : Tree) :
    (eval f (join l r)).1.length = 1 := rfl

attribute [local irreducible] join

def insert (n : Nat) (x : DigestM31) : Nat → Nat → Tree → Prog Tree
  | 0, _, _ => .done (.tip x)
  | d+1, s, .fork _ l r =>
    if n < s+2^d then bind (insert n x d s l) fun child => join child r
    else bind (insert n x d (s+2^d) r) fun child => join l child
  | _+1, _, .tip y => .done (.tip y)

theorem insert_cost (f : State → State) (n : Nat) (x : DigestM31) (d s : Nat) (t : Tree) :
    (eval f (insert n x d s t)).1.length ≤ d := by
  induction d generalizing s t with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    cases t with
    | tip => exact Nat.zero_le _
    | fork v l r =>
      rw [insert]
      split <;> rw [eval_bind] <;> simp only [List.length_append, join_count] <;>
        exact Nat.add_le_add_right (ih _ _) 1

theorem insert_spec (xs : List DigestM31) (x : DigestM31) (d s : Nat)
    (lo : s ≤ xs.length) (hi : xs.length < s + 2^d) :
    (eval R0P.poseidonPermutation (insert xs.length x d s (spec d s xs))).2 =
      spec d s (xs ++ [x]) := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at hi
    have eq : s = xs.length := by omega
    subst s
    exact congrArg Tree.tip (subtreeAt_append_at_len nodeCompress emptyLeaf xs x).symm
  | succ d ih =>
    rw [pow_succ] at hi
    simp only [spec, combine, insert]
    split
    next h =>
      rw [eval_bind]
      dsimp only
      rw [join_spec, ih s lo h, stable d (s+2^d) xs x (Or.inr h)]
      rfl
    next h =>
      rw [eval_bind]
      dsimp only
      rw [join_spec, ih (s+2^d) (by omega) (by omega), stable d s xs x (Or.inl (by omega))]
      rfl

def start : Nat → Prog Tree
  | 0 => .ask (block zeroDigest zeroDigest) fun ans => .done (.tip (digestOf ans))
  | d+1 => bind (start d) fun t => join t t

theorem start_cost (f : State → State) (d : Nat) :
    (eval f (start d)).1.length = d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [start, eval_bind]
    simp only [List.length_append, join_count, ih]

theorem start_spec (d s : Nat) :
    (eval R0P.poseidonPermutation (start d)).2 = spec d s [] := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [start, eval_bind, spec]
    dsimp only
    rw [join_spec, ← ih s, ← ih (s+2^d)]

/-- A digest pair has a recorded evaluation in a concrete transcript. -/
abbrev Log := List (State × State)
def Seen (log : Log) (p : Pair) : Prop :=
  (block p.1 p.2, R0P.poseidonPermutation (block p.1 p.2)) ∈ log

def Covered (log : Log) : Tree → Prop
  | .tip _ => True
  | .fork _ l r => Seen log (root l, root r) ∧ Covered log l ∧ Covered log r

theorem extend {a b : Log} (sub : a ⊆ b) (t : Tree) (h : Covered a t) : Covered b t := by
  induction t with
  | tip => trivial
  | fork v l r il ir =>
    rw [Covered] at h ⊢
    exact ⟨sub h.1, il h.2.1, ir h.2.2⟩

abbrev run (p : Prog Tree) := eval R0P.poseidonPermutation p

theorem join_seen (l r : Tree) : Seen (run (join l r)).1 (root l, root r) := by
  unfold Seen run
  rw [show join l r = Program.ask (block (root l) (root r))
    (fun ans => .done (.fork (digestOf ans) l r)) from by unfold join; rfl]
  exact List.mem_cons_self

theorem finish (a : Log) (l r : Tree) (hl : Covered a l) (hr : Covered a r) :
    Covered (a ++ (run (join l r)).1) (run (join l r)).2 := by
  rw [show (run (join l r)).2 = combine l r from join_spec l r, combine, Covered]
  have sub : a ⊆ a ++ (run (join l r)).1 := fun _ h => List.mem_append.mpr (Or.inl h)
  exact ⟨List.mem_append.mpr (Or.inr (join_seen l r)), extend sub l hl, extend sub r hr⟩

theorem start_covered (d : Nat) : Covered (run (start d)).1 (run (start d)).2 ∧
    Seen (run (start d)).1 (zeroDigest, zeroDigest) := by
  induction d with
  | zero => exact ⟨True.intro, List.mem_cons_self⟩
  | succ d ih =>
    unfold run
    rw [start, eval_bind]
    exact ⟨finish _ _ _ ih.1 ih.1, List.mem_append.mpr (Or.inl ih.2)⟩

theorem insert_covered (n : Nat) (x : DigestM31) (d s : Nat) (a : Log) (t : Tree)
    (old : Covered a t) :
    Covered (a ++ (run (insert n x d s t)).1) (run (insert n x d s t)).2 := by
  induction d generalizing t s with
  | zero => exact True.intro
  | succ d ih =>
    cases t with
    | tip => exact True.intro
    | fork v l r =>
      rw [Covered] at old
      unfold run
      rw [insert]
      split
      · rw [eval_bind]
        dsimp only
        rw [← List.append_assoc]
        exact finish _ _ _ (ih s l old.2.1)
          (extend (fun _ h => List.mem_append.mpr (Or.inl h)) r old.2.2)
      · rw [eval_bind]
        dsimp only
        rw [← List.append_assoc]
        exact finish _ _ _ (extend (fun _ h => List.mem_append.mpr (Or.inl h)) l old.2.1)
          (ih (s+2^d) r old.2.2)

theorem empty_spec (d s : Nat) (xs : List DigestM31) (h : xs.length ≤ s) :
    spec d s xs = spec d s [] := by
  induction d generalizing s with
  | zero =>
    change Tree.tip (subtreeAt nodeCompress emptyLeaf 0 s xs) =
      Tree.tip (subtreeAt nodeCompress emptyLeaf 0 s [])
    rw [subtreeAt_ge_len _ _ _ _ _ h, subtreeAt_nil]
  | succ d ih =>
    simp only [spec, ih s h, ih (s+2^d) (Nat.le_trans h (Nat.le_add_right _ _))]

theorem covers_inputs (a : Log) (d s : Nat) (xs : List DigestM31)
    (h : Covered a (spec d s xs)) :
    ∀ p ∈ subtreeCompressPairs d s xs, Seen a p := by
  induction d generalizing s xs with
  | zero => simp [subtreeCompressPairs]
  | succ d ih =>
    rw [spec, combine, Covered, root_spec, root_spec] at h
    rw [subtreeCompressPairs]
    split
    next empty =>
      rw [subtreeAt_ge_len _ _ _ _ _ empty,
        subtreeAt_ge_len _ _ _ _ _ (Nat.le_trans empty (Nat.le_add_right _ _)),
        empty_spec d s xs empty] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | other
      · exact h.1
      · exact ih s [] h.2.1 p other
    next =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | other
      · exact h.1
      rcases List.mem_append.mp other with left | right
      · exact ih s xs h.2.1 p left
      · exact ih (s+2^d) xs h.2.2 p right

theorem update_lane (d : Nat) (a : Log) (t : Tree) (xs : List DigestM31) (x : DigestM31)
    (cache : t = spec d 0 xs) (old : Covered a t) (space : xs.length < 2^d) :
    let v := run (insert xs.length x d 0 t)
    v.1.length ≤ d ∧ v.2 = spec d 0 (xs ++ [x]) ∧ Covered (a ++ v.1) v.2 ∧
    ∀ p ∈ subtreeCompressPairs d 0 (xs ++ [x]), Seen (a ++ v.1) p := by
  subst t
  have correct := insert_spec xs x d 0 (Nat.zero_le _) (by simpa only [Nat.zero_add] using space)
  have logged := insert_covered xs.length x d 0 _ _ old
  refine ⟨insert_cost _ _ _ _ _ _, correct, logged, covers_inputs _ _ _ _ ?_⟩
  unfold run at logged
  rw [correct] at logged
  exact logged

#print axioms update_lane
#print axioms start_cost
#print axioms start_spec
#print axioms start_covered
end AspisE2E.HarvestCache
