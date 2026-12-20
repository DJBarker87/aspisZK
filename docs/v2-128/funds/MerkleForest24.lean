import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# V2 Eight-Lane Merkle Forest and Sequence-Local Path Peeling

Ported from V1 `proofs/end-to-end/E2EUtxoConservation.lean` §§4–5 and `E2EMerkleForest.lean`
(branch `e2e-sound`), parameterized over an arbitrary digest type `D`, compression function
`compress : D → D → D`, and empty leaf `emptyLeaf : D`.

For Aspis V2 width-24 Poseidon2 (`D = Digest24 = Fin 10 → M`), `emptyLeaf = zeroDigest`
(`PAIR_EMPTY_ROOTS_24[0] = [0; 10]`, see `docs/v2-128/PROOF128.md` and `P6/Parameters.lean`).
The 8-lane forest has 20-level binary lane trees (`2^20` pair leaves per lane) beneath a
3-level super-tree (`8` lanes), giving 23 levels from pair leaf to global root (plus level 0
from note commitment to pair leaf, for 24 total levels in the spend witness).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false

namespace V2.Funds.MerkleForest24

/-- Single Merkle compression step: `bit = false` places `cur` on the left, `bit = true` on the right. -/
def merkleStep {D : Type} (compress : D → D → D) (cur : D) (bit : Bool) (sib : D) : D :=
  if bit then compress sib cur else compress cur sib

/-- Fold a Merkle path of length `d` starting from `leaf`. -/
def merklePathFold {D : Type} (compress : D → D → D) (leaf : D) :
    (d : Nat) → (Fin d → Bool × D) → D
  | 0, _ => leaf
  | d + 1, path =>
      let prev := merklePathFold compress leaf d (fun i => path i.castSucc)
      let step := path ⟨d, Nat.lt_succ_self d⟩
      merkleStep compress prev step.1 step.2

/-- Empty subtree root at height `d` above `emptyLeaf`. -/
def emptyNode {D : Type} (compress : D → D → D) (emptyLeaf : D) : Nat → D
  | 0 => emptyLeaf
  | d + 1 => compress (emptyNode compress emptyLeaf d) (emptyNode compress emptyLeaf d)

/-- Root of the depth-`d` binary subtree starting at leaf index `start` for leaf list `leaves`. -/
def subtreeAt {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    Nat → Nat → List D → D
  | 0, start, leaves => leaves.getD start emptyLeaf
  | d + 1, start, leaves =>
      if leaves.length ≤ start then
        emptyNode compress emptyLeaf (d + 1)
      else
        compress
          (subtreeAt compress emptyLeaf d start leaves)
          (subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves)

/-- 3-level super-tree root over 8 lane roots. -/
def forestSuperRoot {D : Type} (compress : D → D → D) (laneRoots : Fin 8 → D) : D :=
  let n0 := compress (laneRoots 0) (laneRoots 1)
  let n1 := compress (laneRoots 2) (laneRoots 3)
  let n2 := compress (laneRoots 4) (laneRoots 5)
  let n3 := compress (laneRoots 6) (laneRoots 7)
  let m0 := compress n0 n1
  let m1 := compress n2 n3
  compress m0 m1

/-- 8-lane global forest root for 20-level lane trees. -/
def forestGlobalRoot {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (laneLeaves : Fin 8 → List D) : D :=
  forestSuperRoot compress (fun l => subtreeAt compress emptyLeaf 20 0 (laneLeaves l))

/-- Exact `(left, right)` pairs compressed along a depth-`d` Merkle path fold. -/
def pathCompressPairs {D : Type} (compress : D → D → D) (leaf : D) :
    (d : Nat) → (Fin d → Bool × D) → List (D × D)
  | 0, _ => []
  | d + 1, path =>
      let prev := merklePathFold compress leaf d (fun i => path i.castSucc)
      let step := path ⟨d, Nat.lt_succ_self d⟩
      let pair := if step.1 then (step.2, prev) else (prev, step.2)
      pair :: pathCompressPairs compress leaf d (fun i => path i.castSucc)

/-- Exact `(left, right)` pairs compressed inside a depth-`d` subtree `subtreeAt`. -/
def subtreeCompressPairs {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    Nat → Nat → List D → List (D × D)
  | 0, _, _ => []
  | d + 1, start, leaves =>
      if leaves.length ≤ start then
        (emptyNode compress emptyLeaf d, emptyNode compress emptyLeaf d) ::
          subtreeCompressPairs compress emptyLeaf d start []
      else
        (subtreeAt compress emptyLeaf d start leaves,
          subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves) ::
        (subtreeCompressPairs compress emptyLeaf d start leaves ++
          subtreeCompressPairs compress emptyLeaf d (start + 2 ^ d) leaves)

/-- Exact `(left, right)` pairs compressed in the 8-lane forest (`7` super-tree nodes plus
all 8 depth-20 lane subtrees). -/
def forestCompressPairs {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (laneLeaves : Fin 8 → List D) : List (D × D) :=
  let r : Fin 8 → D := fun l => subtreeAt compress emptyLeaf 20 0 (laneLeaves l)
  let n0 := compress (r 0) (r 1)
  let n1 := compress (r 2) (r 3)
  let n2 := compress (r 4) (r 5)
  let n3 := compress (r 6) (r 7)
  let m0 := compress n0 n1
  let m1 := compress n2 n3
  let superPairs : List (D × D) :=
    [(m0, m1), (n0, n1), (n2, n3), (r 0, r 1), (r 2, r 3), (r 4, r 5), (r 6, r 7)]
  superPairs ++ (List.finRange 8).flatMap (fun l => subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves l))

/-- Local collision predicate for a pair compression function over a finite pair list `S`. -/
def HasLocalCollision {D : Type} (compress : D → D → D) (S : List (D × D)) : Prop :=
  ∃ p1 ∈ S, ∃ p2 ∈ S, (p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) ∧ compress p1.1 p1.2 = compress p2.1 p2.2

theorem merkleStep_peel_local {D : Type} {compress : D → D → D} {S : List (D × D)}
    (cur sib left right : D) (bit : Bool)
    (hStepMem : (if bit then (sib, cur) else (cur, sib)) ∈ S)
    (hNodeMem : (left, right) ∈ S)
    (hEq : merkleStep compress cur bit sib = compress left right) :
    ((bit = false ∧ cur = left) ∨ (bit = true ∧ cur = right)) ∨
    HasLocalCollision compress S := by
  cases bit with
  | false =>
    simp only [merkleStep, Bool.false_eq_true, ↓reduceIte] at hEq hStepMem
    by_cases hC : cur = left ∧ sib = right
    · exact Or.inl (Or.inl ⟨rfl, hC.1⟩)
    · right
      refine ⟨(cur, sib), hStepMem, (left, right), hNodeMem, ?_, hEq⟩
      by_cases h1 : cur = left
      · exact Or.inr (fun h2 => hC ⟨h1, h2⟩)
      · exact Or.inl h1
  | true =>
    simp only [merkleStep, ↓reduceIte] at hEq hStepMem
    by_cases hC : sib = left ∧ cur = right
    · exact Or.inl (Or.inr ⟨rfl, hC.2⟩)
    · right
      refine ⟨(sib, cur), hStepMem, (left, right), hNodeMem, ?_, hEq⟩
      by_cases h1 : sib = left
      · exact Or.inr (fun h2 => hC ⟨h1, h2⟩)
      · exact Or.inl h1

theorem emptyNode_peel_local {D : Type} {compress : D → D → D} {emptyLeaf : D} {S : List (D × D)} :
    ∀ (d : Nat) (leaf : D) (path : Fin d → Bool × D),
      (∀ p ∈ subtreeCompressPairs compress emptyLeaf d 0 [], p ∈ S) →
      (∀ p ∈ pathCompressPairs compress leaf d path, p ∈ S) →
      merklePathFold compress leaf d path = emptyNode compress emptyLeaf d →
      leaf = emptyLeaf ∨ HasLocalCollision compress S := by
  intro d
  induction d with
  | zero =>
    intro leaf _ _ _ hEq
    exact Or.inl hEq
  | succ d ih =>
    intro leaf path hSub hPath hEq
    have hSub' : (emptyNode compress emptyLeaf d, emptyNode compress emptyLeaf d) ∈ S ∧
        ∀ p ∈ subtreeCompressPairs compress emptyLeaf d 0 [], p ∈ S := by
      constructor
      · apply hSub
        simp [subtreeCompressPairs]
      · intro p hp
        apply hSub
        simp [subtreeCompressPairs, hp]
    have hStepMem : (if (path ⟨d, Nat.lt_succ_self d⟩).1 then
        ((path ⟨d, Nat.lt_succ_self d⟩).2, merklePathFold compress leaf d (fun i => path i.castSucc))
      else (merklePathFold compress leaf d (fun i => path i.castSucc),
        (path ⟨d, Nat.lt_succ_self d⟩).2)) ∈ S := hPath _ (by simp [pathCompressPairs])
    have hPathPre : ∀ p ∈ pathCompressPairs compress leaf d (fun i => path i.castSucc), p ∈ S :=
      fun p hp => hPath p (List.mem_cons_of_mem _ hp)
    rcases merkleStep_peel_local _ _ _ _ _ hStepMem hSub'.1 hEq with
      (⟨_, hPrev⟩ | ⟨_, hPrev⟩) | hColl
    · exact ih leaf (fun i => path i.castSucc) hSub'.2 hPathPre hPrev
    · exact ih leaf (fun i => path i.castSucc) hSub'.2 hPathPre hPrev
    · exact Or.inr hColl

theorem merklePath_in_subtree_or_local_collision {D : Type} {compress : D → D → D}
    {emptyLeaf : D} {S : List (D × D)} :
    ∀ (d start : Nat) (leaves : List D) (leaf : D) (path : Fin d → Bool × D),
      (∀ p ∈ subtreeCompressPairs compress emptyLeaf d start leaves, p ∈ S) →
      (∀ p ∈ pathCompressPairs compress leaf d path, p ∈ S) →
      merklePathFold compress leaf d path = subtreeAt compress emptyLeaf d start leaves →
      (∃ idx, start ≤ idx ∧ idx < start + 2 ^ d ∧ leaf = leaves.getD idx emptyLeaf) ∨
      HasLocalCollision compress S := by
  intro d
  induction d with
  | zero =>
    intro start leaves leaf _ _ _ hEq
    exact Or.inl ⟨start, Nat.le_refl start, by omega, hEq⟩
  | succ d ih =>
    intro start leaves leaf path hSub hPath hEq
    by_cases hEmpty : leaves.length ≤ start
    · have hRootEmpty : subtreeAt compress emptyLeaf (d + 1) start leaves =
          emptyNode compress emptyLeaf (d + 1) := by
        simp [subtreeAt, hEmpty]
      rw [hRootEmpty] at hEq
      have hSubEmpty : ∀ p ∈ subtreeCompressPairs compress emptyLeaf (d + 1) 0 [], p ∈ S := by
        have hStartEq : subtreeCompressPairs compress emptyLeaf (d + 1) start leaves =
            (emptyNode compress emptyLeaf d, emptyNode compress emptyLeaf d) ::
              subtreeCompressPairs compress emptyLeaf d start [] := by
          simp [subtreeCompressPairs, hEmpty]
        have hZeroEq : subtreeCompressPairs compress emptyLeaf (d + 1) 0 [] =
            (emptyNode compress emptyLeaf d, emptyNode compress emptyLeaf d) ::
              subtreeCompressPairs compress emptyLeaf d 0 [] := by
          simp [subtreeCompressPairs]
        have hEmptyIndep : ∀ (k a b : Nat),
            subtreeCompressPairs compress emptyLeaf k a [] =
            subtreeCompressPairs compress emptyLeaf k b [] := by
          intro k
          induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
            intro a b
            simp [subtreeCompressPairs, ihk a b]
        intro p hp
        rw [hZeroEq] at hp
        apply hSub
        rw [hStartEq, hEmptyIndep d start 0]
        exact hp
      rcases emptyNode_peel_local (d + 1) leaf path hSubEmpty hPath hEq with hLeaf | hColl
      · left
        have hPow : 0 < 2 ^ (d + 1) := Nat.two_pow_pos (d + 1)
        refine ⟨start, Nat.le_refl start, by omega, ?_⟩
        simp [List.getD, List.getElem?_eq_none hEmpty, hLeaf]
      · exact Or.inr hColl
    · have hRootNonEmpty : subtreeAt compress emptyLeaf (d + 1) start leaves =
          compress (subtreeAt compress emptyLeaf d start leaves)
            (subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves) := by
        simp [subtreeAt, hEmpty]
      rw [hRootNonEmpty] at hEq
      have hNodeMem : (subtreeAt compress emptyLeaf d start leaves,
          subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves) ∈ S := by
        apply hSub
        simp [subtreeCompressPairs, hEmpty]
      have hStepMem : (if (path ⟨d, Nat.lt_succ_self d⟩).1 then
          ((path ⟨d, Nat.lt_succ_self d⟩).2, merklePathFold compress leaf d (fun i => path i.castSucc))
        else (merklePathFold compress leaf d (fun i => path i.castSucc),
          (path ⟨d, Nat.lt_succ_self d⟩).2)) ∈ S := hPath _ (by simp [pathCompressPairs])
      have hPathPre : ∀ p ∈ pathCompressPairs compress leaf d (fun i => path i.castSucc), p ∈ S :=
        fun p hp => hPath p (List.mem_cons_of_mem _ hp)
      rcases merkleStep_peel_local _ _ _ _ _ hStepMem hNodeMem hEq with
        (⟨_, hL⟩ | ⟨_, hR⟩) | hColl
      · have hSubL : ∀ p ∈ subtreeCompressPairs compress emptyLeaf d start leaves, p ∈ S := by
          intro p hp
          apply hSub
          simp [subtreeCompressPairs, hEmpty, hp]
        rcases ih start leaves leaf (fun i => path i.castSucc) hSubL hPathPre hL with
          ⟨idx, hlo, hhi, hLeaf⟩ | hColl
        · exact Or.inl ⟨idx, hlo, by omega, hLeaf⟩
        · exact Or.inr hColl
      · have hSubR : ∀ p ∈ subtreeCompressPairs compress emptyLeaf d (start + 2 ^ d) leaves, p ∈ S := by
          intro p hp
          apply hSub
          simp [subtreeCompressPairs, hEmpty, hp]
        rcases ih (start + 2 ^ d) leaves leaf (fun i => path i.castSucc) hSubR hPathPre hR with
          ⟨idx, hlo, hhi, hLeaf⟩ | hColl
        · exact Or.inl ⟨idx, by omega, by omega, hLeaf⟩
        · exact Or.inr hColl
      · exact Or.inr hColl

private theorem pathCompressPairs_prefix_le {D : Type} {compress : D → D → D}
    (leaf : D) (path : Fin 24 → Bool × D) :
    ∀ k (hk : k ≤ 24),
      ∀ p ∈ pathCompressPairs compress leaf k (fun i => path ⟨i.val, by omega⟩),
        p ∈ pathCompressPairs compress leaf 24 path := by
  have hStep : ∀ k (hk : k < 24) (p : D × D),
      p ∈ pathCompressPairs compress leaf k (fun i => path ⟨i.val, by omega⟩) →
      p ∈ pathCompressPairs compress leaf (k + 1) (fun i => path ⟨i.val, by omega⟩) := by
    intro k hk p hp
    exact List.mem_cons_of_mem _ hp
  intro k hk
  induction k with
  | zero => intro _ hp; cases hp
  | succ k ih =>
    intro p hp
    have hLift : ∀ m (hm : m ≤ 24) (hkm : k + 1 ≤ m),
        p ∈ pathCompressPairs compress leaf m (fun i => path ⟨i.val, by omega⟩) := by
      intro m hm hkm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hEq : k + 1 = m + 1
        · cases hEq; exact hp
        · exact hStep m (by omega) p (ihm (by omega) (by omega))
    simpa using hLift 24 (Nat.le_refl 24) hk

private theorem pathCompressPairs_shift_subset {D : Type} {compress : D → D → D}
    (note : D) (path : Fin 24 → Bool × D) :
    ∀ k (hk : k ≤ 20),
      let pairLeaf := merkleStep compress note (path 0).1 (path 0).2
      ∀ p ∈ pathCompressPairs compress pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩),
        p ∈ pathCompressPairs compress note (k + 1) (fun i => path ⟨i.val, by omega⟩) := by
  have hFoldShift : ∀ k (hk : k ≤ 20),
      let pairLeaf := merkleStep compress note (path 0).1 (path 0).2
      merklePathFold compress note (k + 1) (fun i => path ⟨i.val, by omega⟩) =
      merklePathFold compress pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold merklePathFold
      have h1 : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
          (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
      have h2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
          (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
      rw [h1, h2, ih (by omega)]
  intro k hk pairLeaf
  induction k with
  | zero => intro _ hp; cases hp
  | succ k ih =>
    intro p hp
    unfold pathCompressPairs at hp ⊢
    rcases List.mem_cons.mp hp with rfl | hTail
    · refine List.mem_cons.mpr (Or.inl ?_)
      have h1 : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
          (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
      have h2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
          (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
      change (if (path ⟨k + 1, by omega⟩).1 then
          ((path ⟨k + 1, by omega⟩).2, merklePathFold compress pairLeaf k (fun i => path ⟨i.castSucc.val + 1, by omega⟩))
        else (merklePathFold compress pairLeaf k (fun i => path ⟨i.castSucc.val + 1, by omega⟩),
          (path ⟨k + 1, by omega⟩).2)) =
        (if (path ⟨k + 1, by omega⟩).1 then
          ((path ⟨k + 1, by omega⟩).2, merklePathFold compress note (k + 1) (fun i => path ⟨i.castSucc.val, by omega⟩))
        else (merklePathFold compress note (k + 1) (fun i => path ⟨i.castSucc.val, by omega⟩),
          (path ⟨k + 1, by omega⟩).2))
      rw [h1, h2, hFoldShift k (by omega)]
    · exact List.mem_cons_of_mem _ (ih (by omega) p hTail)

/-- **Sequence-local 24-level forest peeling theorem**: if a 24-level Merkle path from `note`
reaches `forestGlobalRoot compress emptyLeaf laneLeaves`, then either the level-0 pair leaf
`merkleStep compress note (path 0).1 (path 0).2` equals `(laneLeaves lane).getD idx emptyLeaf`
for some `lane : Fin 8` and `idx < 2^20`, or there is a local `compress` collision in `S`. -/
theorem merklePath_in_forest_or_local_collision {D : Type} {compress : D → D → D}
    {emptyLeaf : D} {S : List (D × D)}
    (laneLeaves : Fin 8 → List D) (note : D) (path : Fin 24 → Bool × D)
    (hForestSub : ∀ p ∈ forestCompressPairs compress emptyLeaf laneLeaves, p ∈ S)
    (hPathSub : ∀ p ∈ pathCompressPairs compress note 24 path, p ∈ S)
    (hRoot : merklePathFold compress note 24 path = forestGlobalRoot compress emptyLeaf laneLeaves) :
    (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
      merkleStep compress note (path 0).1 (path 0).2 = (laneLeaves lane).getD idx emptyLeaf) ∨
    HasLocalCollision compress S := by
  let r : Fin 8 → D := fun l => subtreeAt compress emptyLeaf 20 0 (laneLeaves l)
  let n0 := compress (r 0) (r 1)
  let n1 := compress (r 2) (r 3)
  let n2 := compress (r 4) (r 5)
  let n3 := compress (r 6) (r 7)
  let m0 := compress n0 n1
  let m1 := compress n2 n3
  let p23 : Fin 23 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p22 : Fin 22 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p21 : Fin 21 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let laneRoot := merklePathFold compress note 21 p21
  let pairLeaf := merkleStep compress note (path 0).1 (path 0).2
  have hStep23 : (if (path ⟨23, by decide⟩).1 then ((path ⟨23, by decide⟩).2, merklePathFold compress note 23 p23)
      else (merklePathFold compress note 23 p23, (path ⟨23, by decide⟩).2)) ∈ S :=
    hPathSub _ List.mem_cons_self
  have hStep22 : (if (path ⟨22, by decide⟩).1 then ((path ⟨22, by decide⟩).2, merklePathFold compress note 22 p22)
      else (merklePathFold compress note 22 p22, (path ⟨22, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs_prefix_le note path 23 (by decide) _ List.mem_cons_self)
  have hStep21 : (if (path ⟨21, by decide⟩).1 then ((path ⟨21, by decide⟩).2, laneRoot)
      else (laneRoot, (path ⟨21, by decide⟩).2)) ∈ S :=
    hPathSub _ (pathCompressPairs_prefix_le note path 22 (by decide) _ List.mem_cons_self)
  have hS0 : (m0, m1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [m0, m1, n0, n1, n2, n3, r])
  have hS1 : (n0, n1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [n0, n1, r])
  have hS2 : (n2, n3) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [n2, n3, r])
  have hS3 : (r 0, r 1) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS4 : (r 2, r 3) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS5 : (r 4, r 5) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hS6 : (r 6, r 7) ∈ S := hForestSub _ (by unfold forestCompressPairs; apply List.mem_append_left; simp [r])
  have hSuper : (∃ lane : Fin 8, laneRoot = r lane) ∨ HasLocalCollision compress S := by
    have hRoot24 : merkleStep compress (merklePathFold compress note 23 p23)
        (path ⟨23, by decide⟩).1 (path ⟨23, by decide⟩).2 = compress m0 m1 := hRoot
    rcases merkleStep_peel_local _ _ _ _ _ hStep23 hS0 hRoot24 with
      (⟨_, hL2⟩ | ⟨_, hR2⟩) | hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep22 hS1 hL2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS3 hL1 with
          (⟨_, h0⟩ | ⟨_, h1⟩) | hC
        · exact Or.inl ⟨0, h0⟩
        · exact Or.inl ⟨1, h1⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS4 hR1 with
          (⟨_, h2⟩ | ⟨_, h3⟩) | hC
        · exact Or.inl ⟨2, h2⟩
        · exact Or.inl ⟨3, h3⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · rcases merkleStep_peel_local _ _ _ _ _ hStep22 hS2 hR2 with
        (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS5 hL1 with
          (⟨_, h4⟩ | ⟨_, h5⟩) | hC
        · exact Or.inl ⟨4, h4⟩
        · exact Or.inl ⟨5, h5⟩
        · exact Or.inr hC
      · rcases merkleStep_peel_local _ _ _ _ _ hStep21 hS6 hR1 with
          (⟨_, h6⟩ | ⟨_, h7⟩) | hC
        · exact Or.inl ⟨6, h6⟩
        · exact Or.inl ⟨7, h7⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · exact Or.inr hC
  rcases hSuper with ⟨lane, hLane⟩ | hColl
  · have h21_eq : laneRoot =
        merklePathFold compress pairLeaf 20 (fun i => path ⟨i.val + 1, by omega⟩) := by
      have hshift : ∀ k (hk : k ≤ 20),
          merklePathFold compress note (k + 1) (fun i => path ⟨i.val, by omega⟩) =
          merklePathFold compress pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold merklePathFold
          have h1 : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
              (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
          have h2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
              (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
          rw [h1, h2, ih (by omega)]
      exact hshift 20 (Nat.le_refl 20)
    rw [h21_eq] at hLane
    have hTreeSub : ∀ p ∈ subtreeCompressPairs compress emptyLeaf 20 0 (laneLeaves lane), p ∈ S := by
      intro p hp
      apply hForestSub
      unfold forestCompressPairs
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨lane, List.mem_finRange lane, hp⟩
    have hPathSub20 : ∀ p ∈ pathCompressPairs compress pairLeaf 20 (fun i => path ⟨i.val + 1, by omega⟩), p ∈ S :=
      fun p hp => hPathSub p (pathCompressPairs_prefix_le note path 21 (by decide) p
        (pathCompressPairs_shift_subset note path 20 (Nat.le_refl 20) p hp))
    rcases merklePath_in_subtree_or_local_collision 20 0 (laneLeaves lane) pairLeaf
        (fun i => path ⟨i.val + 1, by omega⟩) hTreeSub hPathSub20 hLane with ⟨idx, _, hlt, hPairEq⟩ | hColl
    · exact Or.inl ⟨lane, idx, by simpa using hlt, hPairEq⟩
    · exact Or.inr hColl
  · exact Or.inr hColl

#print axioms merkleStep_peel_local
#print axioms emptyNode_peel_local
#print axioms merklePath_in_subtree_or_local_collision
#print axioms merklePath_in_forest_or_local_collision

end V2.Funds.MerkleForest24
