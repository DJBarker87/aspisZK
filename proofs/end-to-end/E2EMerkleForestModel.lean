import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# E2EMerkleForestModel — Pure 8-Lane Depth-20 Pair-Forest Merkle Tree & Poseidon2 CR Model

Zero `AspisX1`/`AspisX2` imports (3 standard axioms only). Models the exact mathematical
commitment-tree structure of `programs/aspis-pool/src/pair_forest.rs` and
`crates/aspis-statement/src/pool_v1/incremental_merkle.rs`:

1. **Depth-`d` binary Merkle tree over any compression `compress : D → D → D` and empty leaf
   `emptyLeaf : D`**:
   - `emptyNode compress emptyLeaf k`: `k`-level empty-subtree root (`0 ↦ emptyLeaf`,
     `k+1 ↦ compress (emptyNode k) (emptyNode k)`).
   - `subtreeAt compress emptyLeaf d start leaves`: exact root of the `2^d`-leaf subtree starting
     at index `start`, padding out-of-range positions with `emptyLeaf`.
   - `IncrTree D d` + `IncrTreeValid compress emptyLeaf t leaves`: exact invariant tying the
     incremental state `(nextIdx, root, frontier)` to the chronological leaf list `leaves`.
2. **Exact equivalence of BOTH Pool append paths**:
   - `incrAppend` (exact `append_one_core_v1` / deposit carry + reconstruct recurrence) preserves
     `IncrTreeValid` on `leaves ↦ leaves ++ [leaf]` (`incrTreeValid_incrAppend`).
   - `terminalPathPrefix` + `terminalExpectedFrontier` (exact `SpendRelation.AppendBinding` +
     `AppendSemantics.NonCarryShape` recurrence verified by `AspisX1`) produces the EXACT SAME
     `(nextRoot, nextFrontier)` as `incrAppend`, hence preserves `IncrTreeValid` on
     `leaves ↦ leaves ++ [pair]` (`incrTreeValid_of_terminal_append`).
3. **8-Lane Pair Forest (`Fin 8 → List D`)**:
   - `forestSuperRoot` (exact 7-hash binary super-tree `pool_v1_pair_forest_global_root_v1`) and
     `forestGlobalRoot` (super-root over the 8 depth-20 lane trees).
   - `forestNonEmptyLeaves` (concatenation/multiset of all non-empty pair leaves across the 8 lanes).
4. **Deterministic Collision-or-Uniqueness + Named Query-Bounded Poseidon2 CR**:
   - `forest_root_determines_leaves_or_collision`: equal `forestGlobalRoot` implies EITHER
     identical leaf vectors at all `8 × 2^20` slots (and identical `Multiset` of non-empty leaves),
     OR a concrete `compress` collision `(a, b) ≠ (c, d) ∧ compress a b = compress c d`.
   - `merkle_path_in_forest_or_collision`: any depth-24 Merkle membership path to `forestGlobalRoot`
     (where each pair leaf hashes `(c0, c1)` and `emptyLeaf = compress zero zero`) implies EITHER
     the leaf is literally an inserted note commitment (or `zero`), OR a concrete `compress` collision.
   - Named computational assumption `Poseidon2CRBound` (adopted 9 Dec 2026) against a query-bounded
     experiment/adversary (`Q_P` Poseidon2 compression evaluations) with explicit numeric birthday
     bound `poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8) ≤ Q_P^2 / 2^248`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.MerkleForest

/-! ## 1. Binary Merkle Subtrees & Empty-Root Chain -/

/-- Recursive empty-tree roots: level 0 is `emptyLeaf`, level `k + 1` compresses two level-`k`
empty roots. Matches `AspisRefine.PoolHash3.EmptyChain3` (`POOL_V1_PAIR_EMPTY_ROOTS`). -/
def emptyNode {D : Type} (compress : D → D → D) (emptyLeaf : D) : Nat → D
  | 0 => emptyLeaf
  | k + 1 => compress (emptyNode compress emptyLeaf k) (emptyNode compress emptyLeaf k)

/-- Exact root of the depth-`d` binary subtree over `leaves` covering indices
`[start, start + 2^d)`, with indices `≥ leaves.length` padded by `emptyLeaf`. -/
def subtreeAt {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    Nat → Nat → List D → D
  | 0, start, leaves => leaves.getD start emptyLeaf
  | d + 1, start, leaves =>
    compress
      (subtreeAt compress emptyLeaf d start leaves)
      (subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves)

theorem subtreeAt_ge_len {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (d start : Nat) (leaves : List D) (h : leaves.length ≤ start) :
    subtreeAt compress emptyLeaf d start leaves = emptyNode compress emptyLeaf d := by
  induction d generalizing start with
  | zero =>
    unfold subtreeAt emptyNode List.getD
    rw [List.getElem?_eq_none h]
    rfl
  | succ d ih =>
    unfold subtreeAt emptyNode
    rw [ih start h, ih (start + 2 ^ d) (Nat.le_trans h (Nat.le_add_right _ _))]

theorem subtreeAt_nil {D : Type} (compress : D → D → D) (emptyLeaf : D) (d start : Nat) :
    subtreeAt compress emptyLeaf d start [] = emptyNode compress emptyLeaf d :=
  subtreeAt_ge_len compress emptyLeaf d start [] (Nat.zero_le _)

/-- Appending one leaf at index `leaves.length` does not change any subtree whose range lies
strictly to the left of `leaves.length`. -/
theorem subtreeAt_append_of_le {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (d start : Nat) (leaves : List D) (leaf : D) (h : start + 2 ^ d ≤ leaves.length) :
    subtreeAt compress emptyLeaf d start (leaves ++ [leaf]) =
      subtreeAt compress emptyLeaf d start leaves := by
  induction d generalizing start with
  | zero =>
    have hlt : start < leaves.length := by simp at h; omega
    unfold subtreeAt List.getD
    rw [List.getElem?_append_left hlt]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    unfold subtreeAt
    have h' : start + (2 ^ d + 2 ^ d) ≤ leaves.length := hpow ▸ h
    have h1 : start + 2 ^ d ≤ leaves.length := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) h'
    have h2 : start + 2 ^ d + 2 ^ d ≤ leaves.length := by rwa [Nat.add_assoc]
    rw [ih start h1, ih (start + 2 ^ d) h2]

/-- Appending one leaf at index `leaves.length` does not change any subtree starting strictly
after `leaves.length`. -/
theorem subtreeAt_append_of_gt {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (d start : Nat) (leaves : List D) (leaf : D) (h : leaves.length + 1 ≤ start) :
    subtreeAt compress emptyLeaf d start (leaves ++ [leaf]) = emptyNode compress emptyLeaf d := by
  apply subtreeAt_ge_len
  simp only [List.length_append, List.length_singleton]
  exact h

/-- Single-leaf subtree at index `leaves.length` after appending `leaf`. -/
theorem subtreeAt_append_at_len {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (leaf : D) :
    subtreeAt compress emptyLeaf 0 leaves.length (leaves ++ [leaf]) = leaf := by
  unfold subtreeAt List.getD
  rw [List.getElem?_append_right (le_refl _)]
  simp

/-! ## 2. Bitwise Helpers for Incremental Merkle Trees -/

/-- Exact `level`-th bit of `n` as a `Bool`. -/
def bitAt (n level : Nat) : Bool := n.testBit level

theorem bitAt_eq_mod (n level : Nat) :
    bitAt n level = decide ((n / 2 ^ level) % 2 = 1) := by
  unfold bitAt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ level) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (n / 2 ^ level) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk
    rfl

/-- Low-bit carry index: smallest `k ≤ d` such that `bitAt n k = false` (or `d` if all bits
`0..d-1` are `true`). Matches `bounded_append_carry` / `digestCarry`. -/
def carryLevel (d n : Nat) : Nat :=
  go 0
where
  go (k : Nat) : Nat :=
    if h : k < d then
      if bitAt n k then go (k + 1) else k
    else d
  termination_by d - k

theorem carryLevel_go_spec (d n k : Nat) (hk : k ≤ d) :
    let c := carryLevel.go d n k
    k ≤ c ∧ c ≤ d ∧
    (∀ j, k ≤ j → j < c → bitAt n j = true) ∧
    (c < d → bitAt n c = false) := by
  unfold carryLevel.go
  split_ifs with hlt hb
  · have ih := carryLevel_go_spec d n (k + 1) (by omega)
    dsimp only at ih ⊢
    refine ⟨by omega, ih.2.1, ?_, ih.2.2.2⟩
    intro j hkj hjc
    by_cases hjeq : j = k
    · subst hjeq; exact hb
    · exact ih.2.2.1 j (by omega) hjc
  · refine ⟨le_refl _, le_of_lt hlt, ?_, fun _ => by simpa using hb⟩
    intro j hkj hjc; omega
  · refine ⟨by omega, le_refl _, ?_, fun h => by omega⟩
    intro j hkj hjc; omega
termination_by d - k

theorem carryLevel_le (d n : Nat) : carryLevel d n ≤ d :=
  (carryLevel_go_spec d n 0 (Nat.zero_le _)).2.1

theorem carryLevel_lt_true (d n j : Nat) (hj : j < carryLevel d n) : bitAt n j = true :=
  (carryLevel_go_spec d n 0 (Nat.zero_le _)).2.2.1 j (Nat.zero_le _) hj

theorem carryLevel_false (d n : Nat) (hc : carryLevel d n < d) :
    bitAt n (carryLevel d n) = false :=
  (carryLevel_go_spec d n 0 (Nat.zero_le _)).2.2.2 hc

/-- Uniqueness of `carryLevel`: any `c ≤ d` with all bits `< c` true and bit `c` false (if `c < d`)
equals `carryLevel d n`. -/
theorem carryLevel_eq_of_spec (d n c : Nat) (hle : c ≤ d)
    (hlt : ∀ j < c, bitAt n j = true) (hfalse : c < d → bitAt n c = false) :
    carryLevel d n = c := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h2
  · have hcf : bitAt n (carryLevel d n) = false := carryLevel_false d n (by omega)
    have hct : bitAt n (carryLevel d n) = true := hlt (carryLevel d n) h1
    rw [hcf] at hct; cases hct
  · have hcf : bitAt n c = false := hfalse (Nat.lt_of_lt_of_le h2 (carryLevel_le d n))
    have hct : bitAt n c = true := carryLevel_lt_true d n c h2
    rw [hcf] at hct; cases hct

/-- Binary addition of `1` at `c = carryLevel d n`:
- all bits `j < c` become `false` in `n + 1`;
- bit `c` (when `c < d`) becomes `true` in `n + 1`;
- all bits `j > c` are unchanged between `n` and `n + 1`. -/
theorem mod_two_pow_of_low_ones (n c : Nat) (h : ∀ j < c, bitAt n j = true) :
    n % 2 ^ c = 2 ^ c - 1 := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    have hprev := ih (fun j hj => h j (by omega))
    have hc := h c (by omega)
    rw [bitAt_eq_mod, decide_eq_true_eq] at hc
    have hdiv : n = (n / 2 ^ c) * 2 ^ c + n % 2 ^ c := (Nat.div_add_mod' n (2 ^ c)).symm
    have h2 : n / 2 ^ c = 2 * ((n / 2 ^ c) / 2) + 1 := by omega
    have hpow : 2 ^ (c + 1) = 2 * 2 ^ c := by ring
    have hpowPos : 0 < 2 ^ c := Nat.two_pow_pos c
    have hsplit : n = ((n / 2 ^ c) / 2) * 2 ^ (c + 1) + (2 ^ (c + 1) - 1) := by
      calc n = (2 * ((n / 2 ^ c) / 2) + 1) * 2 ^ c + (2 ^ c - 1) := by rw [← h2, ← hprev, ← hdiv]
        _ = ((n / 2 ^ c) / 2) * (2 * 2 ^ c) + (2 ^ c + (2 ^ c - 1)) := by ring
        _ = ((n / 2 ^ c) / 2) * 2 ^ (c + 1) + (2 ^ (c + 1) - 1) := by rw [hpow]; omega
    rw [hsplit, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem div_two_pow_succ_of_carry (d n : Nat) :
    let c := carryLevel d n
    (n + 1) % 2 ^ c = 0 ∧
    (n + 1) / 2 ^ c = n / 2 ^ c + 1 := by
  intro c
  have hmod := mod_two_pow_of_low_ones n c (carryLevel_lt_true d n)
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  have hdiv : n = (n / 2 ^ c) * 2 ^ c + (2 ^ c - 1) := by
    have := (Nat.div_add_mod' n (2 ^ c)).symm
    omega
  have hsucc : n + 1 = (n / 2 ^ c + 1) * 2 ^ c := by
    calc n + 1 = (n / 2 ^ c) * 2 ^ c + (2 ^ c - 1) + 1 := by rw [← hdiv]
      _ = (n / 2 ^ c) * 2 ^ c + 2 ^ c := by omega
      _ = (n / 2 ^ c + 1) * 2 ^ c := by ring
  constructor
  · rw [hsucc, Nat.mul_mod_left]
  · rw [hsucc, Nat.mul_div_left _ hpos]

theorem bitAt_succ_lt (d n j : Nat) (hj : j < carryLevel d n) :
    bitAt (n + 1) j = false := by
  rw [bitAt_eq_mod, decide_eq_false_iff_not]
  have hmod := (div_two_pow_succ_of_carry d n).1
  have hdiv : 2 ^ (j + 1) ∣ 2 ^ carryLevel d n := Nat.pow_dvd_pow 2 (by omega)
  have hdiv2 : 2 ^ (j + 1) ∣ n + 1 := Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero hmod)
  obtain ⟨q, hq⟩ := hdiv2
  have hq' : n + 1 = (2 * q) * 2 ^ j := by
    calc n + 1 = 2 ^ (j + 1) * q := hq
      _ = (2 * q) * 2 ^ j := by ring
  rw [hq', Nat.mul_div_left _ (Nat.two_pow_pos j)]
  omega

theorem bitAt_succ_eq (d n : Nat) (hc : carryLevel d n < d) :
    bitAt (n + 1) (carryLevel d n) = true := by
  rw [bitAt_eq_mod, decide_eq_true_eq]
  have hcf := carryLevel_false d n hc
  rw [bitAt_eq_mod, decide_eq_false_iff_not] at hcf
  rw [(div_two_pow_succ_of_carry d n).2]
  omega

theorem div_two_pow_succ_gt (d n j : Nat) (hj : carryLevel d n < j) (hc : carryLevel d n < d) :
    (n + 1) / 2 ^ j = n / 2 ^ j := by
  set c := carryLevel d n
  have hcf := carryLevel_false d n hc
  rw [bitAt_eq_mod, decide_eq_false_iff_not] at hcf
  have hdivc := (div_two_pow_succ_of_carry d n).2
  have hsub : 2 ^ j = 2 ^ c * 2 ^ (j - c) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hj)]
  rw [hsub, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdivc]
  have h2 : 2 ^ (j - c) = 2 * 2 ^ (j - c - 1) := by
    have hge : 1 ≤ j - c := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.pow_succ]
    ring
  rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have heven : (n / 2 ^ c + 1) / 2 = (n / 2 ^ c) / 2 := by
    change ¬ (n / 2 ^ c) % 2 = 1 at hcf
    have hlt2 : (n / 2 ^ c) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  rw [heven]

theorem bitAt_succ_gt (d n j : Nat) (hj : carryLevel d n < j) (hc : carryLevel d n < d) :
    bitAt (n + 1) j = bitAt n j := by
  rw [bitAt_eq_mod, bitAt_eq_mod, div_two_pow_succ_gt d n j hj hc]

/-- For a full tree (`carryLevel d n = d` with `n < 2^d`), `n + 1 = 2^d`. -/
theorem succ_eq_two_pow_of_carry_eq (d n : Nat) (hn : n < 2 ^ d) (hc : carryLevel d n = d) :
    n + 1 = 2 ^ d := by
  have hmod := mod_two_pow_of_low_ones n d (fun j hj => carryLevel_lt_true d n j (by omega))
  rw [Nat.mod_eq_of_lt hn] at hmod
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  omega

/-! ## 3. Incremental Merkle Tree State & Exact Invariant -/

/-- Abstract incremental Merkle tree of depth `d`, matching `IncrementalMerkleTreeV1`. -/
structure IncrTree (D : Type) (d : Nat) where
  nextIdx : Nat
  root : D
  frontier : Fin d → D

/-- Exact chronological invariant of an incremental Merkle tree `t` with respect to `leaves`:
1. `leaves.length = t.nextIdx ∧ t.nextIdx ≤ 2 ^ d`
2. `t.root = subtreeAt compress emptyLeaf d 0 leaves`
3. For every `level : Fin d`:
   - if `bitAt t.nextIdx level.val = true`, then `t.frontier level` is the exact completed
     left-sibling subtree at `((t.nextIdx / 2 ^ level.val) - 1) * 2 ^ level.val`;
   - if `bitAt t.nextIdx level.val = false`, then `t.frontier level = emptyNode level.val`. -/
def IncrTreeValid {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D) : Prop :=
  leaves.length = t.nextIdx ∧
  t.nextIdx ≤ 2 ^ d ∧
  t.root = subtreeAt compress emptyLeaf d 0 leaves ∧
  ∀ level : Fin d,
    t.frontier level =
      if bitAt t.nextIdx level.val then
        subtreeAt compress emptyLeaf level.val
          ((t.nextIdx / 2 ^ level.val - 1) * 2 ^ level.val) leaves
      else
        emptyNode compress emptyLeaf level.val

/-- Genesis empty incremental Merkle tree of depth `d`. -/
def emptyIncrTree {D : Type} (compress : D → D → D) (emptyLeaf : D) (d : Nat) : IncrTree D d :=
  { nextIdx := 0
    root := emptyNode compress emptyLeaf d
    frontier := fun level => emptyNode compress emptyLeaf level.val }

theorem incrTreeValid_empty {D : Type} (compress : D → D → D) (emptyLeaf : D) (d : Nat) :
    IncrTreeValid compress emptyLeaf (emptyIncrTree compress emptyLeaf d) [] := by
  refine ⟨rfl, Nat.zero_le _, (subtreeAt_nil compress emptyLeaf d 0).symm, ?_⟩
  intro level
  simp [emptyIncrTree, bitAt]

/-! ## 4. Append Recurrence Matching BOTH Deposit (`append_one`) and Terminal (`AppendBinding` + `NonCarryShape`) -/

/-- Exact 1-level step of `AppendPath.pathPrefix` (`R1AppendPath.lean:27-33`):
at level `k`, if `bitAt n k = false`, hash `(cur, emptyNode k)`;
if `bitAt n k = true`, hash `(frontier k, cur)`. -/
def appendStep {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (frontier : Fin d → D) (level : Fin d) (cur : D) : D :=
  if bitAt n level.val then
    compress (frontier level) cur
  else
    compress cur (emptyNode compress emptyLeaf level.val)

/-- Exact `k`-level prefix of `AppendPath.pathPrefix` starting from `leaf`. -/
def appendPathPrefix {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (frontier : Fin d → D) (leaf : D) : Nat → D
  | 0 => leaf
  | k + 1 =>
    if h : k < d then
      appendStep compress emptyLeaf n frontier ⟨k, h⟩
        (appendPathPrefix compress emptyLeaf n frontier leaf k)
    else
      appendPathPrefix compress emptyLeaf n frontier leaf k

/-- Exact next-frontier function matching `AppendSemantics.expectedFrontier` (`R1AppendSemantics.lean:22-26`)
and `append_one_core_v1`:
- at `level = carryLevel d n`: stores `appendPathPrefix n frontier leaf level`;
- at `level < carryLevel d n` or `bitAt n level = false`: stores `emptyNode level`;
- at `level > carryLevel d n` with `bitAt n level = true`: preserves `frontier level`. -/
def appendNextFrontier {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (frontier : Fin d → D) (leaf : D) (level : Fin d) : D :=
  let c := carryLevel d n
  if level.val = c then
    appendPathPrefix compress emptyLeaf n frontier leaf level.val
  else if level.val < c ∨ bitAt n level.val = false then
    emptyNode compress emptyLeaf level.val
  else
    frontier level

/-- Complete incremental append state transition (identical for deposit and terminal!). -/
def incrAppend {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaf : D) : IncrTree D d :=
  { nextIdx := t.nextIdx + 1
    root := appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf d
    frontier := appendNextFrontier compress emptyLeaf t.nextIdx t.frontier leaf }

/-- Key geometric invariant: at every level `k ≤ d`, `appendPathPrefix n frontier leaf k` equals
the exact subtree root of `leaves ++ [leaf]` covering the aligned `2^k`-block containing `n`! -/
theorem appendPathPrefix_eq_subtreeAt {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D) (leaf : D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves)
    (hCap : t.nextIdx < 2 ^ d)
    (k : Nat) (hk : k ≤ d) :
    appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf k =
      subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ k) * 2 ^ k) (leaves ++ [leaf]) := by
  obtain ⟨hlen, _, _, hfront⟩ := hValid
  induction k with
  | zero =>
    simp only [appendPathPrefix, Nat.pow_zero, Nat.div_one, Nat.mul_one]
    rw [← hlen, subtreeAt_append_at_len]
  | succ k ih =>
    have hklt : k < d := by omega
    unfold appendPathPrefix
    rw [dif_pos hklt, ih (by omega)]
    unfold appendStep
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hdivStep : t.nextIdx / 2 ^ k = 2 * (t.nextIdx / 2 ^ (k + 1)) + (t.nextIdx / 2 ^ k) % 2 := by
      have h1 : t.nextIdx / (2 ^ k * 2) = (t.nextIdx / 2 ^ k) / 2 := (Nat.div_div_eq_div_mul _ _ _).symm
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
      rw [h2, h1]
      exact (Nat.div_add_mod (t.nextIdx / 2 ^ k) 2).symm
    cases hbit : bitAt t.nextIdx k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmod0 : (t.nextIdx / 2 ^ k) % 2 = 0 := by
        rw [bitAt_eq_mod, decide_eq_false_iff_not] at hbit
        omega
      have hq : t.nextIdx / 2 ^ k = 2 * (t.nextIdx / 2 ^ (k + 1)) := by omega
      have hstartEq : (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) = (t.nextIdx / 2 ^ k) * 2 ^ k := by
        rw [hq, hpow]; ring
      have hRightGt : leaves.length + 1 ≤ (t.nextIdx / 2 ^ k) * 2 ^ k + 2 ^ k := by
        rw [hlen]
        have hlt : t.nextIdx < (t.nextIdx / 2 ^ k) * 2 ^ k + 2 ^ k := by
          have := Nat.div_add_mod' t.nextIdx (2 ^ k)
          have := Nat.mod_lt t.nextIdx (Nat.two_pow_pos k)
          omega
        omega
      rw [hstartEq]
      change compress (subtreeAt compress emptyLeaf k _ _) (emptyNode compress emptyLeaf k) =
        compress (subtreeAt compress emptyLeaf k _ _) (subtreeAt compress emptyLeaf k _ _)
      rw [subtreeAt_append_of_gt compress emptyLeaf k _ leaves leaf hRightGt]
    | true =>
      simp only [↓reduceIte]
      have hmod1 : (t.nextIdx / 2 ^ k) % 2 = 1 := by
        rw [bitAt_eq_mod, decide_eq_true_eq] at hbit
        exact hbit
      have hq : t.nextIdx / 2 ^ k - 1 = 2 * (t.nextIdx / 2 ^ (k + 1)) := by omega
      have hLeftEq : (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) =
          (t.nextIdx / 2 ^ k - 1) * 2 ^ k := by
        rw [hq, hpow]; ring
      have hRightEq : (t.nextIdx / 2 ^ (k + 1)) * 2 ^ (k + 1) + 2 ^ k =
          (t.nextIdx / 2 ^ k) * 2 ^ k := by
        rw [hLeftEq]
        have hge : 1 ≤ t.nextIdx / 2 ^ k := by omega
        calc (t.nextIdx / 2 ^ k - 1) * 2 ^ k + 2 ^ k
            = (t.nextIdx / 2 ^ k - 1 + 1) * 2 ^ k := by ring
          _ = (t.nextIdx / 2 ^ k) * 2 ^ k := by rw [Nat.sub_add_cancel hge]
      have hLeftBound : (t.nextIdx / 2 ^ k - 1) * 2 ^ k + 2 ^ k ≤ leaves.length := by
        rw [hlen, ← hLeftEq, hRightEq]
        exact Nat.div_mul_le_self t.nextIdx (2 ^ k)
      have hFrontAt : t.frontier ⟨k, hklt⟩ =
          subtreeAt compress emptyLeaf k ((t.nextIdx / 2 ^ k - 1) * 2 ^ k) leaves := by
        simpa [hbit] using hfront ⟨k, hklt⟩
      change compress (t.frontier ⟨k, hklt⟩) (subtreeAt compress emptyLeaf k _ _) =
        compress (subtreeAt compress emptyLeaf k _ _) (subtreeAt compress emptyLeaf k _ _)
      rw [hRightEq, hLeftEq, hFrontAt,
        subtreeAt_append_of_le compress emptyLeaf k _ leaves leaf hLeftBound]

/-- **THEOREM 1B**: `incrAppend` preserves `IncrTreeValid` on `leaves ↦ leaves ++ [leaf]`. -/
theorem incrTreeValid_incrAppend {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D) (leaf : D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves)
    (hCap : t.nextIdx < 2 ^ d) :
    IncrTreeValid compress emptyLeaf (incrAppend compress emptyLeaf t leaf) (leaves ++ [leaf]) := by
  have hlen := hValid.1
  have hfront := hValid.2.2.2
  refine ⟨by simp [incrAppend, hlen], by simp [incrAppend]; omega, ?_, ?_⟩
  · -- Root matches `subtreeAt d 0 (leaves ++ [leaf])`
    simp only [incrAppend]
    rw [appendPathPrefix_eq_subtreeAt compress emptyLeaf t leaves leaf hValid hCap d (le_refl d)]
    have hdiv0 : t.nextIdx / 2 ^ d = 0 := Nat.div_eq_of_lt hCap
    simp [hdiv0]
  · -- Every frontier slot `level : Fin d` matches the chronological invariant
    intro level
    simp only [incrAppend, appendNextFrontier]
    set c := carryLevel d t.nextIdx
    by_cases heq : level.val = c
    · -- Carry slot `level = c < d`: bit in `nextIdx + 1` is `true`, stores `appendPathPrefix ... c`
      rw [if_pos heq]
      have hcLt : c < d := by omega
      have hbitSucc : bitAt (t.nextIdx + 1) level.val = true := by
        rw [heq]; exact bitAt_succ_eq d t.nextIdx hcLt
      simp only [hbitSucc, ↓reduceIte]
      rw [appendPathPrefix_eq_subtreeAt compress emptyLeaf t leaves leaf hValid hCap level.val (le_of_lt level.isLt)]
      have hdivEq : (t.nextIdx + 1) / 2 ^ level.val - 1 = t.nextIdx / 2 ^ level.val := by
        rw [heq, (div_two_pow_succ_of_carry d t.nextIdx).2]
        exact Nat.add_sub_cancel _ 1
      rw [hdivEq]
    · rw [if_neg heq]
      by_cases hlt : level.val < c
      · -- Below carry: bit in `nextIdx + 1` is `false`, stores `emptyNode`
        rw [if_pos (Or.inl hlt)]
        have hbitFalse : bitAt (t.nextIdx + 1) level.val = false := bitAt_succ_lt d t.nextIdx level.val hlt
        simp [hbitFalse]
      · -- Above carry (`c < level.val < d`, hence `c < d`): bit unchanged between `nextIdx` and `nextIdx + 1`
        have hgt : c < level.val := by omega
        have hcLt : c < d := by omega
        have hbitSame : bitAt (t.nextIdx + 1) level.val = bitAt t.nextIdx level.val :=
          bitAt_succ_gt d t.nextIdx level.val hgt hcLt
        cases hbit : bitAt t.nextIdx level.val with
        | false =>
          simp [hbitSame, hbit]
        | true =>
          simp only [hlt, Bool.true_eq_false, or_self, ↓reduceIte, hbitSame, hbit]
          have hFrontOld : t.frontier level =
              subtreeAt compress emptyLeaf level.val
                ((t.nextIdx / 2 ^ level.val - 1) * 2 ^ level.val) leaves := by
            simpa [hbit] using hfront level
          rw [hFrontOld, div_two_pow_succ_gt d t.nextIdx level.val hgt hcLt]
          have hBound : (t.nextIdx / 2 ^ level.val - 1) * 2 ^ level.val + 2 ^ level.val ≤ leaves.length := by
            rw [hlen]
            have hmod1 : (t.nextIdx / 2 ^ level.val) % 2 = 1 := by
              rw [bitAt_eq_mod, decide_eq_true_eq] at hbit; exact hbit
            have hge : 1 ≤ t.nextIdx / 2 ^ level.val := by
              cases hq : t.nextIdx / 2 ^ level.val with
              | zero => rw [hq] at hmod1; simp at hmod1
              | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
            calc (t.nextIdx / 2 ^ level.val - 1) * 2 ^ level.val + 2 ^ level.val
                = (t.nextIdx / 2 ^ level.val - 1 + 1) * 2 ^ level.val := by ring
              _ = (t.nextIdx / 2 ^ level.val) * 2 ^ level.val := by rw [Nat.sub_add_cancel hge]
              _ ≤ t.nextIdx := Nat.div_mul_le_self _ _
          exact (subtreeAt_append_of_le compress emptyLeaf level.val _ leaves leaf hBound).symm

/-- **THEOREM 1C (Terminal Verifier Append Bridge)**:
Any post-state `t'` satisfying the exact verifier `AppendBinding` + `NonCarryShape` equations
(next index = `t.nextIdx + 1`, `t'.root = appendPathPrefix ... d`, carry frontier slot =
`appendPathPrefix ... c`, and non-carry frontier slots matching `validate_transition`)
EQUALS `incrAppend compress emptyLeaf t pair` and therefore satisfies
`IncrTreeValid compress emptyLeaf t' (leaves ++ [pair])`! -/
theorem incrTreeValid_of_terminal_append {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t t' : IncrTree D d) (leaves : List D) (pair : D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves)
    (hCap : t.nextIdx < 2 ^ d)
    (hIdx : t'.nextIdx = t.nextIdx + 1)
    (hRoot : t'.root = appendPathPrefix compress emptyLeaf t.nextIdx t.frontier pair d)
    (hCarry : ∀ hc : carryLevel d t.nextIdx < d,
      t'.frontier ⟨carryLevel d t.nextIdx, hc⟩ =
        appendPathPrefix compress emptyLeaf t.nextIdx t.frontier pair (carryLevel d t.nextIdx))
    (hNonCarry : ∀ level : Fin d, level.val ≠ carryLevel d t.nextIdx →
      t'.frontier level =
        if level.val < carryLevel d t.nextIdx ∨ bitAt t.nextIdx level.val = false then
          emptyNode compress emptyLeaf level.val
        else
          t.frontier level) :
    t' = incrAppend compress emptyLeaf t pair ∧
    IncrTreeValid compress emptyLeaf t' (leaves ++ [pair]) := by
  have hEq : t' = incrAppend compress emptyLeaf t pair := by
    cases t' with
    | mk idx' root' front' =>
      dsimp only at hIdx hRoot hCarry hNonCarry
      subst hIdx; subst hRoot
      unfold incrAppend
      congr 1
      funext level
      unfold appendNextFrontier
      by_cases he : level.val = carryLevel d t.nextIdx
      · rw [if_pos he]
        have hc : carryLevel d t.nextIdx < d := by omega
        have hfin : level = ⟨carryLevel d t.nextIdx, hc⟩ := Fin.ext he
        rw [hfin]
        exact hCarry hc
      · rw [if_neg he]
        exact hNonCarry level he
  exact ⟨hEq, hEq ▸ incrTreeValid_incrAppend compress emptyLeaf t leaves pair hValid hCap⟩

/-! ## 5. Exact Equivalence to Pool's Deposit Loop (`append_one_core_v1` carry + reconstruct) -/

/-- Exact carry-loop model of `append_one_core_v1_loop`: starting at `(frontier, carry, level)`
while `level < d ∧ bitAt n level = true`, folds `carry := compress (frontier level) carry`,
clears `frontier[level] := emptyNode level`, and increments `level`. -/
def depositCarryLoop {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (frontier : Fin d → D) (carry : D) (level : Nat) :
    (Fin d → D) × D × Nat :=
  if h : level < d then
    if bitAt n level then
      let carry' := compress (frontier ⟨level, h⟩) carry
      let frontier' : Fin d → D := fun j =>
        if j.val = level then emptyNode compress emptyLeaf level else frontier j
      depositCarryLoop compress emptyLeaf n frontier' carry' (level + 1)
    else
      (frontier, carry, level)
  else
    (frontier, carry, level)
  termination_by d - level

/-- Exact root-reconstruction loop of `reconstruct_nonfull_root_from_level_loop`:
given `nextIdx = n + 1` and updated `frontier`, walks `level = start .. d - 1` updating
`node := if bitAt nextIdx level = false then compress node (emptyNode level) else compress (frontier level) node`. -/
def depositReconstructLoop {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (nextIdx : Nat) (frontier : Fin d → D) (start : Nat) (node : D) : D :=
  if h : start < d then
    let node' :=
      if bitAt nextIdx start then
        compress (frontier ⟨start, h⟩) node
      else
        compress node (emptyNode compress emptyLeaf start)
    depositReconstructLoop compress emptyLeaf nextIdx frontier (start + 1) node'
  else
    node
  termination_by d - start

/-- Exact model of `IncrementalMerkleTreeV1.append_one_core_v1` (`incremental_merkle.rs` /
`append_pair_leaf_from_program_invariant_v1` in `pair_forest.rs:1073-1115`). -/
def depositAppendTree {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaf : D) : IncrTree D d :=
  let (f1, carry, c) := depositCarryLoop compress emptyLeaf t.nextIdx t.frontier leaf 0
  let nextIdx := t.nextIdx + 1
  if _h : c < d then
    let f2 : Fin d → D := fun j => if j.val = c then carry else f1 j
    let root := depositReconstructLoop compress emptyLeaf nextIdx f2 c (emptyNode compress emptyLeaf c)
    { nextIdx := nextIdx, root := root, frontier := f2 }
  else
    { nextIdx := nextIdx, root := carry, frontier := f1 }

private theorem depositCarryLoop_spec {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (origF curF : Fin d → D) (leaf : D) (k : Nat) (hk : k ≤ d)
    (hAllLow : ∀ j < k, bitAt n j = true)
    (hCurF : ∀ j : Fin d, curF j = if j.val < k then emptyNode compress emptyLeaf j.val else origF j) :
    let res := depositCarryLoop compress emptyLeaf n curF (appendPathPrefix compress emptyLeaf n origF leaf k) k
    res.2.2 = carryLevel d n ∧
    res.2.1 = appendPathPrefix compress emptyLeaf n origF leaf (carryLevel d n) ∧
    (∀ j : Fin d, res.1 j =
      if j.val < carryLevel d n then emptyNode compress emptyLeaf j.val else origF j) := by
  unfold depositCarryLoop
  split_ifs with hlt hb
  · have hstep : compress (curF ⟨k, hlt⟩) (appendPathPrefix compress emptyLeaf n origF leaf k) =
        appendPathPrefix compress emptyLeaf n origF leaf (k + 1) := by
      have hfk : curF ⟨k, hlt⟩ = origF ⟨k, hlt⟩ := by
        simpa using hCurF ⟨k, hlt⟩
      rw [hfk]
      rw [appendPathPrefix, dif_pos hlt]
      unfold appendStep
      rw [if_pos hb]
    rw [hstep]
    apply depositCarryLoop_spec compress emptyLeaf n origF _ leaf (k + 1) (by omega)
    · intro j hj
      by_cases hje : j = k
      · subst hje; exact hb
      · exact hAllLow j (by omega)
    · intro j
      by_cases hje : j.val = k
      · rw [if_pos hje, if_pos (show j.val < k + 1 by omega), hje]
      · simp only [if_neg hje, hCurF j]
        by_cases hjlt : j.val < k
        · rw [if_pos hjlt, if_pos (by omega)]
        · rw [if_neg hjlt, if_neg (by omega)]
  · have hcEq : carryLevel d n = k :=
      carryLevel_eq_of_spec d n k (le_of_lt hlt) hAllLow (fun _ => by simpa using hb)
    rw [hcEq]
    exact ⟨rfl, rfl, hCurF⟩
  · have hkEq : k = d := by omega
    subst k
    have hcEq : carryLevel d n = d :=
      carryLevel_eq_of_spec d n d (le_refl d) hAllLow (fun h => by omega)
    rw [hcEq]
    exact ⟨rfl, rfl, hCurF⟩
termination_by d - k

private theorem depositReconstructLoop_eq_prefix {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (n : Nat) (origF f2 : Fin d → D) (leaf : D) (k : Nat)
    (hcLt : carryLevel d n < d) (hk : carryLevel d n < k) (hkLe : k ≤ d)
    (hf2 : ∀ j : Fin d, carryLevel d n < j.val → f2 j = origF j) :
    depositReconstructLoop compress emptyLeaf (n + 1) f2 k
      (appendPathPrefix compress emptyLeaf n origF leaf k) =
    appendPathPrefix compress emptyLeaf n origF leaf d := by
  by_cases hlt : k < d
  · unfold depositReconstructLoop
    rw [dif_pos hlt]
    dsimp only
    have hbitSame : bitAt (n + 1) k = bitAt n k := bitAt_succ_gt d n k hk hcLt
    have hstep :
        (if bitAt (n + 1) k then
          compress (f2 ⟨k, hlt⟩) (appendPathPrefix compress emptyLeaf n origF leaf k)
        else
          compress (appendPathPrefix compress emptyLeaf n origF leaf k) (emptyNode compress emptyLeaf k)) =
        appendPathPrefix compress emptyLeaf n origF leaf (k + 1) := by
      rw [hbitSame, hf2 ⟨k, hlt⟩ hk]
      rw [appendPathPrefix, dif_pos hlt]
      rfl
    rw [hstep]
    exact depositReconstructLoop_eq_prefix compress emptyLeaf n origF f2 leaf (k + 1) hcLt (by omega) (by omega) hf2
  · unfold depositReconstructLoop
    rw [dif_neg hlt]
    have hkd : k = d := by omega
    subst hkd
    rfl
termination_by d - k

/-- Exact equality between the Pool's `depositAppendTree` (carry + reconstruct loop) and
`incrAppend` whenever the input tree satisfies `IncrTreeValid`! -/
theorem depositAppendTree_eq_incrAppend {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D) (leaf : D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves) :
    depositAppendTree compress emptyLeaf t leaf = incrAppend compress emptyLeaf t leaf := by
  have hcarry := depositCarryLoop_spec compress emptyLeaf t.nextIdx t.frontier t.frontier leaf 0
    (Nat.zero_le d) (fun j hj => by omega) (fun j => by simp)
  dsimp only [appendPathPrefix] at hcarry
  unfold depositAppendTree
  rcases hloop : depositCarryLoop compress emptyLeaf t.nextIdx t.frontier leaf 0 with ⟨f1, carry, c⟩
  rw [hloop] at hcarry
  dsimp only at hcarry ⊢
  obtain ⟨hcEq, hcarryEq, hf1⟩ := hcarry
  subst hcEq; subst hcarryEq
  by_cases hcLt : carryLevel d t.nextIdx < d
  · rw [dif_pos hcLt]
    set f2 : Fin d → D := fun j =>
      if j.val = carryLevel d t.nextIdx then
        appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf (carryLevel d t.nextIdx)
      else f1 j
    have hfrontEq : f2 = appendNextFrontier compress emptyLeaf t.nextIdx t.frontier leaf := by
      funext j
      simp only [f2, appendNextFrontier]
      by_cases hje : j.val = carryLevel d t.nextIdx
      · rw [if_pos hje, if_pos hje, hje]
      · rw [if_neg hje, if_neg hje, hf1 j]
        by_cases hjlt : j.val < carryLevel d t.nextIdx
        · rw [if_pos hjlt, if_pos (Or.inl hjlt)]
        · rw [if_neg hjlt]
          cases hbit : bitAt t.nextIdx j.val with
          | false =>
            rw [if_pos (Or.inr rfl)]
            simpa [hbit] using hValid.2.2.2 j
          | true =>
            simp only [hjlt, Bool.true_eq_false, or_self, ↓reduceIte]
    have hreconst :
        depositReconstructLoop compress emptyLeaf (t.nextIdx + 1) f2
          (carryLevel d t.nextIdx)
          (emptyNode compress emptyLeaf (carryLevel d t.nextIdx)) =
        appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf d := by
      unfold depositReconstructLoop
      rw [dif_pos hcLt]
      dsimp only
      rw [if_pos (bitAt_succ_eq d t.nextIdx hcLt)]
      have hf2c : f2 ⟨carryLevel d t.nextIdx, hcLt⟩ =
          appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf (carryLevel d t.nextIdx) := by
        simp [f2]
      rw [hf2c]
      have hStepC :
          compress (appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf (carryLevel d t.nextIdx))
            (emptyNode compress emptyLeaf (carryLevel d t.nextIdx)) =
          appendPathPrefix compress emptyLeaf t.nextIdx t.frontier leaf (carryLevel d t.nextIdx + 1) := by
        rw [appendPathPrefix, dif_pos hcLt]
        unfold appendStep
        rw [carryLevel_false d t.nextIdx hcLt]
        simp
      rw [hStepC]
      apply depositReconstructLoop_eq_prefix compress emptyLeaf t.nextIdx t.frontier f2 leaf
        (carryLevel d t.nextIdx + 1) hcLt (by omega) (by omega)
      intro j hj
      simp only [f2]
      rw [if_neg (by omega), hf1 j, if_neg (by omega)]
    unfold incrAppend
    change ({ nextIdx := t.nextIdx + 1, root := _, frontier := f2 } : IncrTree D d) = _
    rw [hreconst, hfrontEq]
  · rw [dif_neg hcLt]
    have hcEqD : carryLevel d t.nextIdx = d := Nat.le_antisymm (carryLevel_le d t.nextIdx) (by omega)
    unfold incrAppend
    rw [hcEqD]
    congr 1
    funext j
    unfold appendNextFrontier
    rw [hcEqD, if_neg (by omega), if_pos (Or.inl j.isLt), hf1 j, if_pos (by omega)]

theorem incrTreeValid_depositAppendTree {D : Type} (compress : D → D → D) (emptyLeaf : D) {d : Nat}
    (t : IncrTree D d) (leaves : List D) (leaf : D)
    (hValid : IncrTreeValid compress emptyLeaf t leaves)
    (hCap : t.nextIdx < 2 ^ d) :
    IncrTreeValid compress emptyLeaf (depositAppendTree compress emptyLeaf t leaf) (leaves ++ [leaf]) := by
  rw [depositAppendTree_eq_incrAppend compress emptyLeaf t leaves leaf hValid]
  exact incrTreeValid_incrAppend compress emptyLeaf t leaves leaf hValid hCap

/-! ## 6. 8-Lane Depth-20 Pair Forest & Deterministic Collision-or-Multiset-Uniqueness -/

/-- Exact 7-hash binary super-tree over the 8 lane roots, matching
`pair_forest.pool_v1_pair_forest_global_root_v1` (`programs/aspis-pool/src/pair_forest.rs:343-357`). -/
def forestSuperRoot {D : Type} (compress : D → D → D) (laneRoots : Fin 8 → D) : D :=
  let l10 := compress (laneRoots ⟨0, by decide⟩) (laneRoots ⟨1, by decide⟩)
  let l11 := compress (laneRoots ⟨2, by decide⟩) (laneRoots ⟨3, by decide⟩)
  let l12 := compress (laneRoots ⟨4, by decide⟩) (laneRoots ⟨5, by decide⟩)
  let l13 := compress (laneRoots ⟨6, by decide⟩) (laneRoots ⟨7, by decide⟩)
  let l20 := compress l10 l11
  let l21 := compress l12 l13
  compress l20 l21

/-- Global commitment root of an 8-lane depth-20 pair forest `fl : Fin 8 → List D`. -/
def forestGlobalRoot {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (fl : Fin 8 → List D) : D :=
  forestSuperRoot compress (fun i => subtreeAt compress emptyLeaf 20 0 (fl i))

/-- Explicit concrete compression collision on `compress : D → D → D`. -/
def HasCompressionCollision {D : Type} (compress : D → D → D) : Prop :=
  ∃ a b c d : D, (a ≠ c ∨ b ≠ d) ∧ compress a b = compress c d

/-- Deterministic subtree binding: equal depth-`d` subtree roots imply EITHER every leaf in
`[start, start + 2^d)` agrees, OR a concrete compression collision exists. -/
theorem subtreeAt_eq_or_collision {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (d start : Nat) (l1 l2 : List D)
    (hRoot : subtreeAt compress emptyLeaf d start l1 = subtreeAt compress emptyLeaf d start l2) :
    (∀ idx, start ≤ idx → idx < start + 2 ^ d → l1.getD idx emptyLeaf = l2.getD idx emptyLeaf) ∨
    HasCompressionCollision compress := by
  induction d generalizing start with
  | zero =>
    left
    intro idx hlo hhi
    have hidx : idx = start := by simp at hhi; omega
    subst hidx
    exact hRoot
  | succ d ih =>
    unfold subtreeAt at hRoot
    by_cases hLeft : subtreeAt compress emptyLeaf d start l1 = subtreeAt compress emptyLeaf d start l2
    · by_cases hRight :
          subtreeAt compress emptyLeaf d (start + 2 ^ d) l1 =
          subtreeAt compress emptyLeaf d (start + 2 ^ d) l2
      · rcases ih start hLeft with hL | hColl
        · rcases ih (start + 2 ^ d) hRight with hR | hColl
          · left
            intro idx hlo hhi
            have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
            by_cases hmid : idx < start + 2 ^ d
            · exact hL idx hlo hmid
            · exact hR idx (by omega) (by omega)
          · exact Or.inr hColl
        · exact Or.inr hColl
      · exact Or.inr ⟨_, _, _, _, Or.inr hRight, hRoot⟩
    · exact Or.inr ⟨_, _, _, _, Or.inl hLeft, hRoot⟩

/-- Deterministic 8-lane super-tree binding: equal `forestSuperRoot` implies EITHER all 8 lane
roots are equal, OR a concrete compression collision exists. -/
theorem forestSuperRoot_eq_or_collision {D : Type} (compress : D → D → D)
    (r1 r2 : Fin 8 → D)
    (hRoot : forestSuperRoot compress r1 = forestSuperRoot compress r2) :
    (∀ i : Fin 8, r1 i = r2 i) ∨ HasCompressionCollision compress := by
  unfold forestSuperRoot at hRoot
  -- Split top compression
  by_cases h20 :
      compress (compress (r1 ⟨0, by decide⟩) (r1 ⟨1, by decide⟩))
               (compress (r1 ⟨2, by decide⟩) (r1 ⟨3, by decide⟩)) =
      compress (compress (r2 ⟨0, by decide⟩) (r2 ⟨1, by decide⟩))
               (compress (r2 ⟨2, by decide⟩) (r2 ⟨3, by decide⟩))
  · by_cases h21 :
        compress (compress (r1 ⟨4, by decide⟩) (r1 ⟨5, by decide⟩))
                 (compress (r1 ⟨6, by decide⟩) (r1 ⟨7, by decide⟩)) =
        compress (compress (r2 ⟨4, by decide⟩) (r2 ⟨5, by decide⟩))
                 (compress (r2 ⟨6, by decide⟩) (r2 ⟨7, by decide⟩))
    · by_cases h10 : compress (r1 ⟨0, by decide⟩) (r1 ⟨1, by decide⟩) =
                     compress (r2 ⟨0, by decide⟩) (r2 ⟨1, by decide⟩)
      · by_cases h11 : compress (r1 ⟨2, by decide⟩) (r1 ⟨3, by decide⟩) =
                       compress (r2 ⟨2, by decide⟩) (r2 ⟨3, by decide⟩)
        · by_cases h12 : compress (r1 ⟨4, by decide⟩) (r1 ⟨5, by decide⟩) =
                         compress (r2 ⟨4, by decide⟩) (r2 ⟨5, by decide⟩)
          · by_cases h13 : compress (r1 ⟨6, by decide⟩) (r1 ⟨7, by decide⟩) =
                           compress (r2 ⟨6, by decide⟩) (r2 ⟨7, by decide⟩)
            · by_cases h0 : r1 ⟨0, by decide⟩ = r2 ⟨0, by decide⟩
              · by_cases h1 : r1 ⟨1, by decide⟩ = r2 ⟨1, by decide⟩
                · by_cases h2 : r1 ⟨2, by decide⟩ = r2 ⟨2, by decide⟩
                  · by_cases h3 : r1 ⟨3, by decide⟩ = r2 ⟨3, by decide⟩
                    · by_cases h4 : r1 ⟨4, by decide⟩ = r2 ⟨4, by decide⟩
                      · by_cases h5 : r1 ⟨5, by decide⟩ = r2 ⟨5, by decide⟩
                        · by_cases h6 : r1 ⟨6, by decide⟩ = r2 ⟨6, by decide⟩
                          · by_cases h7 : r1 ⟨7, by decide⟩ = r2 ⟨7, by decide⟩
                            · left
                              intro ⟨i, hi⟩
                              interval_cases i <;> assumption
                            · exact Or.inr ⟨_, _, _, _, Or.inr h7, h13⟩
                          · exact Or.inr ⟨_, _, _, _, Or.inl h6, h13⟩
                        · exact Or.inr ⟨_, _, _, _, Or.inr h5, h12⟩
                      · exact Or.inr ⟨_, _, _, _, Or.inl h4, h12⟩
                    · exact Or.inr ⟨_, _, _, _, Or.inr h3, h11⟩
                  · exact Or.inr ⟨_, _, _, _, Or.inl h2, h11⟩
                · exact Or.inr ⟨_, _, _, _, Or.inr h1, h10⟩
              · exact Or.inr ⟨_, _, _, _, Or.inl h0, h10⟩
            · exact Or.inr ⟨_, _, _, _, Or.inr h13, h21⟩
          · exact Or.inr ⟨_, _, _, _, Or.inl h12, h21⟩
        · exact Or.inr ⟨_, _, _, _, Or.inr h11, h20⟩
      · exact Or.inr ⟨_, _, _, _, Or.inl h10, h20⟩
    · exact Or.inr ⟨_, _, _, _, Or.inr h21, hRoot⟩
  · exact Or.inr ⟨_, _, _, _, Or.inl h20, hRoot⟩

/-- Non-empty leaves of a single lane within capacity `2^20` (symbolic; never allocates a
`2^20`-element list). -/
def laneNonEmptyLeaves {D : Type} [DecidableEq D] (emptyLeaf : D) (leaves : List D) : List D :=
  (leaves.take (2 ^ 20)).filter (fun x => decide (x ≠ emptyLeaf))

/-- Non-empty leaves of the 8-lane forest across lanes `0..7`, as a `Multiset D`. -/
def forestNonEmptyLeafMultiset {D : Type} [DecidableEq D] (emptyLeaf : D)
    (fl : Fin 8 → List D) : Multiset D :=
  Multiset.ofList ((List.finRange 8).flatMap (fun i => laneNonEmptyLeaves emptyLeaf (fl i)))

private theorem take_filter_eq_of_getD_eq {D : Type} [DecidableEq D] (emptyLeaf : D) :
    ∀ (N : Nat) (l1 l2 : List D),
      (∀ idx < N, l1.getD idx emptyLeaf = l2.getD idx emptyLeaf) →
      (l1.take N).filter (fun x => decide (x ≠ emptyLeaf)) =
        (l2.take N).filter (fun x => decide (x ≠ emptyLeaf))
  | 0, _, _, _ => by simp
  | N + 1, [], [], _ => by simp
  | N + 1, a :: l1, [], h => by
    have h0 : a = emptyLeaf := by simpa [List.getD] using h 0 (Nat.zero_lt_succ N)
    rw [h0]
    simp only [List.take_succ_cons, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.take_nil, List.filter_nil]
    simpa [List.take_nil, List.filter_nil] using take_filter_eq_of_getD_eq emptyLeaf N l1 [] (fun idx hlt => by
      simpa [List.getD] using h (idx + 1) (Nat.succ_lt_succ hlt))
  | N + 1, [], b :: l2, h => by
    have h0 : b = emptyLeaf := (show emptyLeaf = b by simpa [List.getD] using h 0 (Nat.zero_lt_succ N)).symm
    rw [h0]
    simp only [List.take_nil, List.filter_nil, List.take_succ_cons, List.filter_cons, ne_eq,
      not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    simpa [List.take_nil, List.filter_nil] using take_filter_eq_of_getD_eq emptyLeaf N [] l2 (fun idx hlt => by
      simpa [List.getD] using h (idx + 1) (Nat.succ_lt_succ hlt))
  | N + 1, a :: l1, b :: l2, h => by
    have h0 : a = b := by simpa [List.getD] using h 0 (Nat.zero_lt_succ N)
    subst h0
    simp only [List.take_succ_cons, List.filter_cons]
    have htail := take_filter_eq_of_getD_eq emptyLeaf N l1 l2 (fun idx hlt => by
      simpa [List.getD] using h (idx + 1) (Nat.succ_lt_succ hlt))
    rw [htail]

/-- When no inserted leaf equals `emptyLeaf` and every lane has length `≤ 2^20`, the non-empty
leaf multiset equals the exact multiset of all inserted leaves across the 8 lanes! -/
theorem forestNonEmptyLeafMultiset_eq_inserted {D : Type} [DecidableEq D] (emptyLeaf : D)
    (fl : Fin 8 → List D)
    (hCap : ∀ i : Fin 8, (fl i).length ≤ 2 ^ 20)
    (hNe : ∀ i : Fin 8, ∀ x ∈ fl i, x ≠ emptyLeaf) :
    forestNonEmptyLeafMultiset emptyLeaf fl =
      Multiset.ofList ((List.finRange 8).flatMap fl) := by
  unfold forestNonEmptyLeafMultiset
  congr 1
  apply List.flatMap_congr
  intro i _
  unfold laneNonEmptyLeaves
  rw [List.take_of_length_le (hCap i)]
  exact List.filter_eq_self.mpr (fun x hx => decide_eq_true (hNe i x hx))

/-- **THEOREM (Forest Root Determines Leaf Vector & Leaf Multiset up to Poseidon2 Collision)**:
If two 8-lane depth-20 pair forests `fl1` and `fl2` have the same `forestGlobalRoot`, then EITHER:
1. Every lane `i : Fin 8` and every slot `idx < 2^20` has identical leaf
   `(fl1 i).getD idx emptyLeaf = (fl2 i).getD idx emptyLeaf` — hence identical `Multiset` of
   non-empty leaves (`forestNonEmptyLeafMultiset`), OR
2. There exists a concrete `compress` collision (`HasCompressionCollision compress`). -/
theorem forest_root_determines_leaves_or_collision {D : Type} [DecidableEq D]
    (compress : D → D → D) (emptyLeaf : D)
    (fl1 fl2 : Fin 8 → List D)
    (hRoot : forestGlobalRoot compress emptyLeaf fl1 = forestGlobalRoot compress emptyLeaf fl2) :
    ((∀ (i : Fin 8) (idx : Nat), idx < 2 ^ 20 →
        (fl1 i).getD idx emptyLeaf = (fl2 i).getD idx emptyLeaf) ∧
      forestNonEmptyLeafMultiset emptyLeaf fl1 = forestNonEmptyLeafMultiset emptyLeaf fl2) ∨
    HasCompressionCollision compress := by
  rcases forestSuperRoot_eq_or_collision compress
      (fun i => subtreeAt compress emptyLeaf 20 0 (fl1 i))
      (fun i => subtreeAt compress emptyLeaf 20 0 (fl2 i)) hRoot with hLanes | hColl
  · have hEach : ∀ i : Fin 8,
        (∀ idx, idx < 2 ^ 20 → (fl1 i).getD idx emptyLeaf = (fl2 i).getD idx emptyLeaf) ∨
        HasCompressionCollision compress := by
      intro i
      rcases subtreeAt_eq_or_collision compress emptyLeaf 20 0 (fl1 i) (fl2 i) (hLanes i) with hEq | hC
      · exact Or.inl (fun idx hlt => hEq idx (Nat.zero_le _) (by simpa using hlt))
      · exact Or.inr hC
    by_cases hAll : ∀ i : Fin 8, ∀ idx, idx < 2 ^ 20 →
        (fl1 i).getD idx emptyLeaf = (fl2 i).getD idx emptyLeaf
    · left
      refine ⟨hAll, ?_⟩
      unfold forestNonEmptyLeafMultiset
      congr 1
      apply List.flatMap_congr
      intro i _
      exact take_filter_eq_of_getD_eq emptyLeaf (2 ^ 20) (fl1 i) (fl2 i) (hAll i)
    · right
      have hex : ∃ i : Fin 8, ¬ ∀ idx, idx < 2 ^ 20 →
          (fl1 i).getD idx emptyLeaf = (fl2 i).getD idx emptyLeaf := by
        by_contra hno
        apply hAll
        intro i idx hlt
        by_contra hne
        exact hno ⟨i, fun h => hne (h idx hlt)⟩
      obtain ⟨i, hi⟩ := hex
      exact (hEach i).resolve_left hi
  · exact Or.inr hColl

/-! ## 7. Depth-24 Note Membership Path Extraction (Pair Leaf + 20 Lane Levels + 3 Super Levels) -/

/-- Exact binary Merkle path fold matching `R0P.merkleRoot` (`path level = (isRight, sibling)`). -/
def merkleStep {D : Type} (compress : D → D → D) (cur : D) (isRight : Bool) (sib : D) : D :=
  if isRight then compress sib cur else compress cur sib

def merklePathFold {D : Type} (compress : D → D → D) (leaf : D) :
    (d : Nat) → (Fin d → Bool × D) → D
  | 0, _ => leaf
  | d + 1, path =>
    let cur := merklePathFold compress leaf d (fun i => path i.castSucc)
    merkleStep compress cur (path ⟨d, Nat.lt_succ_self d⟩).1 (path ⟨d, Nat.lt_succ_self d⟩).2

theorem merklePath_in_subtree_or_collision {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (d start : Nat) (leaves : List D) (leaf : D) (path : Fin d → Bool × D)
    (hRoot : merklePathFold compress leaf d path = subtreeAt compress emptyLeaf d start leaves) :
    (∃ idx, start ≤ idx ∧ idx < start + 2 ^ d ∧ leaf = leaves.getD idx emptyLeaf) ∨
    HasCompressionCollision compress := by
  induction d generalizing start with
  | zero =>
    left
    exact ⟨start, le_refl _, by simp, hRoot⟩
  | succ d ih =>
    unfold merklePathFold merkleStep at hRoot
    unfold subtreeAt at hRoot
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hdir : (path ⟨d, Nat.lt_succ_self d⟩).1 with
    | false =>
      simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hRoot
      by_cases hLeft :
          merklePathFold compress leaf d (fun i => path i.castSucc) =
          subtreeAt compress emptyLeaf d start leaves
      · rcases ih start (fun i => path i.castSucc) hLeft with ⟨idx, hlo, hhi, heq⟩ | hColl
        · exact Or.inl ⟨idx, hlo, by omega, heq⟩
        · exact Or.inr hColl
      · exact Or.inr ⟨_, _, _, _, Or.inl hLeft, hRoot⟩
    | true =>
      simp only [hdir, ↓reduceIte] at hRoot
      by_cases hRight :
          merklePathFold compress leaf d (fun i => path i.castSucc) =
          subtreeAt compress emptyLeaf d (start + 2 ^ d) leaves
      · rcases ih (start + 2 ^ d) (fun i => path i.castSucc) hRight with ⟨idx, hlo, hhi, heq⟩ | hColl
        · exact Or.inl ⟨idx, by omega, by omega, heq⟩
        · exact Or.inr hColl
      · exact Or.inr ⟨_, _, _, _, Or.inr hRight, hRoot⟩

/-- One-step peel of `merkleStep` against a binary `compress l r`: either the active child
matches `l` (when `isRight = false`) or `r` (when `isRight = true`), or a collision exists. -/
private theorem merkleStep_peel {D : Type} (compress : D → D → D)
    (cur sib l r : D) (isRight : Bool)
    (h : merkleStep compress cur isRight sib = compress l r) :
    ((isRight = false ∧ cur = l) ∨ (isRight = true ∧ cur = r)) ∨
    HasCompressionCollision compress := by
  unfold merkleStep at h
  cases isRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases heq : cur = l
    · exact Or.inl (Or.inl ⟨rfl, heq⟩)
    · exact Or.inr ⟨cur, sib, l, r, Or.inl heq, h⟩
  | true =>
    simp only [↓reduceIte] at h
    by_cases heq : cur = r
    · exact Or.inl (Or.inr ⟨rfl, heq⟩)
    · exact Or.inr ⟨sib, cur, l, r, Or.inr heq, h⟩

/-- **THEOREM (Depth-24 Note Membership Path in Forest)**:
If a note commitment `note` has a valid depth-24 Merkle path `path` to
`forestGlobalRoot compress (compress zero zero) fl`, then EITHER `note` is the left or right child
of the pair leaf at some slot `(lane, idx)` with `idx < 2^20`, OR a concrete `compress` collision
exists! -/
theorem merkle_path_24_in_forest_or_collision {D : Type} (compress : D → D → D) (zero : D)
    (fl : Fin 8 → List D)
    (note : D) (path : Fin 24 → Bool × D)
    (hRoot : merklePathFold compress note 24 path =
      forestGlobalRoot compress (compress zero zero) fl) :
    (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
        (∃ sib, compress note sib = (fl lane).getD idx (compress zero zero) ∨
                compress sib note = (fl lane).getD idx (compress zero zero))) ∨
    HasCompressionCollision compress := by
  let p23 : Fin 23 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p22 : Fin 22 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p21 : Fin 21 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let p1 : Fin 1 → Bool × D := fun i => path ⟨i.val, by omega⟩
  let pairLeaf := merklePathFold compress note 1 p1
  let laneRoot := merklePathFold compress note 21 p21
  have h21_eq : laneRoot =
      merklePathFold compress pairLeaf 20 (fun i => path ⟨i.val + 1, by omega⟩) := by
    have hshift : ∀ k (hk : k ≤ 20),
        merklePathFold compress note (k + 1) (fun i => path ⟨i.val, by omega⟩) =
        merklePathFold compress pairLeaf k (fun i => path ⟨i.val + 1, by omega⟩) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold merklePathFold
        have hprev : (fun i : Fin (k + 1) => path ⟨i.castSucc.val, by omega⟩) =
            (fun i : Fin (k + 1) => path ⟨i.val, by omega⟩) := rfl
        have hprev2 : (fun i : Fin k => path ⟨i.castSucc.val + 1, by omega⟩) =
            (fun i : Fin k => path ⟨i.val + 1, by omega⟩) := rfl
        rw [hprev, hprev2, ih (by omega)]
    exact hshift 20 (le_refl 20)
  have h24_step : merkleStep compress (merklePathFold compress note 23 p23)
      (path ⟨23, by decide⟩).1 (path ⟨23, by decide⟩).2 =
      forestGlobalRoot compress (compress zero zero) fl := hRoot
  have hSuper : (∃ lane : Fin 8,
      laneRoot = subtreeAt compress (compress zero zero) 20 0 (fl lane)) ∨
      HasCompressionCollision compress := by
    unfold forestGlobalRoot forestSuperRoot at h24_step
    rcases merkleStep_peel compress _ _ _ _ _ h24_step with (⟨_, hL2⟩ | ⟨_, hR2⟩) | hC
    · rcases merkleStep_peel compress (merklePathFold compress note 22 p22)
          (path ⟨22, by decide⟩).2 _ _ (path ⟨22, by decide⟩).1 hL2 with (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel compress laneRoot (path ⟨21, by decide⟩).2 _ _ (path ⟨21, by decide⟩).1 hL1
          with (⟨_, h0⟩ | ⟨_, h1⟩) | hC
        · exact Or.inl ⟨⟨0, by decide⟩, h0⟩
        · exact Or.inl ⟨⟨1, by decide⟩, h1⟩
        · exact Or.inr hC
      · rcases merkleStep_peel compress laneRoot (path ⟨21, by decide⟩).2 _ _ (path ⟨21, by decide⟩).1 hR1
          with (⟨_, h2⟩ | ⟨_, h3⟩) | hC
        · exact Or.inl ⟨⟨2, by decide⟩, h2⟩
        · exact Or.inl ⟨⟨3, by decide⟩, h3⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · rcases merkleStep_peel compress (merklePathFold compress note 22 p22)
          (path ⟨22, by decide⟩).2 _ _ (path ⟨22, by decide⟩).1 hR2 with (⟨_, hL1⟩ | ⟨_, hR1⟩) | hC
      · rcases merkleStep_peel compress laneRoot (path ⟨21, by decide⟩).2 _ _ (path ⟨21, by decide⟩).1 hL1
          with (⟨_, h4⟩ | ⟨_, h5⟩) | hC
        · exact Or.inl ⟨⟨4, by decide⟩, h4⟩
        · exact Or.inl ⟨⟨5, by decide⟩, h5⟩
        · exact Or.inr hC
      · rcases merkleStep_peel compress laneRoot (path ⟨21, by decide⟩).2 _ _ (path ⟨21, by decide⟩).1 hR1
          with (⟨_, h6⟩ | ⟨_, h7⟩) | hC
        · exact Or.inl ⟨⟨6, by decide⟩, h6⟩
        · exact Or.inl ⟨⟨7, by decide⟩, h7⟩
        · exact Or.inr hC
      · exact Or.inr hC
    · exact Or.inr hC
  rcases hSuper with ⟨lane, hLane⟩ | hColl
  · rw [h21_eq] at hLane
    rcases merklePath_in_subtree_or_collision compress (compress zero zero) 20 0 (fl lane) pairLeaf
        (fun i => path ⟨i.val + 1, by omega⟩) hLane with ⟨idx, _, hlt, hPairEq⟩ | hColl
    · left
      refine ⟨lane, idx, by simpa using hlt, (path ⟨0, by decide⟩).2, ?_⟩
      change merkleStep compress note (path ⟨0, by decide⟩).1 (path ⟨0, by decide⟩).2 = _ at hPairEq
      unfold merkleStep at hPairEq
      cases hb0 : (path ⟨0, by decide⟩).1
      · rw [hb0] at hPairEq; exact Or.inl (by simpa using hPairEq)
      · rw [hb0] at hPairEq; exact Or.inr (by simpa using hPairEq)
    · exact Or.inr hColl
  · exact Or.inr hColl

/-! ## 8. Named Computational Poseidon2 Collision Resistance (Adopted 9 Dec 2026) -/

/-- Digest space cardinality of Aspis Poseidon2 over M31: 8 limbs in `GF(2^31 - 1)`. -/
def poseidon2DigestCard : Nat := (2 ^ 31 - 1) ^ 8

/-- Explicit generic birthday collision bound for `Q_P` Poseidon2 compression evaluations
over `poseidon2DigestCard = (2^31 - 1)^8`:
`poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8)`. -/
def poseidon2BirthdayBound (Q_P : Nat) : ℚ :=
  ((Q_P : ℚ) ^ 2) / (2 * (poseidon2DigestCard : ℚ))

theorem poseidon2DigestCard_mul_two_ge : 2 ^ 248 ≤ 2 * poseidon2DigestCard := by
  unfold poseidon2DigestCard
  norm_num

/-- Clean power-of-two upper bound: `Q_P^2 / (2 * (2^31 - 1)^8) ≤ Q_P^2 / 2^248` for all `Q_P`. -/
theorem poseidon2BirthdayBound_le_pow248 (Q_P : Nat) :
    poseidon2BirthdayBound Q_P ≤ ((Q_P : ℚ) ^ 2) / (2 : ℚ) ^ 248 := by
  unfold poseidon2BirthdayBound
  have h1 : (2 : ℚ) ^ 248 ≤ 2 * (poseidon2DigestCard : ℚ) := by
    exact_mod_cast poseidon2DigestCard_mul_two_ge
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h1

/-- At the D4 query range `Q_P ≤ 2^100`, the Poseidon2 birthday term is at most `Q_P / 2^148`
(48 bits of headroom below the 100-bit D4 target `Q_P / 2^100`)! -/
theorem poseidon2BirthdayBound_le_linear_148 (Q_P : Nat) (hQ : Q_P ≤ 2 ^ 100) :
    poseidon2BirthdayBound Q_P ≤ (Q_P : ℚ) / (2 : ℚ) ^ 148 := by
  calc poseidon2BirthdayBound Q_P
      ≤ ((Q_P : ℚ) ^ 2) / (2 : ℚ) ^ 248 := poseidon2BirthdayBound_le_pow248 Q_P
    _ = ((Q_P : ℚ) * (Q_P : ℚ)) / ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 148) := by ring
    _ ≤ ((2 : ℚ) ^ 100 * (Q_P : ℚ)) / ((2 : ℚ) ^ 100 * (2 : ℚ) ^ 148) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hQq : (Q_P : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQ
        exact mul_le_mul_of_nonneg_right hQq (Nat.cast_nonneg _)
    _ = (Q_P : ℚ) / (2 : ℚ) ^ 148 := by
        have hne : (2 : ℚ) ^ 100 ≠ 0 := by positivity
        field_simp [hne]

/-- **ADOPTED COMPUTATIONAL ASSUMPTION (Poseidon2 Collision Resistance, 9 Dec 2026)**:
Parameterised by an abstract probability-mass measure `prob : (Ω → Prop) → ℚ` over an experiment
space `Ω` (monotone in events), a query-bounded adversary/experiment with budget `Q_P` Poseidon2
compression evaluations (`advOut : Ω → Option (D × D × D × D)` extracting a candidate collision pair
whenever the experiment encounters one), and an explicit numeric bound `ε_P2 : Nat → ℚ`:
the probability that the query-bounded experiment finds a distinct pair `(a, b) ≠ (c, d)` with
`compress a b = compress c d` is at most `ε_P2 Q_P`.

Note: NEVER assumed for unbounded adversaries; `Q_P` and `ε_P2 Q_P` (typically
`poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8) ≤ Q_P^2 / 2^248`) are ALWAYS explicit! -/
def Poseidon2CRBound {Ω D : Type}
    (prob : (Ω → Prop) → ℚ)
    (compress : D → D → D)
    (Q_P : Nat) (ε_P2 : Nat → ℚ)
    (collFound : Ω → Prop) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ ω, collFound ω → HasCompressionCollision compress) ∧
  prob collFound ≤ ε_P2 Q_P

/-- Computational forest-binding corollary: in any experiment where an explicit collision extractor
turns any conflicting forest pair `(fl1 ω, fl2 ω)` with equal `forestGlobalRoot` into `collFound ω`
(with `Poseidon2CRBound prob compress Q_P ε_P2 collFound`), the probability that `fl1 ω` and `fl2 ω`
have the same global root yet different non-empty leaf multisets is at most `ε_P2 Q_P`! -/
theorem forest_multiset_binding_prob_bound {Ω D : Type} [DecidableEq D]
    (prob : (Ω → Prop) → ℚ) (compress : D → D → D) (emptyLeaf : D)
    (Q_P : Nat) (ε_P2 : Nat → ℚ)
    (fl1 fl2 : Ω → Fin 8 → List D)
    (collFound : Ω → Prop)
    (hCR : Poseidon2CRBound prob compress Q_P ε_P2 collFound)
    (hExtract : ∀ ω,
      forestGlobalRoot compress emptyLeaf (fl1 ω) = forestGlobalRoot compress emptyLeaf (fl2 ω) →
      forestNonEmptyLeafMultiset emptyLeaf (fl1 ω) ≠ forestNonEmptyLeafMultiset emptyLeaf (fl2 ω) →
      collFound ω) :
    prob (fun ω =>
      forestGlobalRoot compress emptyLeaf (fl1 ω) = forestGlobalRoot compress emptyLeaf (fl2 ω) ∧
      forestNonEmptyLeafMultiset emptyLeaf (fl1 ω) ≠ forestNonEmptyLeafMultiset emptyLeaf (fl2 ω)) ≤
    ε_P2 Q_P := by
  exact le_trans (hCR.1 _ _ (fun ω ⟨hEq, hNe⟩ => hExtract ω hEq hNe)) hCR.2.2

/-- Note: by `forest_root_determines_leaves_or_collision`, `HasCompressionCollision compress` holds
deterministically on EVERY `ω` where `forestGlobalRoot (fl1 ω) = forestGlobalRoot (fl2 ω)` and
`forestNonEmptyLeafMultiset (fl1 ω) ≠ forestNonEmptyLeafMultiset (fl2 ω)`! -/
theorem conflicting_forests_imply_collision {D : Type} [DecidableEq D]
    (compress : D → D → D) (emptyLeaf : D) (fl1 fl2 : Fin 8 → List D)
    (hRoot : forestGlobalRoot compress emptyLeaf fl1 = forestGlobalRoot compress emptyLeaf fl2)
    (hNe : forestNonEmptyLeafMultiset emptyLeaf fl1 ≠ forestNonEmptyLeafMultiset emptyLeaf fl2) :
    HasCompressionCollision compress :=
  (forest_root_determines_leaves_or_collision compress emptyLeaf fl1 fl2 hRoot).resolve_left
    (fun h => hNe h.2)

#print axioms incrTreeValid_empty
#print axioms incrTreeValid_incrAppend
#print axioms incrTreeValid_of_terminal_append
#print axioms incrTreeValid_depositAppendTree
#print axioms forest_root_determines_leaves_or_collision
#print axioms merkle_path_24_in_forest_or_collision
#print axioms poseidon2BirthdayBound_le_pow248
#print axioms poseidon2BirthdayBound_le_linear_148
#print axioms forest_multiset_binding_prob_bound

end AspisE2E.MerkleForest
end

