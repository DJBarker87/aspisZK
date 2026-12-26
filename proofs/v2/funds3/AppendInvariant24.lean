import funds3.Poseidon24Match

/-!
# V2-PIN-2 `append_one_24_pool` Frontier Loop Invariant and Verifier Afterstate Correspondence

Closes Item (3) of `docs/v2-128/FUNDS2.md` against pinned `AspisV2Pool/Funs.lean`
(`19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b`, `V2-PIN-2`) and
the `f5w24` AIR validation spec (`P7/Validation.lean`, `P6/Lanes.lean`):

1. Defines the 20-level binary incremental Merkle tree frontier invariant
   `FrontierInv compress emptyLeaf leaves root frontier`:
   - `leaves.length ≤ 2 ^ 20`,
   - `root = subtreeAt compress emptyLeaf 20 0 leaves`,
   - for each `j < 20`:
     `frontier j = if leaves.length.testBit j then subtreeAt ... j ((leaves.length / 2^(j+1)) * 2^(j+1)) leaves else emptyNode ... j`.
2. Proves the abstract 20-level append-chain correspondence (`appendChain_eq_subtreeAt`)
   and frontier preservation (`frontierInv_append_step`) parameterized over any `(compress, emptyLeaf)`.
3. Unfolds pinned `AspisV2Pool.pair_forest_w24.append_one_24_pool` and
   `AspisV2Pool.pair_forest_w24.append_one_24_pool_loop` using `aeneas_loop_spec`,
   `poolCompressMatches24_proved`, and `pair_empty_roots_24_eq_emptyNode`, proving:
   - `append_one_24_pool_preserves_invariant`: if `TreeFrontierInv24 leaves tree` and
     `append_one_24_pool tree leaf = .ok (.Ok tree')`, then
     `TreeFrontierInv24 (leaves ++ [digest24OfArray leaf]) tree'` (in particular
     `digest24OfArray tree'.root = subtreeAt poseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [digest24OfArray leaf])`
     and `tree'.next_leaf_index.val = leaves.length + 1`).
4. Proves the **verifier afterstate append correspondence** (`verifier_afterstate_preserves_invariant`):
   for any `V2.Sound.IOP.Payment.Public` `u` with `validate u = some s`, if
   `FrontierInv poseidon24Ops.nodeCompress zeroDigest24 leaves u.current u.frontier`,
   and the verifier's 20-level append chain (blocks `34..53` starting from `pairLeaf`)
   computes `s.nextRoot = appendChain ... s.appendIndex s.frontier pairLeaf 20` and
   (when `carry s < 20`) `s.after (carry s) = appendChain ... s.appendIndex s.frontier pairLeaf (carry s)`,
   then `FrontierInv poseidon24Ops.nodeCompress zeroDigest24 (leaves ++ [pairLeaf]) s.nextRoot s.after`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false

namespace V2.Funds3.AppendInvariant24

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24
open V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match

/-! ## 1. Arithmetic Helpers for Binary Tree Blocks and Binary Increment (`n + 1`) -/

/-- Smallest `j < 20` with `n.testBit j = false`, or `20` if all bits `0..19` are set.
Matches `V2.Sound.IOP.Payment.carry` (`P6/Lanes.lean`). -/
def carryOf (n : Nat) : Nat :=
  ((List.range 20).find? (fun j => !(n.testBit j))).getD 20

private theorem find?_range_eq_some_iff (m : Nat) (p : Nat → Bool) (k : Nat) :
    (List.range m).find? p = some k ↔ k < m ∧ p k = true ∧ ∀ j < k, p j = false := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    cases hFind : (List.range m).find? p with
    | some r =>
      have ⟨hrm, hpr, hlow⟩ := (ih r).mp hFind
      simp only [Option.some_or]
      constructor
      · intro h
        have hrk : r = k := Option.some.inj h
        subst hrk
        exact ⟨Nat.lt_succ_of_lt hrm, hpr, hlow⟩
      · rintro ⟨_, hpk, hlowK⟩
        have hEq : r = k := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have := hlowK r hlt; rw [hpr] at this; exact Bool.false_ne_true this.symm
          · have := hlow k hgt; rw [hpk] at this; exact Bool.false_ne_true this.symm
        rw [hEq]
    | none =>
      have hNone : ∀ j < m, p j = false := by
        intro j hjm
        have hmem : j ∈ List.range m := List.mem_range.mpr hjm
        exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFind j hmem)
      simp only [Option.none_or, List.find?_cons, List.find?_nil]
      by_cases hpm : p m = true
      · simp only [hpm]
        constructor
        · intro h
          have hmk : m = k := Option.some.inj h
          subst hmk
          exact ⟨Nat.lt_succ_self m, hpm, hNone⟩
        · rintro ⟨hk, hpk, hlowK⟩
          have hmk : m = k := by
            by_contra hne
            have hlt : k < m := by omega
            have := hNone k hlt; rw [hpk] at this; exact Bool.false_ne_true this.symm
          rw [hmk]
      · have hpmF : p m = false := Bool.eq_false_iff.mpr hpm
        simp only [hpmF]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨hk, hpk, _⟩
          have hlt : k < m ∨ k = m := by omega
          rcases hlt with h1 | rfl
          · exfalso; have := hNone k h1; rw [hpk] at this; exact Bool.false_ne_true this.symm
          · exfalso; rw [hpmF] at hpk; exact Bool.false_ne_true hpk

private theorem carryOf_spec (n : Nat) :
    carryOf n ≤ 20 ∧
    (∀ j < carryOf n, n.testBit j = true) ∧
    (carryOf n < 20 → n.testBit (carryOf n) = false) := by
  unfold carryOf
  cases hFind : (List.range 20).find? (fun j => !(n.testBit j)) with
  | some c =>
    have ⟨hc20, hpc, hlow⟩ := (find?_range_eq_some_iff 20 (fun j => !(n.testBit j)) c).mp hFind
    simp only [Option.getD_some]
    refine ⟨Nat.le_of_lt hc20, ?_, ?_⟩
    · intro j hj
      have h1 := hlow j hj
      cases hb : n.testBit j <;> simp [hb] at h1 ⊢
    · intro _
      cases hb : n.testBit c <;> simp [hb] at hpc ⊢
  | none =>
    simp only [Option.getD_none]
    refine ⟨le_refl 20, ?_, fun h => absurd h (Nat.lt_irrefl 20)⟩
    intro j hj
    have h1 := List.find?_eq_none.mp hFind j (List.mem_range.mpr hj)
    cases hb : n.testBit j <;> simp [hb] at h1 ⊢

theorem carryOf_unique (n c : Nat) (hc : c ≤ 20)
    (hBelow : ∀ j < c, n.testBit j = true)
    (hAt : c < 20 → n.testBit c = false) :
    carryOf n = c := by
  obtain ⟨hc', hBelow', hAt'⟩ := carryOf_spec n
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hAt' (by omega)
    have h2 := hBelow (carryOf n) hlt
    rw [h1] at h2; exact Bool.false_ne_true h2
  · have h1 := hAt (by omega)
    have h2 := hBelow' c hgt
    rw [h1] at h2; exact Bool.false_ne_true h2

theorem testBit_iff_div_mod (n j : Nat) :
    n.testBit j = true ↔ (n / 2 ^ j) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ j) % 2 with
  | zero => simp
  | succ k =>
    have hk : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0 : k = 0 := by omega
    subst hk0; simp

theorem testBit_false_iff_div_mod (n j : Nat) :
    n.testBit j = false ↔ (n / 2 ^ j) % 2 = 0 := by
  have hMod : (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 := by omega
  have hT := testBit_iff_div_mod n j
  cases hb : n.testBit j <;> simp [hb] at hT ⊢ <;> omega

theorem blockStart_succ_eq_of_testBit_false (n j : Nat) (h : n.testBit j = false) :
    (n / 2 ^ (j + 1)) * 2 ^ (j + 1) = (n / 2 ^ j) * 2 ^ j := by
  have hEven : (n / 2 ^ j) % 2 = 0 := (testBit_false_iff_div_mod n j).mp h
  have hDiv : n / 2 ^ (j + 1) = (n / 2 ^ j) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hDiv, Nat.pow_succ]
  have h2 : ((n / 2 ^ j) / 2) * 2 = n / 2 ^ j := by omega
  calc (n / 2 ^ j) / 2 * (2 ^ j * 2)
      = ((n / 2 ^ j) / 2 * 2) * 2 ^ j := by ring
    _ = (n / 2 ^ j) * 2 ^ j := by rw [h2]

theorem blockStart_succ_add_eq_of_testBit_true (n j : Nat) (h : n.testBit j = true) :
    (n / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j = (n / 2 ^ j) * 2 ^ j := by
  have hOdd : (n / 2 ^ j) % 2 = 1 := (testBit_iff_div_mod n j).mp h
  have hDiv : n / 2 ^ (j + 1) = (n / 2 ^ j) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hDiv, Nat.pow_succ]
  have h2 : ((n / 2 ^ j) / 2) * 2 + 1 = n / 2 ^ j := by omega
  calc (n / 2 ^ j) / 2 * (2 ^ j * 2) + 2 ^ j
      = ((n / 2 ^ j) / 2 * 2 + 1) * 2 ^ j := by ring
    _ = (n / 2 ^ j) * 2 ^ j := by rw [h2]

private theorem mod_pow_eq_all_ones_of_bits_true (n c : Nat)
    (hBelow : ∀ j < c, n.testBit j = true) :
    n % 2 ^ c = 2 ^ c - 1 := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    have hModC : n % 2 ^ c = 2 ^ c - 1 := ih (fun j hj => hBelow j (Nat.lt_succ_of_lt hj))
    have hBitC : (n / 2 ^ c) % 2 = 1 := (testBit_iff_div_mod n c).mp (hBelow c (Nat.lt_succ_self c))
    have hPow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    have hPos : 0 < 2 ^ c := Nat.pow_pos (by decide)
    have hSplit : n % (2 ^ c * 2) = n % 2 ^ c + 2 ^ c * ((n / 2 ^ c) % 2) := Nat.mod_mul
    rw [hPow, hSplit, hModC, hBitC]
    omega

theorem succ_div_pow_eq_of_gt_carry {n c k : Nat}
    (hBelow : ∀ j < c, n.testBit j = true) (hAt : n.testBit c = false) (hk : c < k) :
    (n + 1) / 2 ^ k = n / 2 ^ k := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hBitC : (n / 2 ^ c) % 2 = 0 := (testBit_false_iff_div_mod n c).mp hAt
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hModC1 : n % 2 ^ (c + 1) = 2 ^ c - 1 := by
    rw [Nat.pow_succ, Nat.mod_mul, hModC, hBitC, Nat.mul_zero, Nat.add_zero]
  have hStepC1 : (n + 1) / 2 ^ (c + 1) = n / 2 ^ (c + 1) := by
    have hDiv := Nat.div_add_mod n (2 ^ (c + 1))
    have hPow : 2 ^ (c + 1) = 2 ^ c * 2 := Nat.pow_succ 2 c
    have hLt : n % 2 ^ (c + 1) + 1 < 2 ^ (c + 1) := by omega
    have hEq : n + 1 = 2 ^ (c + 1) * (n / 2 ^ (c + 1)) + (n % 2 ^ (c + 1) + 1) := by omega
    rw [hEq, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hLt, Nat.add_zero]
  have hDiff : k = (c + 1) + (k - (c + 1)) := by omega
  rw [hDiff, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hStepC1]

theorem succ_testBit_lt_carry {n c j : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hj : j < c) :
    (n + 1).testBit j = false := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hDivC : 2 ^ (j + 1) ∣ 2 ^ c := Nat.pow_dvd_pow 2 (by omega)
  have hModAdd : (n + 1) % 2 ^ c = 0 := by
    have hDiv := Nat.div_add_mod n (2 ^ c)
    have hEq : n + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
      have : 2 ^ c * (n / 2 ^ c) + (2 ^ c - 1) + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hEq, Nat.mul_mod_right]
  have hDvd : 2 ^ (j + 1) ∣ n + 1 := Nat.dvd_trans hDivC (Nat.dvd_of_mod_eq_zero hModAdd)
  rcases hDvd with ⟨q, hq⟩
  rw [testBit_false_iff_div_mod, hq, Nat.pow_succ]
  have hPosJ : 0 < 2 ^ j := Nat.pow_pos (by decide)
  rw [show 2 ^ j * 2 * q = 2 ^ j * (2 * q) by ring, Nat.mul_div_right _ hPosJ, Nat.mul_mod_right]

theorem succ_testBit_eq_carry {n c : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hAt : n.testBit c = false) :
    (n + 1).testBit c = true := by
  have hModC : n % 2 ^ c = 2 ^ c - 1 := mod_pow_eq_all_ones_of_bits_true n c hBelow
  have hBitC : (n / 2 ^ c) % 2 = 0 := (testBit_false_iff_div_mod n c).mp hAt
  have hPosC : 0 < 2 ^ c := Nat.pow_pos (by decide)
  have hDivEq : (n + 1) / 2 ^ c = n / 2 ^ c + 1 := by
    have hDiv := Nat.div_add_mod n (2 ^ c)
    have hEq : n + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
      have : 2 ^ c * (n / 2 ^ c) + (2 ^ c - 1) + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    rw [hEq, Nat.mul_div_right _ hPosC]
  rw [testBit_iff_div_mod, hDivEq]
  omega

theorem succ_testBit_gt_carry {n c j : Nat}
    (hBelow : ∀ i < c, n.testBit i = true) (hAt : n.testBit c = false) (hj : c < j) :
    (n + 1).testBit j = n.testBit j := by
  have hDiv := succ_div_pow_eq_of_gt_carry hBelow hAt hj
  cases h : n.testBit j
  · rw [testBit_false_iff_div_mod] at h ⊢; rw [hDiv]; exact h
  · rw [testBit_iff_div_mod] at h ⊢; rw [hDiv]; exact h

/-! ## 2. Abstract `subtreeAt` Lemmas and 20-Level Frontier Invariant -/

theorem subtreeAt_empty_of_le {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat) (leaves : List D), leaves.length ≤ start →
      subtreeAt compress emptyLeaf d start leaves = emptyNode compress emptyLeaf d
  | 0, start, leaves, hLe => by
    unfold subtreeAt emptyNode
    simp [List.getD, List.getElem?_eq_none hLe]
  | d + 1, start, leaves, hLe => by
    simp [subtreeAt, hLe]

theorem subtreeAt_append_left {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    ∀ (d start : Nat) (leaves : List D) (leaf : D),
      start + 2 ^ d ≤ leaves.length →
      subtreeAt compress emptyLeaf d start (leaves ++ [leaf]) =
        subtreeAt compress emptyLeaf d start leaves
  | 0, start, leaves, leaf, hLe => by
    unfold subtreeAt
    have hLt : start < leaves.length := by omega
    simp [List.getD, List.getElem?_append_left hLt]
  | d + 1, start, leaves, leaf, hLe => by
    have hPow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    have hPowPos : 0 < 2 ^ d := Nat.pow_pos (by decide)
    have hNot1 : ¬ ((leaves ++ [leaf]).length ≤ start) := by simp; omega
    have hNot2 : ¬ (leaves.length ≤ start) := by omega
    simp only [subtreeAt, hNot1, hNot2, ↓reduceIte]
    rw [subtreeAt_append_left compress emptyLeaf d start leaves leaf (by omega),
        subtreeAt_append_left compress emptyLeaf d (start + 2 ^ d) leaves leaf (by omega)]

/-- Abstract 20-level binary incremental Merkle tree frontier invariant. -/
def FrontierInv {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) : Prop :=
  leaves.length ≤ 2 ^ 20 ∧
  root = subtreeAt compress emptyLeaf 20 0 leaves ∧
  ∀ j < 20,
    frontier j =
      if leaves.length.testBit j then
        subtreeAt compress emptyLeaf j ((leaves.length / 2 ^ (j + 1)) * 2 ^ (j + 1)) leaves
      else
        emptyNode compress emptyLeaf j

/-- Empty tree satisfies `FrontierInv` for `leaves = []`. -/
theorem frontierInv_empty {D : Type} (compress : D → D → D) (emptyLeaf : D) :
    FrontierInv compress emptyLeaf []
      (emptyNode compress emptyLeaf 20)
      (fun j => emptyNode compress emptyLeaf j) := by
  refine ⟨by simp, ?_, ?_⟩
  · exact (subtreeAt_empty_of_le compress emptyLeaf 20 0 [] (le_refl 0)).symm
  · intro j _
    simp [Nat.zero_testBit]

/-- Abstract `k`-level append fold starting from `leaf` at index `n` with pre-state `frontier`. -/
def appendChain {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (n : Nat) (frontier : Nat → D) (leaf : D) : Nat → D
  | 0 => leaf
  | k + 1 =>
    let cur := appendChain compress emptyLeaf n frontier leaf k
    if n.testBit k then
      compress (frontier k) cur
    else
      compress cur (emptyNode compress emptyLeaf k)

/-- Master induction: at every height `k ≤ 20`, `appendChain ... k` equals the exact
post-append subtree root `subtreeAt k ((n / 2^k) * 2^k) (leaves ++ [leaf])`. -/
theorem appendChain_eq_subtreeAt {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier) :
    ∀ k ≤ 20,
      appendChain compress emptyLeaf leaves.length frontier leaf k =
        subtreeAt compress emptyLeaf k ((leaves.length / 2 ^ k) * 2 ^ k) (leaves ++ [leaf]) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [appendChain, Nat.pow_zero, Nat.div_one, Nat.mul_one, subtreeAt]
    simp [List.getD]
  | succ k ih =>
    intro hk
    have hIH := ih (by omega)
    set n := leaves.length
    set B := (n / 2 ^ (k + 1)) * 2 ^ (k + 1)
    have hBLe : B ≤ n := Nat.div_mul_le_self n (2 ^ (k + 1))
    have hNotEmpty : ¬ ((leaves ++ [leaf]).length ≤ B) := by simp; omega
    simp only [appendChain, subtreeAt, hNotEmpty, ↓reduceIte]
    cases hBit : n.testBit k with
    | true =>
      simp only [↓reduceIte]
      have hRightStart : B + 2 ^ k = (n / 2 ^ k) * 2 ^ k :=
        blockStart_succ_add_eq_of_testBit_true n k hBit
      have hLeftBound : B + 2 ^ k ≤ leaves.length := by
        rw [hRightStart]; exact Nat.div_mul_le_self n (2 ^ k)
      have hFront : frontier k = subtreeAt compress emptyLeaf k B leaves := by
        have hf := hInv.2.2 k (by omega)
        simp only [n] at hBit
        rw [hBit] at hf
        exact hf
      rw [hFront, ← subtreeAt_append_left compress emptyLeaf k B leaves leaf hLeftBound,
          hRightStart, hIH]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLeftStart : B = (n / 2 ^ k) * 2 ^ k :=
        blockStart_succ_eq_of_testBit_false n k hBit
      have hRightEmpty : (leaves ++ [leaf]).length ≤ B + 2 ^ k := by
        have hRem : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
        have hDiv := Nat.div_add_mod n (2 ^ k)
        have hBound : n < (n / 2 ^ k) * 2 ^ k + 2 ^ k := by
          have : 2 ^ k * (n / 2 ^ k) = (n / 2 ^ k) * 2 ^ k := Nat.mul_comm _ _
          omega
        simp; omega
      rw [subtreeAt_empty_of_le compress emptyLeaf k (B + 2 ^ k) (leaves ++ [leaf]) hRightEmpty,
          hLeftStart, hIH]

/-- At `k = 20`, `appendChain` equals the exact new global lane root
`subtreeAt 20 0 (leaves ++ [leaf])`. -/
theorem appendChain_20_eq_root {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier)
    (hLtCap : leaves.length < 2 ^ 20) :
    appendChain compress emptyLeaf leaves.length frontier leaf 20 =
      subtreeAt compress emptyLeaf 20 0 (leaves ++ [leaf]) := by
  have h20 := appendChain_eq_subtreeAt compress emptyLeaf leaves root frontier leaf hInv 20 (le_refl 20)
  rw [Nat.div_eq_of_lt hLtCap, Nat.zero_mul] at h20
  exact h20

/-- Canonical frontier update rule shared by BOTH `append_one_24_pool` and the `f5w24` AIR. -/
def updatedFrontier {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (n : Nat) (frontier : Nat → D) (leaf : D) (j : Nat) : D :=
  let c := carryOf n
  if j < c then emptyNode compress emptyLeaf j
  else if j = c then appendChain compress emptyLeaf n frontier leaf c
  else frontier j

/-- Master frontier-preservation theorem: updating `root` to `appendChain 20` and `frontier`
via `updatedFrontier` preserves `FrontierInv` for `leaves ++ [leaf]`. -/
theorem frontierInv_append_step {D : Type} (compress : D → D → D) (emptyLeaf : D)
    (leaves : List D) (root : D) (frontier : Nat → D) (leaf : D)
    (hInv : FrontierInv compress emptyLeaf leaves root frontier)
    (hLtCap : leaves.length < 2 ^ 20) :
    FrontierInv compress emptyLeaf (leaves ++ [leaf])
      (appendChain compress emptyLeaf leaves.length frontier leaf 20)
      (updatedFrontier compress emptyLeaf leaves.length frontier leaf) := by
  set n := leaves.length with hnEq
  set c := carryOf n with hcDef
  obtain ⟨hcLe, hBelow, hAt⟩ := carryOf_spec n
  refine ⟨by simp; omega,
    appendChain_20_eq_root compress emptyLeaf leaves root frontier leaf hInv hLtCap, ?_⟩
  intro j hj
  simp only [List.length_append, List.length_singleton, updatedFrontier, ← hnEq, ← hcDef]
  by_cases hLt : j < c
  · have hBitF : (n + 1).testBit j = false := succ_testBit_lt_carry hBelow hLt
    simp only [hLt, ↓reduceIte, hBitF, Bool.false_eq_true]
  · by_cases hEq : j = c
    · subst hEq
      have hAtC : n.testBit c = false := hAt hj
      have hBitT : (n + 1).testBit c = true := succ_testBit_eq_carry hBelow hAtC
      simp only [Nat.lt_irrefl, ↓reduceIte, hBitT]
      have hChain := appendChain_eq_subtreeAt compress emptyLeaf leaves root frontier leaf hInv c hcLe
      rw [← hnEq] at hChain
      have hDivEq : (n + 1) / 2 ^ (c + 1) = n / 2 ^ (c + 1) :=
        succ_div_pow_eq_of_gt_carry hBelow hAtC (Nat.lt_succ_self c)
      have hBlock : (n / 2 ^ (c + 1)) * 2 ^ (c + 1) = (n / 2 ^ c) * 2 ^ c :=
        blockStart_succ_eq_of_testBit_false n c hAtC
      rw [hDivEq, hBlock]
      exact hChain
    · have hGt : c < j := by omega
      have hAtC : n.testBit c = false := hAt (by omega)
      have hBitEq : (n + 1).testBit j = n.testBit j := succ_testBit_gt_carry hBelow hAtC hGt
      have hDivEq : (n + 1) / 2 ^ (j + 1) = n / 2 ^ (j + 1) :=
        succ_div_pow_eq_of_gt_carry hBelow hAtC (by omega)
      simp only [hLt, hEq, ↓reduceIte, hBitEq, hDivEq]
      have hf := hInv.2.2 j hj
      rw [← hnEq] at hf
      cases hBit : n.testBit j with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [hBit] using hf
      | true =>
        simp only [↓reduceIte]
        have hfT : frontier j = subtreeAt compress emptyLeaf j ((n / 2 ^ (j + 1)) * 2 ^ (j + 1)) leaves := by
          simpa [hBit] using hf
        have hBound : (n / 2 ^ (j + 1)) * 2 ^ (j + 1) + 2 ^ j ≤ leaves.length := by
          rw [blockStart_succ_add_eq_of_testBit_true n j hBit]
          exact Nat.div_mul_le_self n (2 ^ j)
        rw [hfT, subtreeAt_append_left compress emptyLeaf j _ leaves leaf hBound]

/-! ## 3. Pinned `AspisV2Pool.pair_forest_w24.append_one_24_pool` Frontier Invariant Proof -/

/-- Frontier extraction from a pinned `IncrementalMerkleTree24`. -/
def treeFrontier24 (tree : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24) (j : Nat) : Digest24 :=
  if h : j < 20 then
    digest24OfArray (tree.frontier.val[j]'(by
      have hp := tree.frontier.property
      change tree.frontier.val.length = 20 at hp; omega))
  else zeroDigest24

/-- Full frontier invariant on a pinned `IncrementalMerkleTree24` for leaf list `leaves`. -/
def TreeFrontierInv24 (leaves : List Digest24)
    (tree : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24) : Prop :=
  tree.next_leaf_index.val = leaves.length ∧
  FrontierInv poseidon24Ops.nodeCompress zeroDigest24 leaves
    (digest24OfArray tree.root) (treeFrontier24 tree)

private theorem tree_depth_24_val :
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val = 20 := by
  unfold aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24; rfl

private theorem pair_capacity_24_spec :
    aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
  unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  have hLt : (20#usize).val < (UScalarTy.U64).numBits := by
    rw [UScalarTy.U64_numBits_eq]; decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((1#u64).bv <<< (20#usize).val).toNat = 1048576
  decide

private theorem u64_shr_and_one_eq (x : U64) (k : Usize) (hk : k.val < 20) :
    ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64 = 0#u64) ↔
      x.val.testBit k.val = false := by
  have hkCast : (UScalar.cast .U32 k).val = k.val := by
    change (BitVec.setWidth 32 k.bv).toNat = k.bv.toNat
    have hkv : k.bv.toNat = k.val := rfl
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hShrVal : (U64.wrapping_shr x (UScalar.cast .U32 k)).val = x.val / 2 ^ k.val := by
    simp only [U64.wrapping_shr, UScalar.wrapping_shr, UScalar.val, UScalarTy.U64_numBits_eq]
    change (x.bv >>> ((UScalar.cast .U32 k).val % 64)).toNat = x.bv.toNat / 2 ^ k.val
    rw [hkCast, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hAndVal : ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64).val = (x.val / 2 ^ k.val) % 2 := by
    have h1 : ((U64.wrapping_shr x (UScalar.cast .U32 k)) &&& 1#u64).val =
        (U64.wrapping_shr x (UScalar.cast .U32 k)).val &&& (1#u64).val :=
      BitVec.toNat_and _ _
    rw [h1, hShrVal]
    change (x.val / 2 ^ k.val) &&& 1 = (x.val / 2 ^ k.val) % 2
    exact Nat.and_one_is_mod _
  rw [testBit_false_iff_div_mod]
  constructor
  · intro hEq
    have hv := congrArg UScalar.val hEq
    rw [hAndVal] at hv
    exact hv
  · intro hMod
    apply UScalar.eq_of_val_eq
    rw [hAndVal]
    exact hMod

private theorem array_index_usize_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

private theorem array_update_ok' {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n,
      Array.update a i x = .ok a' ∧
      a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

private theorem usize_wadd_1_exact {a : Usize} (h : a.val < 20) :
    (Usize.wrapping_add a 1#usize).val = a.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  have hB : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]
    | inr h64 => rw [h64]; decide
  exact Nat.mod_eq_of_lt (by change a.val + 1 < _; omega)

/-- Shorthand for a pinned 10-limb `M31` digest array. -/
abbrev Digest24Arr := Array aspis_core.field.M31 10#usize

/-- Shorthand for a pinned 20-level frontier array. -/
abbrev Frontier24Arr := Array Digest24Arr 20#usize

/-- Frontier digest projection of a raw 20-element `M31[10]` array. -/
def frontierOfArr24 (fr : Frontier24Arr) (j : Nat) : Digest24 :=
  if h : j < 20 then
    digest24OfArray (fr.val[j]'(by
      have hp := fr.property; change fr.val.length = 20 at hp; omega))
  else zeroDigest24

/-- Exact loop specification of `AspisV2Pool.pair_forest_w24.append_one_24_pool_loop`. -/
theorem append_one_24_pool_loop_spec
    (frontier0 : Frontier24Arr)
    (index : U64)
    (leaf : Digest24Arr) :
    ∃ (frontierOut : Frontier24Arr) (rootOut : Digest24Arr),
      pair_forest_w24.append_one_24_pool_loop frontier0 index frontier0 leaf false 0#usize =
        .ok (frontierOut, rootOut) ∧
      digest24OfArray rootOut =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 index.val
          (frontierOfArr24 frontier0) (digest24OfArray leaf) 20 ∧
      ∀ j (hj : j < 20),
        digest24OfArray (frontierOut.val[j]'(by
          have hp := frontierOut.property; change frontierOut.val.length = 20 at hp; omega)) =
        updatedFrontier poseidon24Ops.nodeCompress zeroDigest24 index.val
          (frontierOfArr24 frontier0) (digest24OfArray leaf) j := by
  let f0 := frontierOfArr24 frontier0
  set c := carryOf index.val with hcDef
  obtain ⟨hcLe, hBelow, hAt⟩ := carryOf_spec index.val
  rw [← hcDef] at hcLe hBelow hAt
  let P : Nat → (Array (Array aspis_core.field.M31 10#usize) 20#usize ×
      Array aspis_core.field.M31 10#usize × Bool × Usize) → Prop := fun rem st =>
    let fr := st.1
    let cur := st.2.1
    let cset := st.2.2.1
    let lvl := st.2.2.2
    lvl.val + rem = 20 ∧
    (cset = true ↔ c < lvl.val) ∧
    digest24OfArray cur =
      appendChain poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) lvl.val ∧
    (∀ j (hj : j < 20),
      digest24OfArray (fr.val[j]'(by
        have hp := fr.property; change fr.val.length = 20 at hp; omega)) =
      if j < lvl.val then
        updatedFrontier poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) j
      else f0 j)
  have hLoop := aeneas_loop_spec
    (fun (fr, cur, cset, lvl) =>
      pair_forest_w24.append_one_24_pool_loop.body frontier0 index fr cur cset lvl)
    P
    (fun res =>
      digest24OfArray res.2 =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) 20 ∧
      ∀ j (hj : j < 20),
        digest24OfArray (res.1.val[j]'(by
          have hp := res.1.property; change res.1.val.length = 20 at hp; omega)) =
        updatedFrontier poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) j)
    ?_ ?_ 20 (frontier0, leaf, false, 0#usize)
    ⟨rfl, by simp, rfl, fun j hj => by simp [f0, frontierOfArr24, hj]⟩
  · obtain ⟨⟨frOut, rootOut⟩, hRes, hRoot, hFr⟩ := hLoop
    exact ⟨frOut, rootOut, hRes, hRoot, hFr⟩
  · intro rem ⟨fr, cur, cset, lvl⟩ ⟨hlvl, hcset, hCur, hFr⟩
    dsimp only at hlvl hcset hCur hFr
    have hLt20 : lvl.val < 20 := by omega
    have hCond : lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24 := by
      show lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val
      rw [tree_depth_24_val]; exact hLt20
    unfold pair_forest_w24.append_one_24_pool_loop.body
    simp only [hCond, ↓reduceIte, lift, bind_ok]
    have hLvl1 : (Usize.wrapping_add lvl 1#usize).val = lvl.val + 1 := usize_wadd_1_exact hLt20
    by_cases hZero : ((U64.wrapping_shr index (UScalar.cast .U32 lvl)) &&& 1#u64) = 0#u64
    · have hBitF : index.val.testBit lvl.val = false := (u64_shr_and_one_eq index lvl hLt20).mp hZero
      simp only [hZero, ↓reduceIte]
      have hcLeLvl : c ≤ lvl.val := by
        by_contra hGt
        have := hBelow lvl.val (by omega)
        rw [hBitF] at this; exact Bool.false_ne_true this
      have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
        (by change lvl.val < 21; omega)
      set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
        have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
        change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
      have hEmpEq : digest24OfArray empLvl = emptyNode poseidon24Ops.nodeCompress zeroDigest24 lvl.val :=
        pair_empty_roots_24_eq_emptyNode ⟨lvl.val, by omega⟩
      obtain ⟨cur2, hComp, _, hCompEq⟩ := merkle_node_compress_24_pool_spec cur empLvl
      have hCur2Eq : digest24OfArray cur2 =
          appendChain poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) (lvl.val + 1) := by
        simp only [appendChain, hBitF, Bool.false_eq_true, ↓reduceIte]
        rw [hCompEq, hCur, hEmpEq]
      cases hcs : cset with
      | true =>
        have hcLt : c < lvl.val := hcset.mp hcs
        simp only [↓reduceIte, hEmpIdx, bind_ok, hComp]
        refine ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1, hFr j hj]
        by_cases hjLvl : j < lvl.val
        · simp only [hjLvl, show j < lvl.val + 1 by omega, ↓reduceIte]
        · by_cases hjEq : j = lvl.val
          · subst hjEq
            simp only [Nat.lt_irrefl, show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
            unfold updatedFrontier
            have hNotLt : ¬ (lvl.val < c) := by omega
            have hNotEq : lvl.val ≠ c := by omega
            simp only [← hcDef, hNotLt, hNotEq, ↓reduceIte]
          · simp only [hjLvl, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
      | false =>
        have hcEq : c = lvl.val := by
          have hNotLt : ¬ (c < lvl.val) := fun h => by have := hcset.mpr h; rw [hcs] at this; exact Bool.false_ne_true this
          omega
        obtain ⟨fr', hUpd, hUpdVal⟩ := array_update_ok' fr lvl cur (by change lvl.val < 20; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, hUpd, hEmpIdx, hComp, bind_ok]
        refine ⟨(fr', cur2, true, Usize.wrapping_add lvl 1#usize), by exact bind_ok _ _,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1]
        by_cases hjEq : j = lvl.val
        · subst hjEq
          have hGet : fr'.val[lvl.val]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) = cur := by
            simp [hUpdVal, List.getElem_set_self]
          rw [hGet, hCur]
          simp only [show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
          unfold updatedFrontier
          simp only [← hcDef, ← hcEq, Nat.lt_irrefl, ↓reduceIte]
        · have hGet : fr'.val[j]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) =
              fr.val[j]'(by have hp := fr.property; change fr.val.length = 20 at hp; omega) := by
            simp only [hUpdVal]; rw [List.getElem_set_ne (by omega)]
          rw [hGet, hFr j hj]
          by_cases hjLt : j < lvl.val
          · simp only [hjLt, show j < lvl.val + 1 by omega, ↓reduceIte]
          · simp only [hjLt, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
    · have hBitT : index.val.testBit lvl.val = true := by
        cases hb : index.val.testBit lvl.val
        · exact absurd ((u64_shr_and_one_eq index lvl hLt20).mpr hb) hZero
        · rfl
      simp only [hZero, ↓reduceIte]
      have hcNe : c ≠ lvl.val := by
        intro hEq
        have := hAt (by omega)
        rw [hEq, hBitT] at this; exact Bool.false_ne_true this.symm
      have hLeftIdx := array_index_usize_ok' frontier0 lvl (by change lvl.val < 20; omega)
      set leftLvl := frontier0.val[lvl.val]'(by
        have hp := frontier0.property; change frontier0.val.length = 20 at hp; omega)
      have hLeftEq : digest24OfArray leftLvl = f0 lvl.val := by
        simp [f0, frontierOfArr24, hLt20, leftLvl]
      obtain ⟨cur2, hComp, _, hCompEq⟩ := merkle_node_compress_24_pool_spec leftLvl cur
      have hCur2Eq : digest24OfArray cur2 =
          appendChain poseidon24Ops.nodeCompress zeroDigest24 index.val f0 (digest24OfArray leaf) (lvl.val + 1) := by
        simp only [appendChain, hBitT, ↓reduceIte]
        rw [hCompEq, hLeftEq, hCur]
      cases hcs : cset with
      | true =>
        have hcLt : c < lvl.val := hcset.mp hcs
        simp only [↓reduceIte, hLeftIdx, hComp, bind_ok]
        refine ⟨(fr, cur2, true, Usize.wrapping_add lvl 1#usize), rfl,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show c < lvl.val + 1 by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1, hFr j hj]
        by_cases hjLvl : j < lvl.val
        · simp only [hjLvl, show j < lvl.val + 1 by omega, ↓reduceIte]
        · by_cases hjEq : j = lvl.val
          · subst hjEq
            simp only [Nat.lt_irrefl, show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
            unfold updatedFrontier
            have hNotLt : ¬ (lvl.val < c) := by omega
            have hNotEq : lvl.val ≠ c := by omega
            simp only [← hcDef, hNotLt, hNotEq, ↓reduceIte]
          · simp only [hjLvl, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
      | false =>
        have hcGt : lvl.val < c := by
          have hNotLt : ¬ (c < lvl.val) := fun h => by have := hcset.mpr h; rw [hcs] at this; exact Bool.false_ne_true this
          omega
        have hEmpIdx := array_index_usize_ok' aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvl
          (by change lvl.val < 21; omega)
        set empLvl := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvl.val]'(by
          have hp := aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property
          change aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length = 21 at hp; omega)
        have hEmpEq : digest24OfArray empLvl = emptyNode poseidon24Ops.nodeCompress zeroDigest24 lvl.val :=
          pair_empty_roots_24_eq_emptyNode ⟨lvl.val, by omega⟩
        obtain ⟨fr', hUpd, hUpdVal⟩ := array_update_ok' fr lvl empLvl (by change lvl.val < 20; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, hEmpIdx, hUpd, hLeftIdx, hComp, bind_ok]
        refine ⟨(fr', cur2, false, Usize.wrapping_add lvl 1#usize), rfl,
          by dsimp only; omega,
          by dsimp only; rw [hLvl1]; simp [show ¬ (c < lvl.val + 1) by omega],
          by dsimp only; rw [hLvl1]; exact hCur2Eq, ?_⟩
        intro j hj
        dsimp only
        rw [hLvl1]
        by_cases hjEq : j = lvl.val
        · subst hjEq
          have hGet : fr'.val[lvl.val]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) = empLvl := by
            simp [hUpdVal, List.getElem_set_self]
          rw [hGet, hEmpEq]
          simp only [show lvl.val < lvl.val + 1 by omega, ↓reduceIte]
          unfold updatedFrontier
          simp only [← hcDef, hcGt, ↓reduceIte]
        · have hGet : fr'.val[j]'(by have hp := fr'.property; change fr'.val.length = 20 at hp; omega) =
              fr.val[j]'(by have hp := fr.property; change fr.val.length = 20 at hp; omega) := by
            simp only [hUpdVal]; rw [List.getElem_set_ne (by omega)]
          rw [hGet, hFr j hj]
          by_cases hjLt : j < lvl.val
          · simp only [hjLt, show j < lvl.val + 1 by omega, ↓reduceIte]
          · simp only [hjLt, show ¬ (j < lvl.val + 1) by omega, ↓reduceIte]
  · intro ⟨fr, cur, cset, lvl⟩ ⟨hlvl, _, hCur, hFr⟩
    dsimp only at hlvl hCur hFr
    have hEq20 : lvl.val = 20 := by omega
    have hCond : ¬ (lvl < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24) := by
      show ¬ (lvl.val < aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24.val)
      rw [tree_depth_24_val]; omega
    unfold pair_forest_w24.append_one_24_pool_loop.body
    simp only [hCond, ↓reduceIte]
    refine ⟨(fr, cur), rfl, ?_, ?_⟩
    · dsimp only; rw [← hEq20]; exact hCur
    · intro j hj
      dsimp only
      simpa [hEq20, hj] using hFr j hj

/-- **Headline Item (3a)**: Pinned `AspisV2Pool.pair_forest_w24.append_one_24_pool` preserves
`TreeFrontierInv24` on every accepted append, yielding the exact new subtree root
`subtreeAt poseidon24Ops.nodeCompress zeroDigest24 20 0 (leaves ++ [digest24OfArray leaf])`. -/
theorem append_one_24_pool_preserves_invariant
    (leaves : List Digest24)
    (tree tree' : aspis_statement.pool_v1.f5w24_types.IncrementalMerkleTree24)
    (leaf : Array aspis_core.field.M31 10#usize)
    (hInv : TreeFrontierInv24 leaves tree)
    (hOk : pair_forest_w24.append_one_24_pool tree leaf = .ok (.Ok tree')) :
    TreeFrontierInv24 (leaves ++ [digest24OfArray leaf]) tree' := by
  unfold pair_forest_w24.append_one_24_pool at hOk
  rw [pair_capacity_24_spec, bind_ok] at hOk
  by_cases hGe : tree.next_leaf_index ≥ 1048576#u64
  · simp only [hGe, ↓reduceIte] at hOk
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨_, _, hErr⟩ := hOk
    have := Result.ok_injective hErr; cases this
  · simp only [hGe, ↓reduceIte] at hOk
    have hLtCap : tree.next_leaf_index.val < 2 ^ 20 := by
      have hNot : ¬ (1048576 ≤ tree.next_leaf_index.val) := fun h =>
        hGe ((UScalar.le_equiv 1048576#u64 tree.next_leaf_index).mpr h)
      omega
    rw [std_bind_eq_ok_iff] at hOk
    obtain ⟨b, _, hOk⟩ := hOk
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      rw [std_bind_eq_ok_iff] at hOk
      obtain ⟨_, _, hErr⟩ := hOk
      have := Result.ok_injective hErr; cases this
    | true =>
      simp only [↓reduceIte] at hOk
      obtain ⟨frOut, rootOut, hLoop, hRootOut, hFrOut⟩ :=
        append_one_24_pool_loop_spec tree.frontier tree.next_leaf_index leaf
      rw [hLoop, bind_ok] at hOk
      simp only [lift, bind_ok] at hOk
      have hTreeEq := core.result.Result.Ok.inj (Result.ok_injective hOk)
      subst hTreeEq
      have hIdxEq : tree.next_leaf_index.val = leaves.length := hInv.1
      have hAdd1 : (U64.wrapping_add tree.next_leaf_index 1#u64).val = leaves.length + 1 := by
        rw [U64.wrapping_add_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp [UScalar.size_def, UScalarTy.U64_numBits_eq]]
        change (tree.next_leaf_index.val + 1) % 2 ^ 64 = leaves.length + 1
        rw [Nat.mod_eq_of_lt (by omega), hIdxEq]
      have hStep := frontierInv_append_step poseidon24Ops.nodeCompress zeroDigest24
        leaves (digest24OfArray tree.root) (treeFrontier24 tree) (digest24OfArray leaf)
        hInv.2 (by omega)
      refine ⟨by simp [hAdd1], hStep.1, ?_, ?_⟩
      · dsimp only
        rw [hRootOut]
        have hF0 : frontierOfArr24 tree.frontier = treeFrontier24 tree := rfl
        rw [hF0, hIdxEq]
        exact hStep.2.1
      · intro j hj
        have hStepJ := hStep.2.2 j hj
        dsimp only [treeFrontier24]
        simp only [hj, ↓reduceDIte]
        rw [hFrOut j hj]
        have hF0 : frontierOfArr24 tree.frontier = treeFrontier24 tree := rfl
        rw [hF0, hIdxEq]
        exact hStepJ

/-! ## 4. Verifier Afterstate Append Correspondence (`P7/Validation.lean` + `f5w24` AIR) -/

/-- **Headline Item (3b)**: Verifier afterstate append correspondence.
For any validated `V2.Sound.IOP.Payment.Public` `u` (`validate u = some s`), if the pre-state
`(u.current, u.frontier)` satisfies `FrontierInv` for `leaves` (`leaves.length = s.appendIndex`),
and the AIR append chain (blocks `34..53` from `pairLeaf`) produces `s.nextRoot` at level `20`
and `s.after (carry s)` at level `carry s` (when `carry s < 20`), then the validated afterstate
`(s.nextRoot, s.after)` satisfies `FrontierInv` for `leaves ++ [pairLeaf]`. -/
theorem verifier_afterstate_preserves_invariant
    (u : V2.Sound.IOP.Payment.Public) (s : V2.Sound.IOP.Payment.Statement)
    (hVal : V2.Sound.IOP.Payment.validate u = some s)
    (leaves : List Digest24) (pairLeaf : Digest24)
    (hIdx : leaves.length = s.appendIndex)
    (hPre : FrontierInv poseidon24Ops.nodeCompress zeroDigest24 leaves u.current u.frontier)
    (hNextRoot : s.nextRoot =
      appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf 20)
    (hAtCarry : V2.Sound.IOP.Payment.carry s < 20 →
      s.after (V2.Sound.IOP.Payment.carry s) =
        appendChain poseidon24Ops.nodeCompress zeroDigest24 s.appendIndex s.frontier pairLeaf
          (V2.Sound.IOP.Payment.carry s)) :
    FrontierInv poseidon24Ops.nodeCompress zeroDigest24 (leaves ++ [pairLeaf]) s.nextRoot s.after := by
  obtain ⟨⟨_, hTrans, _, _⟩, rfl⟩ := (V2.Sound.IOP.Payment.validated u s).mp hVal
  have hLtCap : leaves.length < 2 ^ 20 := by rw [hIdx]; exact hTrans.2.2.2.1
  have hStep := frontierInv_append_step poseidon24Ops.nodeCompress zeroDigest24
    leaves u.current u.frontier pairLeaf hPre hLtCap
  have hCarryEq : V2.Sound.IOP.Payment.carry u.toStatement = carryOf u.appendIndex := rfl
  refine ⟨hStep.1, ?_, ?_⟩
  · rw [hNextRoot, ← hIdx]
    exact hStep.2.1
  · intro j hj
    have hAfterJ := V2.Sound.IOP.Payment.frontier u hVal
      (appendChain poseidon24Ops.nodeCompress zeroDigest24 u.appendIndex u.frontier pairLeaf
        (V2.Sound.IOP.Payment.carry u.toStatement))
      hAtCarry j hj
    have hStepJ := hStep.2.2 j hj
    rw [← hStepJ]
    rw [hAfterJ]
    unfold updatedFrontier
    dsimp only
    rw [hIdx, ← hCarryEq]
    by_cases hEq : j = V2.Sound.IOP.Payment.carry u.toStatement
    · subst hEq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rfl
    · by_cases hLt : j < V2.Sound.IOP.Payment.carry u.toStatement
      · simp only [hEq, hLt, true_or, ↓reduceIte]
        exact emptyAt_eq_emptyNode j (by omega)
      · simp only [hEq, hLt, false_or, ↓reduceIte]
        cases hBit : u.appendIndex.testBit j with
        | false =>
          simp only [↓reduceIte]
          have hPreJ := hPre.2.2 j hj
          rw [hIdx, hBit] at hPreJ
          simp only [Bool.false_eq_true, ↓reduceIte] at hPreJ
          rw [hPreJ]
          exact emptyAt_eq_emptyNode j (by omega)
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]
          rfl

#print axioms appendChain_20_eq_root
#print axioms frontierInv_append_step
#print axioms append_one_24_pool_loop_spec
#print axioms append_one_24_pool_preserves_invariant
#print axioms verifier_afterstate_preserves_invariant

end V2.Funds3.AppendInvariant24
