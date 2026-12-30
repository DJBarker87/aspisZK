import complete9.Types9

/-!
# Inductive Invariants for Reachable V2-PIN-8 Honest Wallet States (`complete9/Invariants9`)

Proves by induction on `Reachable9` that EVERY reachable state after an arbitrary finite
history of deposits (`AS2D`), checkpoints (`AS2C`), transfers (`ASQ2`), and withdrawals
(`ASQ2`) on native SOL or legacy SPL preserves:

1. **Master v5 & stored bump**: `masterVersion = 5#u16`, `storedBump = cfg.assetMode.expectedBump`.
2. **Exact vault solvency**: `vaultBalance = cfg.rentMin + unspentValueSum9 notes * unitScale`,
   so any unspent note covers its withdrawal and fee legs without underflow.
3. **24-level Option B3 Merkle inclusion**: every note included in any checkpoint `c` has an
   explicit 24-level Merkle path folding under `b3Fold9` to `c.globalRoot`.
4. **20-level append-tree frontier consistency**: appending any pair leaf to any non-full lane
   matches the recursive 20-level append fold for both `nextRoot` and `after (carry)`.
5. **Split-key wallet note authenticity**: every owned note in `S.wallet.owned` (deposit,
   issued transfer address, or change) carries its exact `SplitKeyTree` nullifier key `nk`
   with `owner = splitOwner9 ak nk`.
6. **D1 salt uniqueness and unspent nullifier freshness**: absent `SaltFamilyCollision9` and
   `NullifierCollision9`, no unspent note's nullifier lies in `S.pool.spentNullifiers`.
-/

noncomputable section
namespace V2.Complete9

open Aeneas Aeneas.Std Finset
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.KeysProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## 1. Binary Merkle Subtree Inclusion and Frontier Append Lemmas -/

/-- Exact depth-`d` Merkle path from leaf index `idx` up to the root of a depth-`d` subtree
starting at `0` for `leaves`. At level `k < d`, bit `k` of `idx` chooses left/right and
the sibling subtree starts at `(idx / 2^k ^^^ 1) * 2^k`. -/
def subtreePath9 (leaves : List Digest24) (d idx : ℕ) : Fin d → Bool × Digest24 :=
  fun k =>
    let b := idx.testBit k.val
    let sibBlock := if b then (idx / 2 ^ k.val) - 1 else (idx / 2 ^ k.val) + 1
    (b, subtreeAt nodeCompress9 zeroDigest24 k.val (sibBlock * 2 ^ k.val) leaves)

private theorem testBit_eq_mod_two (n k : ℕ) :
    n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem subtreeAt_empty_of_le (leaves : List Digest24) :
    ∀ (d start : ℕ), leaves.length ≤ start →
      subtreeAt nodeCompress9 zeroDigest24 d start leaves = emptyNode9 d
  | 0, start, hle => by
    simp only [subtreeAt, emptyNode9, emptyNode, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    rfl
  | d + 1, start, hle => by
    simp only [subtreeAt, emptyNode9, hle, ↓reduceIte]

/-- **Subtree Merkle inclusion**: for any `leaves`, depth `d`, aligned `start` (`start % 2^d = 0`),
and leaf index `idx ∈ [start, start + 2^d)`, folding `leaves.getD idx zeroDigest24` along
`subtreePath9 leaves d idx` equals `subtreeAt nodeCompress9 zeroDigest24 d start leaves`. -/
theorem merklePathFold_subtreePath9 (leaves : List Digest24) :
    ∀ (d start idx : ℕ), start % 2 ^ d = 0 → start ≤ idx → idx < start + 2 ^ d →
      merklePathFold nodeCompress9 (leaves.getD idx zeroDigest24) d (subtreePath9 leaves d idx) =
        subtreeAt nodeCompress9 zeroDigest24 d start leaves
  | 0, start, idx, _, hlo, hhi => by
    have heq : idx = start := by simp at hhi; omega
    subst heq; rfl
  | d + 1, start, idx, hmod, hlo, hhi => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hmod_d : start % 2 ^ d = 0 := by
      have hdvd : 2 ^ d ∣ 2 ^ (d + 1) := ⟨2, by ring⟩
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hdvd (Nat.dvd_iff_mod_eq_zero.mpr hmod))
    have hq_even : (start / 2 ^ d) % 2 = 0 := by
      have h1 : start = 2 ^ (d + 1) * (start / 2 ^ (d + 1)) := by
        have := Nat.div_add_mod start (2 ^ (d + 1)); omega
      have h2 : start / 2 ^ d = 2 * (start / 2 ^ (d + 1)) := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hmul : start = 2 ^ d * (2 * (start / 2 ^ (d + 1))) := by
          calc start = 2 ^ (d + 1) * (start / 2 ^ (d + 1)) := h1
            _ = 2 ^ d * (2 * (start / 2 ^ (d + 1))) := by ring
        conv_lhs => rw [hmul]
        exact Nat.mul_div_right _ hpos
      rw [h2]; omega
    have hstart_eq : (start / 2 ^ d) * 2 ^ d = start := by
      have h := Nat.div_add_mod start (2 ^ d)
      rw [Nat.mul_comm] at h
      omega
    unfold merklePathFold
    have hprev_fn : (fun i : Fin d => subtreePath9 leaves (d + 1) idx i.castSucc) =
        subtreePath9 leaves d idx := rfl
    rw [hprev_fn]
    by_cases hlt : idx < start + 2 ^ d
    · -- idx is in the left half `[start, start + 2^d)`
      have hdiv : idx / 2 ^ d = start / 2 ^ d := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hle1 : start / 2 ^ d ≤ idx / 2 ^ d := Nat.div_le_div_right hlo
        have hlt2 : idx / 2 ^ d < start / 2 ^ d + 1 := by
          rw [Nat.div_lt_iff_lt_mul hpos]
          calc idx < start + 2 ^ d := hlt
            _ = (start / 2 ^ d + 1) * 2 ^ d := by rw [add_mul, one_mul, hstart_eq]
        omega
      have hbit : idx.testBit d = false := by
        rw [testBit_eq_mod_two, hdiv, hq_even]; rfl
      have hih := merklePathFold_subtreePath9 leaves d start idx hmod_d hlo hlt
      have hsib : ((idx / 2 ^ d) + 1) * 2 ^ d = start + 2 ^ d := by
        rw [hdiv, add_mul, one_mul, hstart_eq]
      rw [hih]
      simp only [subtreePath9, hbit, Bool.false_eq_true, ↓reduceIte, merkleStep, hsib]
      conv_rhs => unfold subtreeAt
      by_cases hlen : leaves.length ≤ start
      · simp only [hlen, ↓reduceIte]
        rw [subtreeAt_empty_of_le leaves d start hlen,
          subtreeAt_empty_of_le leaves d (start + 2 ^ d) (by omega)]
        rfl
      · simp only [hlen, ↓reduceIte]
    · -- idx is in the right half `[start + 2^d, start + 2^(d+1))`
      have hge : start + 2 ^ d ≤ idx := by omega
      have hdiv : idx / 2 ^ d = start / 2 ^ d + 1 := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have hle1 : start / 2 ^ d + 1 ≤ idx / 2 ^ d := by
          rw [Nat.le_div_iff_mul_le hpos]
          calc (start / 2 ^ d + 1) * 2 ^ d = start + 2 ^ d := by rw [add_mul, one_mul, hstart_eq]
            _ ≤ idx := hge
        have hlt2 : idx / 2 ^ d < start / 2 ^ d + 2 := by
          rw [Nat.div_lt_iff_lt_mul hpos]
          calc idx < start + 2 ^ (d + 1) := hhi
            _ = (start / 2 ^ d + 2) * 2 ^ d := by rw [add_mul, hstart_eq]; ring
        omega
      have hbit : idx.testBit d = true := by
        rw [testBit_eq_mod_two, hdiv]; simp [Nat.add_mod, hq_even]
      have hmod_r : (start + 2 ^ d) % 2 ^ d = 0 := by
        rw [Nat.add_mod, hmod_d, Nat.mod_self]; simp
      have hih := merklePathFold_subtreePath9 leaves d (start + 2 ^ d) idx hmod_r hge (by omega)
      have hsib : ((idx / 2 ^ d) - 1) * 2 ^ d = start := by
        rw [hdiv, Nat.add_sub_cancel, hstart_eq]
      rw [hih]
      simp only [subtreePath9, hbit, ↓reduceIte, merkleStep, hsib]
      conv_rhs => unfold subtreeAt
      by_cases hlen : leaves.length ≤ start
      · simp only [hlen, ↓reduceIte]
        rw [subtreeAt_empty_of_le leaves d start hlen,
          subtreeAt_empty_of_le leaves d (start + 2 ^ d) (by omega)]
        rfl
      · simp only [hlen, ↓reduceIte]

/-- Subtree invariance under appending leaves after `start + 2^d`. -/
theorem subtreeAt_append_left (leaves extra : List Digest24) :
    ∀ (d start : ℕ), start + 2 ^ d ≤ leaves.length →
      subtreeAt nodeCompress9 zeroDigest24 d start (leaves ++ extra) =
        subtreeAt nodeCompress9 zeroDigest24 d start leaves
  | 0, start, hle => by
    simp only [subtreeAt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp at hle; omega)]
  | d + 1, start, hle => by
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have h1 : ¬ leaves.length ≤ start := by omega
    have h2 : ¬ (leaves ++ extra).length ≤ start := by rw [List.length_append]; omega
    conv_lhs => unfold subtreeAt
    conv_rhs => unfold subtreeAt
    simp only [h1, h2, ↓reduceIte]
    rw [subtreeAt_append_left leaves extra d start (by omega),
        subtreeAt_append_left leaves extra d (start + 2 ^ d) (by omega)]

/-- Subtree equality when `leaves.length = start + 1` or appending one leaf at index `n = leaves.length`:
the recursive 20-level append fold from `frontier` matches `subtreeAt` on `leaves ++ [leaf]`. -/
def appendFoldStep9 (n : ℕ) (frontier : ℕ → Digest24) (leaf : Digest24) : ℕ → Digest24
  | 0 => leaf
  | d + 1 =>
    let prev := appendFoldStep9 n frontier leaf d
    if n.testBit d then nodeCompress9 (frontier d) prev
    else nodeCompress9 prev (emptyNode9 d)

/-- Exact correspondence between the recursive append fold and `subtreeAt` on `leaves ++ [leaf]`:
at every level `d`, for the block starting at `start = (n / 2^d) * 2^d` containing `n = leaves.length`,
`appendFoldStep9 n (LaneState9.frontier ⟨leaves⟩) leaf d = subtreeAt ... d start (leaves ++ [leaf])`. -/
theorem appendFoldStep9_eq_subtreeAt (leaves : List Digest24) (leaf : Digest24) :
    ∀ d : ℕ,
      appendFoldStep9 leaves.length (LaneState9.frontier ⟨leaves⟩) leaf d =
        subtreeAt nodeCompress9 zeroDigest24 d ((leaves.length / 2 ^ d) * 2 ^ d) (leaves ++ [leaf])
  | 0 => by
    simp [appendFoldStep9, subtreeAt, List.getD_eq_getElem?_getD]
  | d + 1 => by
    set n := leaves.length
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hih := appendFoldStep9_eq_subtreeAt leaves leaf d
    have hmod_n : n / 2 ^ (d + 1) = (n / 2 ^ d) / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hstart_le : (n / 2 ^ (d + 1)) * 2 ^ (d + 1) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le n (2 ^ (d + 1))
    have hnot_le : ¬ (leaves ++ [leaf]).length ≤ (n / 2 ^ (d + 1)) * 2 ^ (d + 1) := by
      rw [List.length_append, List.length_singleton]; omega
    conv_lhs => unfold appendFoldStep9
    rw [hih]
    conv_rhs => unfold subtreeAt
    simp only [hnot_le, ↓reduceIte]
    by_cases hbit : n.testBit d = true
    · -- Bit `d` of `n` is 1: `n` is in the right child; left child is completed in `leaves`
      have hodd : (n / 2 ^ d) % 2 = 1 := by
        rw [testBit_eq_mod_two] at hbit; exact of_decide_eq_true hbit
      have hleft_start : (n / 2 ^ (d + 1)) * 2 ^ (d + 1) = ((n / 2 ^ d) - 1) * 2 ^ d := by
        rw [hmod_n]
        have h1 : (n / 2 ^ d) / 2 * 2 = (n / 2 ^ d) - 1 := by omega
        calc (n / 2 ^ d) / 2 * 2 ^ (d + 1) = ((n / 2 ^ d) / 2 * 2) * 2 ^ d := by ring
          _ = ((n / 2 ^ d) - 1) * 2 ^ d := by rw [h1]
      have hright_start : ((n / 2 ^ d) - 1) * 2 ^ d + 2 ^ d = (n / 2 ^ d) * 2 ^ d := by
        have hge1 : 1 ≤ n / 2 ^ d := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hodd)
        calc ((n / 2 ^ d) - 1) * 2 ^ d + 2 ^ d = ((n / 2 ^ d) - 1 + 1) * 2 ^ d := by ring
          _ = (n / 2 ^ d) * 2 ^ d := by rw [Nat.sub_add_cancel hge1]
      have hleft_in : ((n / 2 ^ d) - 1) * 2 ^ d + 2 ^ d ≤ leaves.length := by
        rw [hright_start]
        change (n / 2 ^ d) * 2 ^ d ≤ n
        rw [Nat.mul_comm]; exact Nat.mul_div_le n (2 ^ d)
      simp only [hbit, ↓reduceIte, LaneState9.frontier]
      change nodeCompress9 (if n.testBit d = true then subtreeAt nodeCompress9 zeroDigest24 d ((n / 2 ^ d - 1) * 2 ^ d) leaves else emptyNode9 d)
          (subtreeAt nodeCompress9 zeroDigest24 d (n / 2 ^ d * 2 ^ d) (leaves ++ [leaf])) = _
      simp only [hbit, ↓reduceIte]
      rw [hleft_start, hright_start, subtreeAt_append_left leaves [leaf] d _ hleft_in]
    · -- Bit `d` of `n` is 0: `n` is in the left child; right child is empty
      have hb0 : n.testBit d = false := Bool.eq_false_iff.mpr hbit
      have heven : (n / 2 ^ d) % 2 = 0 := by
        rw [testBit_eq_mod_two] at hb0
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ d) with h0 | h1
        · exact h0
        · simp [h1] at hb0
      have hleft_start : (n / 2 ^ (d + 1)) * 2 ^ (d + 1) = (n / 2 ^ d) * 2 ^ d := by
        rw [hmod_n]
        have h1 : (n / 2 ^ d) / 2 * 2 = n / 2 ^ d := by omega
        calc (n / 2 ^ d) / 2 * 2 ^ (d + 1) = ((n / 2 ^ d) / 2 * 2) * 2 ^ d := by ring
          _ = (n / 2 ^ d) * 2 ^ d := by rw [h1]
      have hright_empty : (leaves ++ [leaf]).length ≤ (n / 2 ^ d) * 2 ^ d + 2 ^ d := by
        rw [List.length_append, List.length_singleton]
        have hdiv := Nat.div_add_mod n (2 ^ d)
        rw [Nat.mul_comm] at hdiv
        have hrem := Nat.mod_lt n hpos
        omega
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      rw [hleft_start, subtreeAt_empty_of_le (leaves ++ [leaf]) d _ hright_empty]

/-- **20-level lane append root theorem**: for any lane with `leaves.length < 2^20` and any
appended pair leaf `leaf`, `appendFoldStep9 leaves.length (LaneState9.frontier ⟨leaves⟩) leaf 20`
equals `(LaneState9.mk (leaves ++ [leaf])).root`. -/
theorem appendFoldStep9_root (l : LaneState9) (leaf : Digest24) (hRoom : l.appendIndex < 2 ^ 20) :
    appendFoldStep9 l.appendIndex l.frontier leaf 20 =
      (LaneState9.mk (l.leaves ++ [leaf])).root := by
  have h0 : l.leaves.length / 2 ^ 20 = 0 := Nat.div_eq_of_lt hRoom
  have h := appendFoldStep9_eq_subtreeAt l.leaves leaf 20
  rw [h0, zero_mul] at h
  exact h

/-- **Carry-level frontier update theorem**: at the carry bit `c` (first bit `c < 20` where
`l.appendIndex.testBit c = false`, with all bits `< c` set to `true`), `appendFoldStep9` at `c`
equals `(LaneState9.mk (l.leaves ++ [leaf])).frontier c`. -/
theorem appendFoldStep9_carry (l : LaneState9) (leaf : Digest24) (c : ℕ)
    (hZero : l.appendIndex.testBit c = false)
    (hOnes : ∀ j < c, l.appendIndex.testBit j = true) :
    appendFoldStep9 l.appendIndex l.frontier leaf c =
      (LaneState9.mk (l.leaves ++ [leaf])).frontier c := by
  set n := l.leaves.length
  have hZero' : n.testBit c = false := hZero
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  have hmod : n % 2 ^ c = 2 ^ c - 1 := by
    have hlow : ∀ k ≤ c, n % 2 ^ k = 2 ^ k - 1 := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.mod_one]
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hbit : n.testBit k = true := hOnes k (by omega)
        rw [testBit_eq_mod_two] at hbit
        have hodd : (n / 2 ^ k) % 2 = 1 := of_decide_eq_true hbit
        have hdiv_mod : n % 2 ^ (k + 1) = (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k := by
          have h1 := Nat.div_add_mod n (2 ^ k)
          have h2 := Nat.div_add_mod (n / 2 ^ k) 2
          have h3 : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by
            calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := h1.symm
              _ = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [h2]
              _ = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + ((n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k) := by ring
          have hlt : (n / 2 ^ k) % 2 * 2 ^ k + n % 2 ^ k < 2 ^ (k + 1) := by
            have := Nat.mod_lt n (Nat.two_pow_pos k)
            have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
            rw [hodd, one_mul]; omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hdiv_mod, hodd, one_mul, hprev]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
    exact hlow c le_rfl
  have hdiv_succ : (n + 1) / 2 ^ c = n / 2 ^ c + 1 := by
    have h1 := Nat.div_add_mod n (2 ^ c)
    rw [hmod] at h1
    have hge1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    have h2 : n + 1 = 2 ^ c * (n / 2 ^ c + 1) := by
      rw [mul_add, mul_one]; omega
    rw [h2, Nat.mul_div_right _ hpos]
  have heven : (n / 2 ^ c) % 2 = 0 := by
    rw [testBit_eq_mod_two] at hZero'
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ c) with h0 | h1
    · exact h0
    · simp [h1] at hZero'
  have hbit_succ : (n + 1).testBit c = true := by
    rw [testBit_eq_mod_two, hdiv_succ]; simp [Nat.add_mod, heven]
  have hlen_succ : (l.leaves ++ [leaf]).length = n + 1 := by simp [n]
  change appendFoldStep9 l.leaves.length (LaneState9.frontier ⟨l.leaves⟩) leaf c = _
  rw [appendFoldStep9_eq_subtreeAt l.leaves leaf c]
  simp only [LaneState9.frontier, hlen_succ, hbit_succ, ↓reduceIte, hdiv_succ, Nat.add_sub_cancel]
  rfl

/-! ## 2. 3-Level Super-Tree Path and Full 24-Level Note Inclusion Path -/

/-- Exact 3-level super-tree path from lane `l : Fin 8` to `forestSuperRoot nodeCompress9 r`. -/
def superTreePath9 (r : Fin 8 → Digest24) (l : Fin 8) : Fin 3 → Bool × Digest24 :=
  let n0 := nodeCompress9 (r 0) (r 1)
  let n1 := nodeCompress9 (r 2) (r 3)
  let n2 := nodeCompress9 (r 4) (r 5)
  let n3 := nodeCompress9 (r 6) (r 7)
  let m0 := nodeCompress9 n0 n1
  let m1 := nodeCompress9 n2 n3
  fun k =>
    match k.val with
    | 0 =>
      match l.val with
      | 0 => (false, r 1)
      | 1 => (true,  r 0)
      | 2 => (false, r 3)
      | 3 => (true,  r 2)
      | 4 => (false, r 5)
      | 5 => (true,  r 4)
      | 6 => (false, r 7)
      | _ => (true,  r 6)
    | 1 =>
      if l.val < 2 then (false, n1)
      else if l.val < 4 then (true, n0)
      else if l.val < 6 then (false, n3)
      else (true, n2)
    | _ =>
      if l.val < 4 then (false, m1) else (true, m0)

theorem merklePathFold_superTreePath9 (r : Fin 8 → Digest24) (l : Fin 8) :
    merklePathFold nodeCompress9 (r l) 3 (superTreePath9 r l) =
      forestSuperRoot nodeCompress9 r := by
  fin_cases l <;> rfl

/-- Concatenation lemma for `merklePathFold`. -/
theorem merklePathFold_append (leaf : Digest24) (d₁ d₂ : ℕ)
    (p₁ : Fin d₁ → Bool × Digest24) (p₂ : Fin d₂ → Bool × Digest24) :
    merklePathFold nodeCompress9 leaf (d₁ + d₂)
        (fun i => if hi : i.val < d₁ then p₁ ⟨i.val, hi⟩ else p₂ ⟨i.val - d₁, by omega⟩) =
      merklePathFold nodeCompress9 (merklePathFold nodeCompress9 leaf d₁ p₁) d₂ p₂ := by
  induction d₂ with
  | zero =>
    simp only [Nat.add_zero, merklePathFold]
    congr 1
    funext i
    simp [i.isLt]
  | succ d₂ ih =>
    unfold merklePathFold
    change merkleStep nodeCompress9
        (merklePathFold nodeCompress9 leaf (d₁ + d₂)
          (fun i => if hi : i.val < d₁ then p₁ ⟨i.val, hi⟩ else p₂ ⟨i.val - d₁, by omega⟩))
        (if hi : d₁ + d₂ < d₁ then p₁ ⟨d₁ + d₂, hi⟩ else p₂ ⟨d₁ + d₂ - d₁, by omega⟩).1
        (if hi : d₁ + d₂ < d₁ then p₁ ⟨d₁ + d₂, hi⟩ else p₂ ⟨d₁ + d₂ - d₁, by omega⟩).2 =
      merkleStep nodeCompress9
        (merklePathFold nodeCompress9 (merklePathFold nodeCompress9 leaf d₁ p₁) d₂ (fun i => p₂ i.castSucc))
        (p₂ ⟨d₂, Nat.lt_succ_self d₂⟩).1 (p₂ ⟨d₂, Nat.lt_succ_self d₂⟩).2
    have hhi : ¬ (d₁ + d₂ < d₁) := by omega
    have hsub : d₁ + d₂ - d₁ = d₂ := by omega
    simp only [hhi, ↓reduceDIte]
    have hfin : (⟨d₁ + d₂ - d₁, by omega⟩ : Fin (d₂ + 1)) = ⟨d₂, Nat.lt_succ_self d₂⟩ := Fin.ext hsub
    have hfun : (fun i : Fin (d₁ + d₂) => if hi : i.val < d₁ then p₁ ⟨i.val, hi⟩ else p₂ ⟨i.val - d₁, by omega⟩) =
        (fun i : Fin (d₁ + d₂) => if hi : i.val < d₁ then p₁ ⟨i.val, hi⟩ else (fun j : Fin d₂ => p₂ j.castSucc) ⟨i.val - d₁, by omega⟩) := by
      funext i
      by_cases hi : i.val < d₁ <;> simp [hi, Fin.castSucc]
    rw [hfin, hfun, ih (fun i => p₂ i.castSucc)]

/-- Full 24-level Option B3 Merkle path from any note `n` to checkpoint `c`:
level 0 is the pair-leaf slot/sibling, levels `1..20` are the 20-level lane path,
and levels `21..23` are the 3-level super-tree path. -/
def fullNotePath9 (c : Checkpoint9) (n : CreatedNote9) : Fin 24 → Bool × Digest24 :=
  fun i =>
    if i.val = 0 then (n.slot, n.siblingCm)
    else if hi : i.val ≤ 20 then subtreePath9 (c.laneLeaves n.lane) 20 n.leafIdx ⟨i.val - 1, by omega⟩
    else superTreePath9 c.laneRoot n.lane ⟨i.val - 21, by omega⟩

theorem b3Fold9_fullNotePath9 (c : Checkpoint9) (n : CreatedNote9)
    (hIdx : n.leafIdx < 2 ^ 20)
    (hLeaf : (c.laneLeaves n.lane).getD n.leafIdx zeroDigest24 = n.pairLeaf) :
    b3Fold9 n.secondOccupied n.commitment 24 (fullNotePath9 c n) = c.globalRoot := by
  unfold b3Fold9
  dsimp only
  have h0 : fullNotePath9 c n ⟨0, by decide⟩ = (n.slot, n.siblingCm) := rfl
  rw [h0]
  have hpair : (if n.slot then pairHash9 n.secondOccupied n.siblingCm n.commitment
      else pairHash9 n.secondOccupied n.commitment n.siblingCm) = n.pairLeaf := rfl
  rw [hpair, ← hLeaf]
  have htail : (fun i : Fin 23 => fullNotePath9 c n ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
      (fun i : Fin (20 + 3) =>
        if hi : i.val < 20 then subtreePath9 (c.laneLeaves n.lane) 20 n.leafIdx ⟨i.val, hi⟩
        else superTreePath9 c.laneRoot n.lane ⟨i.val - 20, by omega⟩) := by
    funext i
    unfold fullNotePath9
    have hne : i.val + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    by_cases hlt : i.val < 20
    · have hle : i.val + 1 ≤ 20 := by omega
      simp [hlt, hle]
    · have hle : ¬ (i.val + 1 ≤ 20) := by omega
      have heq : i.val + 1 - 21 = i.val - 20 := by omega
      simp [hlt, hle, heq]
  rw [htail]
  change merklePathFold nodeCompress9 ((c.laneLeaves n.lane).getD n.leafIdx zeroDigest24) (20 + 3) _ = c.globalRoot
  rw [merklePathFold_append]
  rw [merklePathFold_subtreePath9 (c.laneLeaves n.lane) 20 0 n.leafIdx (by decide) (Nat.zero_le _) (by simpa using hIdx)]
  exact merklePathFold_superTreePath9 c.laneRoot n.lane

/-! ## 3. Vault Solvency and List Accounting Helpers -/

/-- Sum of values of all currently unspent notes in `notes`. -/
def unspentValueSum9 (notes : List CreatedNote9) : ℕ :=
  (notes.map fun n => if n.spent then 0 else n.value.val).sum

theorem unspentValueSum9_append (xs ys : List CreatedNote9) :
    unspentValueSum9 (xs ++ ys) = unspentValueSum9 xs + unspentValueSum9 ys := by
  simp [unspentValueSum9, List.map_append, List.sum_append]

theorem unspentValueSum9_ge_elem (notes : List CreatedNote9) (idx : ℕ) (hIdx : idx < notes.length)
    (hUnspent : (notes[idx]).spent = false) :
    (notes[idx]).value.val ≤ unspentValueSum9 notes := by
  induction notes generalizing idx with
  | nil => simp at hIdx
  | cons n ns ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hUnspent ⊢
      simp [unspentValueSum9, hUnspent]
    | succ k =>
      simp only [List.getElem_cons_succ] at hUnspent ⊢
      have hk : k < ns.length := by simpa using hIdx
      have hrec := ih k hk hUnspent
      unfold unspentValueSum9 at hrec ⊢
      simp only [List.map_cons, List.sum_cons]
      omega

theorem markSpent9_length (notes : List CreatedNote9) (idx : ℕ) :
    (markSpent9 notes idx).length = notes.length := by
  simp [markSpent9]

theorem markSpent9_getElem (notes : List CreatedNote9) (idx i : ℕ) (hi : i < notes.length) :
    (markSpent9 notes idx)[i]'(by rw [markSpent9_length]; exact hi) =
      if i = idx then { notes[i] with spent := true } else notes[i] := by
  simp [markSpent9]

private theorem markSpent9_eq_set (notes : List CreatedNote9) (idx : ℕ) (hIdx : idx < notes.length) :
    markSpent9 notes idx = notes.set idx { notes[idx] with spent := true } := by
  apply List.ext_getElem
  · simp [markSpent9_length]
  · intro i hi1 hi2
    have hi : i < notes.length := by simpa [markSpent9_length] using hi1
    rw [markSpent9_getElem notes idx i hi, List.getElem_set]
    by_cases h : idx = i
    · subst h; simp
    · have hne : i ≠ idx := Ne.symm h
      simp [h, hne]

private theorem unspentValueSum9_set_spent (notes : List CreatedNote9) (idx : ℕ)
    (hIdx : idx < notes.length) (hUnspent : (notes[idx]).spent = false) :
    unspentValueSum9 (notes.set idx { notes[idx] with spent := true }) + (notes[idx]).value.val =
      unspentValueSum9 notes := by
  induction notes generalizing idx with
  | nil => simp at hIdx
  | cons n ns ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at hUnspent ⊢
      simp [unspentValueSum9, hUnspent, Nat.add_comm]
    | succ k =>
      have hk : k < ns.length := by simpa using hIdx
      have hUnspent' : (ns[k]).spent = false := by simpa using hUnspent
      have hrec := ih k hk hUnspent'
      have hset : (n :: ns).set (k + 1) { (n :: ns)[k + 1] with spent := true } =
          n :: ns.set k { ns[k] with spent := true } := rfl
      rw [hset]
      change unspentValueSum9 (n :: ns.set k { ns[k] with spent := true }) + (ns[k]).value.val =
          unspentValueSum9 (n :: ns)
      unfold unspentValueSum9 at hrec ⊢
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.add_assoc, hrec]

theorem markSpent9_unspentValueSum (notes : List CreatedNote9) (idx : ℕ) (hIdx : idx < notes.length)
    (hUnspent : (notes[idx]).spent = false) :
    unspentValueSum9 (markSpent9 notes idx) + (notes[idx]).value.val = unspentValueSum9 notes := by
  rw [markSpent9_eq_set notes idx hIdx]
  exact unspentValueSum9_set_spent notes idx hIdx hUnspent

/-! ## 4. Full Inductive Invariant `StateInv9` and Proof for Every `Reachable9` State -/

/-- Complete inductive invariant maintained across every `Step9` transition (deposits,
checkpoints, transfers, withdrawals, native SOL and legacy SPL). -/
structure StateInv9
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) (S : SystemState9 cfg) : Prop where
  /-- Master format version is 5 and stored byte-50 bump matches the asset mode. -/
  masterV5 : S.pool.masterVersion = 5#u16 ∧ S.pool.storedBump = cfg.assetMode.expectedBump
  /-- Wallet seed is fixed. -/
  seedEq : S.wallet.accountSeed = accountSeed
  /-- Every lane has length at most `2^20`. -/
  laneBound : ∀ l : Fin 8, (S.pool.lanes l).appendIndex ≤ 2 ^ 20
  /-- At least one checkpoint exists, and every checkpoint is a prefix of current lanes. -/
  ckptsNonempty : S.pool.checkpoints ≠ []
  ckptsPrefix : ∀ c ∈ S.pool.checkpoints, ∀ l : Fin 8,
    (c.laneLeaves l) <+: (S.pool.lanes l).leaves
  /-- Exact vault balance solvency invariant. -/
  vaultExact : S.pool.vaultBalance =
    cfg.rentMin + unspentValueSum9 S.pool.notes * cfg.assetMode.unitScale
  /-- Every note lies in its lane at `leafIdx` with matching pair leaf and asset ID. -/
  noteInLane : ∀ i : Fin S.pool.notes.length,
    let n := S.pool.notes[i.val]
    n.asset = cfg.assetId ∧
    n.leafIdx < (S.pool.lanes n.lane).leaves.length ∧
    (S.pool.lanes n.lane).leaves.getD n.leafIdx zeroDigest24 = n.pairLeaf ∧
    (n.slot = true → n.secondOccupied = true)
  /-- Note origins are pairwise distinct across all created notes. -/
  originsDistinct : ∀ i j : Fin S.pool.notes.length, i ≠ j →
    (S.pool.notes[i.val]).origin ≠ (S.pool.notes[j.val]).origin
  /-- Every note's salt matches its origin (`depositSalt9` or `d1NK9`). -/
  noteSaltOrigin : ∀ i : Fin S.pool.notes.length,
    match (S.pool.notes[i.val]).origin with
    | .deposit l seq =>
        (S.pool.notes[i.val]).salt = depositSalt9 l.val seq ∧
        seq < (S.pool.lanes l).leaves.length
    | .spendOutput spIdx isRec =>
        ∃ hsp : spIdx < S.pool.spends.length,
          (S.pool.notes[i.val]).salt =
            d1NK9 isRec (S.pool.spends[spIdx]).inputNk (S.pool.spends[spIdx]).inputSalt
  /-- Every settled spend has a valid spent input note and canonical nullifier. -/
  spendsValid : ∀ j : Fin S.pool.spends.length,
    let sp := S.pool.spends[j.val]
    ∃ hi : sp.inputNoteIdx < S.pool.notes.length,
      (S.pool.notes[sp.inputNoteIdx]).spent = true ∧
      (S.pool.notes[sp.inputNoteIdx]).salt = sp.inputSalt ∧
      sp.nullifier = nullifierNK9 sp.inputNk sp.inputSalt ∧
      sp.nullifier ∈ S.pool.spentNullifiers
  /-- Settled spends have pairwise distinct nullifiers. -/
  spendsDistinctNf : ∀ i j : Fin S.pool.spends.length, i ≠ j →
    (S.pool.spends[i.val]).nullifier ≠ (S.pool.spends[j.val]).nullifier
  /-- Every spent nullifier comes from a settled spend record. -/
  spentNfFromSpend : ∀ nf ∈ S.pool.spentNullifiers,
    ∃ j : Fin S.pool.spends.length, (S.pool.spends[j.val]).nullifier = nf
  /-- Every note owned by the honest R16 split-key wallet matches `SplitKeyTree`. -/
  walletOwnedValid : ∀ o ∈ S.wallet.owned,
    ∃ hi : o.noteIdx < S.pool.notes.length,
      o.nk = deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) o.keySrc ∧
      (S.pool.notes[o.noteIdx]).owner =
        splitOwner9 (walletAk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) o.nk

theorem initState9_inv
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) :
    StateInv9 H dk enc40 cfg accountSeed (initState9 cfg accountSeed) where
  masterV5 := ⟨rfl, rfl⟩
  seedEq := rfl
  laneBound := fun _ => by simp [initState9, LaneState9.appendIndex]
  ckptsNonempty := by simp [initState9]
  ckptsPrefix := fun c hc l => by
    simp only [initState9, List.mem_singleton] at hc
    subst hc; exact List.prefix_refl _
  vaultExact := by simp [initState9, unspentValueSum9]
  noteInLane := fun i => absurd i.isLt (by simp [initState9])
  originsDistinct := fun i => absurd i.isLt (by simp [initState9])
  noteSaltOrigin := fun i => absurd i.isLt (by simp [initState9])
  spendsValid := fun j => absurd j.isLt (by simp [initState9])
  spendsDistinctNf := fun i => absurd i.isLt (by simp [initState9])
  spentNfFromSpend := fun nf hnf => by simp [initState9] at hnf
  walletOwnedValid := fun o ho => by simp [initState9] at ho

private theorem prefix_append_lane (lanes : Fin 8 → LaneState9) (l : Fin 8) (leaf : Digest24)
    (xs : List Digest24) (l' : Fin 8) (hp : xs <+: (lanes l').leaves) :
    xs <+: (appendLane9 lanes l leaf l').leaves := by
  unfold appendLane9
  by_cases h : l' = l
  · subst h; simp only [↓reduceIte]; exact hp.trans (List.prefix_append _ _)
  · simp only [h, ↓reduceIte]; exact hp

private theorem getD_append_left (xs ys : List Digest24) (idx : ℕ) (h : idx < xs.length) :
    (xs ++ ys).getD idx zeroDigest24 = xs.getD idx zeroDigest24 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_last (xs : List Digest24) (x : Digest24) :
    (xs ++ [x]).getD xs.length zeroDigest24 = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem laneBound_append (lanes : Fin 8 → LaneState9) (l : Fin 8) (leaf : Digest24)
    (hb : ∀ l', (lanes l').appendIndex ≤ 2 ^ 20) (hRoom : (lanes l).appendIndex < 2 ^ 20) :
    ∀ l', (appendLane9 lanes l leaf l').appendIndex ≤ 2 ^ 20 := by
  intro l'
  unfold appendLane9 LaneState9.appendIndex
  by_cases h : l' = l
  · subst h; simp only [↓reduceIte, List.length_append, List.length_singleton]
    exact hRoom
  · simp only [h, ↓reduceIte]; exact hb l'

private theorem getElem_append_left_any {α : Type _} (xs ys : List α) (i : ℕ)
    (hi : i < xs.length) (h : i < (xs ++ ys).length) :
    (xs ++ ys)[i]'h = xs[i]'hi :=
  List.getElem_append_left hi

private theorem getElem_append_end0 {α : Type _} (xs : List α) (a : α) (ys : List α) (i : ℕ)
    (heq : i = xs.length) (h : i < (xs ++ a :: ys).length) :
    (xs ++ a :: ys)[i]'h = a := by
  subst heq; simp

private theorem getElem_append_end1 {α : Type _} (xs : List α) (a b : α) (i : ℕ)
    (heq : i = xs.length + 1) (h : i < (xs ++ [a, b]).length) :
    (xs ++ [a, b])[i]'h = b := by
  subst heq
  have hge : xs.length ≤ xs.length + 1 := Nat.le_succ _
  rw [List.getElem_append_right hge]
  simp

theorem step9_preserves_inv
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32)
    {S S' : SystemState9 cfg}
    (hInv : StateInv9 H dk enc40 cfg accountSeed S)
    (hStep : Step9 H dk enc40 cfg accountSeed S S') :
    StateInv9 H dk enc40 cfg accountSeed S' := by
  cases hStep with
  | deposit lane val owner walletDep hRoom hWalletOwner =>
    set seq := (S.pool.lanes lane).appendIndex
    set slt := depositSalt9 lane.val seq
    set note : CreatedNote9 :=
      ⟨.deposit lane seq, owner, val, cfg.assetId, slt, lane, seq, false, false, zeroDigest24, false⟩
    have hNotesEq : (depositPostState9 H dk enc40 cfg accountSeed S lane val owner walletDep).pool.notes =
        S.pool.notes ++ [note] := rfl
    have hNotesLen : (depositPostState9 H dk enc40 cfg accountSeed S lane val owner walletDep).pool.notes.length =
        S.pool.notes.length + 1 := by simp [hNotesEq]
    have hGetLeft : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (h : k < (S.pool.notes ++ [note]).length),
        (S.pool.notes ++ [note])[k]'h = S.pool.notes[k]'hk :=
      fun k hk h => getElem_append_left_any S.pool.notes [note] k hk h
    have hGetEnd : ∀ (k : ℕ) (hk : k = S.pool.notes.length) (h : k < (S.pool.notes ++ [note]).length),
        (S.pool.notes ++ [note])[k]'h = note :=
      fun k hk h => getElem_append_end0 S.pool.notes note [] k hk h
    refine
      { masterV5 := hInv.masterV5
        seedEq := hInv.seedEq
        laneBound := laneBound_append S.pool.lanes lane note.pairLeaf hInv.laneBound hRoom
        ckptsNonempty := hInv.ckptsNonempty
        ckptsPrefix := fun c hc l' =>
          prefix_append_lane S.pool.lanes lane note.pairLeaf (c.laneLeaves l') l' (hInv.ckptsPrefix c hc l')
        vaultExact := by
          dsimp only [depositPostState9]
          rw [unspentValueSum9_append, hInv.vaultExact]
          simp only [unspentValueSum9, List.map_singleton, List.sum_singleton, Bool.false_eq_true, ↓reduceIte]
          ring
        noteInLane := by
          intro i
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ i.isLt
          change let n := (S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt);
            n.asset = cfg.assetId ∧
            n.leafIdx < (appendLane9 S.pool.lanes lane note.pairLeaf n.lane).leaves.length ∧
            (appendLane9 S.pool.lanes lane note.pairLeaf n.lane).leaves.getD n.leafIdx zeroDigest24 = n.pairLeaf ∧
            (n.slot = true → n.secondOccupied = true)
          by_cases hi : i.val < S.pool.notes.length
          · rw [hGetLeft i.val hi]
            obtain ⟨ha, hl, hgd, hocc⟩ := hInv.noteInLane ⟨i.val, hi⟩
            refine ⟨ha, ?_, ?_, hocc⟩
            · unfold appendLane9
              by_cases hlEq : (S.pool.notes[i.val]).lane = lane
              · simp only [hlEq, ↓reduceIte, List.length_append, List.length_singleton]; rw [hlEq] at hl; exact Nat.lt_succ_of_lt hl
              · simp only [hlEq, ↓reduceIte]; exact hl
            · unfold appendLane9
              by_cases hlEq : (S.pool.notes[i.val]).lane = lane
              · simp only [hlEq, ↓reduceIte]; rw [hlEq] at hl hgd; rw [getD_append_left _ _ _ hl]; exact hgd
              · simp only [hlEq, ↓reduceIte]; exact hgd
          · have heq : i.val = S.pool.notes.length := by omega
            rw [hGetEnd i.val heq]
            refine ⟨rfl, ?_, ?_, fun h => by cases h⟩
            · simp [appendLane9, note, seq, LaneState9.appendIndex]
            · simp only [appendLane9, note, ↓reduceIte]
              exact getD_append_last (S.pool.lanes lane).leaves note.pairLeaf
        originsDistinct := by
          intro i j hij
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ i.isLt
          have hjlt : j.val < S.pool.notes.length + 1 := hNotesLen ▸ j.isLt
          change ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).origin ≠
            ((S.pool.notes ++ [note])[j.val]'(hNotesEq ▸ j.isLt)).origin
          by_cases hi : i.val < S.pool.notes.length <;> by_cases hj : j.val < S.pool.notes.length
          · rw [hGetLeft i.val hi, hGetLeft j.val hj]
            exact hInv.originsDistinct ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · have hjeq : j.val = S.pool.notes.length := by omega
            rw [hGetLeft i.val hi, hGetEnd j.val hjeq]
            intro hEq
            have hs := hInv.noteSaltOrigin ⟨i.val, hi⟩
            rw [hEq] at hs
            exact Nat.lt_irrefl _ hs.2
          · have hieq : i.val = S.pool.notes.length := by omega
            rw [hGetEnd i.val hieq, hGetLeft j.val hj]
            intro hEq
            have hs := hInv.noteSaltOrigin ⟨j.val, hj⟩
            rw [← hEq] at hs
            exact Nat.lt_irrefl _ hs.2
          · exact absurd (Fin.ext (by omega)) hij
        noteSaltOrigin := by
          intro i
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ i.isLt
          by_cases hi : i.val < S.pool.notes.length
          · change match ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).origin with
              | .deposit l s => ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).salt = depositSalt9 l.val s ∧
                  s < (appendLane9 S.pool.lanes lane note.pairLeaf l).leaves.length
              | .spendOutput spIdx isRec => ∃ hsp : spIdx < S.pool.spends.length,
                  ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).salt =
                    d1NK9 isRec (S.pool.spends[spIdx]).inputNk (S.pool.spends[spIdx]).inputSalt
            rw [hGetLeft i.val hi]
            have hs := hInv.noteSaltOrigin ⟨i.val, hi⟩
            cases hOr : (S.pool.notes[i.val]).origin with
            | deposit l s =>
              rw [hOr] at hs
              refine ⟨hs.1, ?_⟩
              unfold appendLane9
              by_cases hl : l = lane
              · subst hl; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega
              · simp only [hl, ↓reduceIte]; exact hs.2
            | spendOutput spIdx isRec =>
              rw [hOr] at hs; exact hs
          · have hieq : i.val = S.pool.notes.length := by omega
            change match ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).origin with
              | .deposit l s => ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).salt = depositSalt9 l.val s ∧
                  s < (appendLane9 S.pool.lanes lane note.pairLeaf l).leaves.length
              | .spendOutput spIdx isRec => ∃ hsp : spIdx < S.pool.spends.length,
                  ((S.pool.notes ++ [note])[i.val]'(hNotesEq ▸ i.isLt)).salt =
                    d1NK9 isRec (S.pool.spends[spIdx]).inputNk (S.pool.spends[spIdx]).inputSalt
            rw [hGetEnd i.val hieq]
            exact ⟨rfl, by simp [appendLane9, seq, LaneState9.appendIndex]⟩
        spendsValid := by
          intro j
          obtain ⟨hi, hsp, hslt, hnf, hmem⟩ := hInv.spendsValid j
          have hlt : (S.pool.spends[j.val]).inputNoteIdx < (S.pool.notes ++ [note]).length := by simp; omega
          refine ⟨hlt, ?_, ?_, hnf, hmem⟩
          · change ((S.pool.notes ++ [note])[(S.pool.spends[j.val]).inputNoteIdx]'hlt).spent = true
            rw [hGetLeft _ hi]; exact hsp
          · change ((S.pool.notes ++ [note])[(S.pool.spends[j.val]).inputNoteIdx]'hlt).salt = (S.pool.spends[j.val]).inputSalt
            rw [hGetLeft _ hi]; exact hslt
        spendsDistinctNf := hInv.spendsDistinctNf
        spentNfFromSpend := hInv.spentNfFromSpend
        walletOwnedValid := by
          intro o ho
          dsimp only [depositPostState9] at ho
          cases hwd : walletDep with
          | none =>
            rw [hwd] at ho
            obtain ⟨hi, hnk, hown⟩ := hInv.walletOwnedValid o ho
            have hlt : o.noteIdx < (S.pool.notes ++ [note]).length := by simp; omega
            refine ⟨hlt, hnk, ?_⟩
            change ((S.pool.notes ++ [note])[o.noteIdx]'hlt).owner = _
            rw [hGetLeft _ hi]; exact hown
          | some depI =>
            rw [hwd] at ho
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with hoOld | rfl
            · obtain ⟨hi, hnk, hown⟩ := hInv.walletOwnedValid o hoOld
              have hlt : o.noteIdx < (S.pool.notes ++ [note]).length := by simp; omega
              refine ⟨hlt, hnk, ?_⟩
              change ((S.pool.notes ++ [note])[o.noteIdx]'hlt).owner = _
              rw [hGetLeft _ hi]; exact hown
            · have hlt : S.pool.notes.length < (S.pool.notes ++ [note]).length := by simp
              refine ⟨hlt, rfl, ?_⟩
              change ((S.pool.notes ++ [note])[S.pool.notes.length]'hlt).owner = _
              rw [hGetEnd _ rfl]
              exact hWalletOwner depI hwd }
  | checkpoint =>
    refine
      { masterV5 := hInv.masterV5
        seedEq := hInv.seedEq
        laneBound := hInv.laneBound
        ckptsNonempty := by simp [checkpointPostState9]
        ckptsPrefix := by
          intro c hc l
          simp only [checkpointPostState9, List.mem_append, List.mem_singleton] at hc
          rcases hc with hcOld | rfl
          · exact hInv.ckptsPrefix c hcOld l
          · exact List.prefix_refl _
        vaultExact := hInv.vaultExact
        noteInLane := hInv.noteInLane
        originsDistinct := hInv.originsDistinct
        noteSaltOrigin := hInv.noteSaltOrigin
        spendsValid := hInv.spendsValid
        spendsDistinctNf := hInv.spendsDistinctNf
        spentNfFromSpend := hInv.spentNfFromSpend
        walletOwnedValid := hInv.walletOwnedValid }
  | transfer inIdx inSk inNk outVal chgVal feeVal recOwner chgOwner walletRec walletChg
      hUnspent hOwner hBal hFresh outLane hLane hRoom hRecOwner hChgOwner =>
    set inNote := S.pool.notes[inIdx.val]
    set nf := nullifierNK9 inNk inNote.salt
    set spIdx := S.pool.spends.length
    set recSlt := d1NK9 true inNk inNote.salt
    set chgSlt := d1NK9 false inNk inNote.salt
    set recCm := noteCommit9 recOwner outVal.val cfg.assetId recSlt
    set chgCm := noteCommit9 chgOwner chgVal.val cfg.assetId chgSlt
    set leafIdx := (S.pool.lanes outLane).appendIndex
    set recNote : CreatedNote9 :=
      ⟨.spendOutput spIdx true, recOwner, outVal, cfg.assetId, recSlt, outLane, leafIdx, false, true, chgCm, false⟩
    set chgNote : CreatedNote9 :=
      ⟨.spendOutput spIdx false, chgOwner, chgVal, cfg.assetId, chgSlt, outLane, leafIdx, true, true, recCm, false⟩
    set leaf := pairHash9 true recCm chgCm
    set recRec : SpendRecord9 :=
      ⟨.privateTransfer, inIdx.val, inNk, inNote.salt, inNote.value, outVal, chgVal, feeVal,
        nf, recSlt, chgSlt, outLane, leafIdx⟩
    have hMarkSum := markSpent9_unspentValueSum S.pool.notes inIdx.val inIdx.isLt hUnspent
    have hMarkLen := markSpent9_length S.pool.notes inIdx.val
    set newNotes := markSpent9 S.pool.notes inIdx.val ++ [recNote, chgNote]
    set newSpends := S.pool.spends ++ [recRec]
    have hNotesEq : (transferPostState9 H dk enc40 cfg accountSeed S inIdx inNk outVal chgVal feeVal recOwner chgOwner outLane walletRec walletChg).pool.notes = newNotes := rfl
    have hSpendsEq : (transferPostState9 H dk enc40 cfg accountSeed S inIdx inNk outVal chgVal feeVal recOwner chgOwner outLane walletRec walletChg).pool.spends = newSpends := rfl
    have hNotesLen : newNotes.length = S.pool.notes.length + 2 := by simp [newNotes, hMarkLen]
    have hSpendsLen : newSpends.length = S.pool.spends.length + 1 := by simp [newSpends]
    have hNoteLeft : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (h : k < newNotes.length),
        newNotes[k]'h = if k = inIdx.val then { S.pool.notes[k]'hk with spent := true } else S.pool.notes[k]'hk := by
      intro k hk h
      have h1 : k < (markSpent9 S.pool.notes inIdx.val).length := by rw [hMarkLen]; exact hk
      have h2 := getElem_append_left_any (markSpent9 S.pool.notes inIdx.val) [recNote, chgNote] k h1 h
      exact h2.trans (markSpent9_getElem S.pool.notes inIdx.val k hk)
    have hNoteEnd0 : ∀ (k : ℕ) (hk : k = S.pool.notes.length) (h : k < newNotes.length),
        newNotes[k]'h = recNote :=
      fun k hk h => getElem_append_end0 (markSpent9 S.pool.notes inIdx.val) recNote [chgNote] k (hk.trans hMarkLen.symm) h
    have hNoteEnd1 : ∀ (k : ℕ) (hk : k = S.pool.notes.length + 1) (h : k < newNotes.length),
        newNotes[k]'h = chgNote :=
      fun k hk h => getElem_append_end1 (markSpent9 S.pool.notes inIdx.val) recNote chgNote k (by rw [hMarkLen]; exact hk) h
    have hSpLeft : ∀ (k : ℕ) (hk : k < S.pool.spends.length) (h : k < newSpends.length),
        newSpends[k]'h = S.pool.spends[k]'hk :=
      fun k hk h => getElem_append_left_any S.pool.spends [recRec] k hk h
    have hSpEnd : ∀ (k : ℕ) (hk : k = S.pool.spends.length) (h : k < newSpends.length),
        newSpends[k]'h = recRec :=
      fun k hk h => getElem_append_end0 S.pool.spends recRec [] k hk h
    refine
      { masterV5 := hInv.masterV5
        seedEq := hInv.seedEq
        laneBound := laneBound_append S.pool.lanes outLane leaf hInv.laneBound hRoom
        ckptsNonempty := hInv.ckptsNonempty
        ckptsPrefix := fun c hc l' =>
          prefix_append_lane S.pool.lanes outLane leaf (c.laneLeaves l') l' (hInv.ckptsPrefix c hc l')
        vaultExact := by
          change S.pool.vaultBalance - feeVal.val * cfg.assetMode.unitScale =
            cfg.rentMin + unspentValueSum9 newNotes * cfg.assetMode.unitScale
          have hTwo : unspentValueSum9 [recNote, chgNote] = outVal.val + chgVal.val := by
            simp [unspentValueSum9, recNote, chgNote]
          rw [unspentValueSum9_append, hTwo, hInv.vaultExact]
          have hSumEq : unspentValueSum9 (markSpent9 S.pool.notes inIdx.val) + (outVal.val + chgVal.val) + feeVal.val =
              unspentValueSum9 S.pool.notes := by
            have hValEq : (S.pool.notes[inIdx.val]).value.val = outVal.val + chgVal.val + feeVal.val := hBal
            omega
          have hMul : (unspentValueSum9 (markSpent9 S.pool.notes inIdx.val) + (outVal.val + chgVal.val)) *
              cfg.assetMode.unitScale + feeVal.val * cfg.assetMode.unitScale =
              unspentValueSum9 S.pool.notes * cfg.assetMode.unitScale := by
            rw [← add_mul, hSumEq]
          rw [← hMul]
          omega
        noteInLane := by
          intro i
          have hilt : i.val < S.pool.notes.length + 2 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          change let n := newNotes[i.val]'(hNotesEq ▸ i.isLt);
            n.asset = cfg.assetId ∧
            n.leafIdx < (appendLane9 S.pool.lanes outLane leaf n.lane).leaves.length ∧
            (appendLane9 S.pool.lanes outLane leaf n.lane).leaves.getD n.leafIdx zeroDigest24 = n.pairLeaf ∧
            (n.slot = true → n.secondOccupied = true)
          by_cases hi : i.val < S.pool.notes.length
          · rw [hNoteLeft i.val hi]
            obtain ⟨ha, hl, hgd, hocc⟩ := hInv.noteInLane ⟨i.val, hi⟩
            split_ifs
            · refine ⟨ha, ?_, ?_, hocc⟩
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte, List.length_append, List.length_singleton]; rw [hlEq] at hl; exact Nat.lt_succ_of_lt hl
                · simp only [hlEq, ↓reduceIte]; exact hl
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte]; rw [hlEq] at hl hgd; rw [getD_append_left _ _ _ hl]; exact hgd
                · simp only [hlEq, ↓reduceIte]; exact hgd
            · refine ⟨ha, ?_, ?_, hocc⟩
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte, List.length_append, List.length_singleton]; rw [hlEq] at hl; exact Nat.lt_succ_of_lt hl
                · simp only [hlEq, ↓reduceIte]; exact hl
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte]; rw [hlEq] at hl hgd; rw [getD_append_left _ _ _ hl]; exact hgd
                · simp only [hlEq, ↓reduceIte]; exact hgd
          · have hi2 : i.val = S.pool.notes.length ∨ i.val = S.pool.notes.length + 1 := by omega
            rcases hi2 with hEq | hEq
            · rw [hNoteEnd0 i.val hEq]
              refine ⟨rfl, ?_, ?_, fun h => by cases h⟩
              · simp [appendLane9, recNote, leafIdx, LaneState9.appendIndex]
              · simp only [appendLane9, recNote, ↓reduceIte]
                exact getD_append_last (S.pool.lanes outLane).leaves leaf
            · rw [hNoteEnd1 i.val hEq]
              refine ⟨rfl, ?_, ?_, fun _ => rfl⟩
              · simp [appendLane9, chgNote, leafIdx, LaneState9.appendIndex]
              · simp only [appendLane9, chgNote, ↓reduceIte]
                exact getD_append_last (S.pool.lanes outLane).leaves leaf
        originsDistinct := by
          intro i j hij
          have hilt : i.val < S.pool.notes.length + 2 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          have hjlt : j.val < S.pool.notes.length + 2 := hNotesLen ▸ (hNotesEq ▸ j.isLt)
          change (newNotes[i.val]'(hNotesEq ▸ i.isLt)).origin ≠ (newNotes[j.val]'(hNotesEq ▸ j.isLt)).origin
          have hOrigOld : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (h : k < newNotes.length),
              (newNotes[k]'h).origin = (S.pool.notes[k]'hk).origin := by
            intro k hk h; rw [hNoteLeft k hk h]; split_ifs <;> rfl
          have hNewNeOld : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (b : Bool),
              (S.pool.notes[k]).origin ≠ NoteOrigin9.spendOutput spIdx b := by
            intro k hk b hEq
            have hs := hInv.noteSaltOrigin ⟨k, hk⟩
            rw [hEq] at hs
            exact Nat.lt_irrefl _ hs.1
          by_cases hi : i.val < S.pool.notes.length <;> by_cases hj : j.val < S.pool.notes.length
          · rw [hOrigOld i.val hi, hOrigOld j.val hj]
            exact hInv.originsDistinct ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · rw [hOrigOld i.val hi]
            have hj2 : j.val = S.pool.notes.length ∨ j.val = S.pool.notes.length + 1 := by omega
            rcases hj2 with hEq | hEq
            · rw [hNoteEnd0 j.val hEq]; exact hNewNeOld i.val hi true
            · rw [hNoteEnd1 j.val hEq]; exact hNewNeOld i.val hi false
          · rw [hOrigOld j.val hj]
            have hi2 : i.val = S.pool.notes.length ∨ i.val = S.pool.notes.length + 1 := by omega
            rcases hi2 with hEq | hEq
            · rw [hNoteEnd0 i.val hEq]; exact (hNewNeOld j.val hj true).symm
            · rw [hNoteEnd1 i.val hEq]; exact (hNewNeOld j.val hj false).symm
          · have hi2 : i.val = S.pool.notes.length ∨ i.val = S.pool.notes.length + 1 := by omega
            have hj2 : j.val = S.pool.notes.length ∨ j.val = S.pool.notes.length + 1 := by omega
            rcases hi2 with h1 | h1 <;> rcases hj2 with h2 | h2
            · exact absurd (Fin.ext (by omega)) hij
            · rw [hNoteEnd0 i.val h1, hNoteEnd1 j.val h2]; simp [recNote, chgNote]
            · rw [hNoteEnd1 i.val h1, hNoteEnd0 j.val h2]; simp [recNote, chgNote]
            · exact absurd (Fin.ext (by omega)) hij
        noteSaltOrigin := by
          intro i
          have hilt : i.val < S.pool.notes.length + 2 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          change match (newNotes[i.val]'(hNotesEq ▸ i.isLt)).origin with
            | .deposit l s => (newNotes[i.val]'(hNotesEq ▸ i.isLt)).salt = depositSalt9 l.val s ∧
                s < (appendLane9 S.pool.lanes outLane leaf l).leaves.length
            | .spendOutput spI isRec => ∃ hsp : spI < newSpends.length,
                (newNotes[i.val]'(hNotesEq ▸ i.isLt)).salt =
                  d1NK9 isRec (newSpends[spI]'hsp).inputNk (newSpends[spI]'hsp).inputSalt
          by_cases hi : i.val < S.pool.notes.length
          · rw [hNoteLeft i.val hi]
            have hs := hInv.noteSaltOrigin ⟨i.val, hi⟩
            cases hOr : (S.pool.notes[i.val]).origin with
            | deposit l s =>
              rw [hOr] at hs
              split_ifs <;> simp only [hOr]
              · refine ⟨hs.1, ?_⟩
                unfold appendLane9
                by_cases hl : l = outLane
                · subst hl; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega
                · simp only [hl, ↓reduceIte]; exact hs.2
              · refine ⟨hs.1, ?_⟩
                unfold appendLane9
                by_cases hl : l = outLane
                · subst hl; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega
                · simp only [hl, ↓reduceIte]; exact hs.2
            | spendOutput spI b =>
              rw [hOr] at hs
              obtain ⟨hsp, hEq⟩ := hs
              have hsp' : spI < newSpends.length := by rw [hSpendsLen]; omega
              split_ifs <;> simp only [hOr]
              · refine ⟨hsp', ?_⟩; rw [hSpLeft spI hsp hsp']; exact hEq
              · refine ⟨hsp', ?_⟩; rw [hSpLeft spI hsp hsp']; exact hEq
          · have hi2 : i.val = S.pool.notes.length ∨ i.val = S.pool.notes.length + 1 := by omega
            have hsp : spIdx < newSpends.length := by rw [hSpendsLen]; omega
            rcases hi2 with hEq | hEq
            · rw [hNoteEnd0 i.val hEq]; refine ⟨hsp, ?_⟩; rw [hSpEnd spIdx rfl hsp]
            · rw [hNoteEnd1 i.val hEq]; refine ⟨hsp, ?_⟩; rw [hSpEnd spIdx rfl hsp]
        spendsValid := by
          intro j
          have hjlt : j.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ j.isLt)
          change let sp := newSpends[j.val]'(hSpendsEq ▸ j.isLt);
            ∃ hi : sp.inputNoteIdx < newNotes.length,
              (newNotes[sp.inputNoteIdx]'hi).spent = true ∧
              (newNotes[sp.inputNoteIdx]'hi).salt = sp.inputSalt ∧
              sp.nullifier = nullifierNK9 sp.inputNk sp.inputSalt ∧
              sp.nullifier ∈ insert nf S.pool.spentNullifiers
          by_cases hj : j.val < S.pool.spends.length
          · rw [hSpLeft j.val hj]
            obtain ⟨hi, hsp, hslt, hnf, hmem⟩ := hInv.spendsValid ⟨j.val, hj⟩
            have hi' : (S.pool.spends[j.val]).inputNoteIdx < newNotes.length :=
              Nat.lt_of_lt_of_le hi (by rw [hNotesLen]; omega)
            refine ⟨hi', ?_, ?_, hnf, Finset.mem_insert_of_mem hmem⟩
            · rw [hNoteLeft _ hi hi']; split_ifs <;> simp [hsp]
            · rw [hNoteLeft _ hi hi']; split_ifs <;> simp [hslt]
          · have hjeq : j.val = S.pool.spends.length := by omega
            rw [hSpEnd j.val hjeq]
            have hInLt : inIdx.val < newNotes.length := by rw [hNotesLen]; exact Nat.lt_of_lt_of_le inIdx.isLt (Nat.le_add_right _ _)
            refine ⟨hInLt, ?_, ?_, rfl, Finset.mem_insert_self _ _⟩
            · rw [hNoteLeft inIdx.val inIdx.isLt hInLt]; simp only [↓reduceIte]
            · rw [hNoteLeft inIdx.val inIdx.isLt hInLt]; simp only [↓reduceIte]; rfl
        spendsDistinctNf := by
          intro i j hij
          have hilt : i.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ i.isLt)
          have hjlt : j.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ j.isLt)
          change (newSpends[i.val]'(hSpendsEq ▸ i.isLt)).nullifier ≠ (newSpends[j.val]'(hSpendsEq ▸ j.isLt)).nullifier
          by_cases hi : i.val < S.pool.spends.length <;> by_cases hj : j.val < S.pool.spends.length
          · rw [hSpLeft i.val hi, hSpLeft j.val hj]
            exact hInv.spendsDistinctNf ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · have hjeq : j.val = S.pool.spends.length := by omega
            rw [hSpLeft i.val hi, hSpEnd j.val hjeq]
            intro hEq
            have hmem := (hInv.spendsValid ⟨i.val, hi⟩).2.2.2.2
            rw [hEq] at hmem; exact hFresh hmem
          · have hieq : i.val = S.pool.spends.length := by omega
            rw [hSpEnd i.val hieq, hSpLeft j.val hj]
            intro hEq
            have hmem := (hInv.spendsValid ⟨j.val, hj⟩).2.2.2.2
            rw [← hEq] at hmem; exact hFresh hmem
          · exact absurd (Fin.ext (by omega)) hij
        spentNfFromSpend := by
          intro nf' hnf'
          change nf' ∈ insert nf S.pool.spentNullifiers at hnf'
          rw [Finset.mem_insert] at hnf'
          rcases hnf' with rfl | hOld
          · have hlt : S.pool.spends.length < newSpends.length := by rw [hSpendsLen]; omega
            exact ⟨⟨S.pool.spends.length, hSpendsEq.symm ▸ hlt⟩, by
              change (newSpends[S.pool.spends.length]'hlt).nullifier = nf
              rw [hSpEnd _ rfl hlt]⟩
          · obtain ⟨j, hj⟩ := hInv.spentNfFromSpend nf' hOld
            have hlt : j.val < newSpends.length := by rw [hSpendsLen]; omega
            exact ⟨⟨j.val, hSpendsEq.symm ▸ hlt⟩, by
              change (newSpends[j.val]'hlt).nullifier = nf'
              rw [hSpLeft j.val j.isLt hlt]; exact hj⟩
        walletOwnedValid := by
          intro o ho
          dsimp only [transferPostState9] at ho
          have hOldOwn : ∀ o' ∈ S.wallet.owned,
              ∃ hi : o'.noteIdx < newNotes.length,
                o'.nk = deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) o'.keySrc ∧
                (newNotes[o'.noteIdx]'hi).owner =
                  splitOwner9 (walletAk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) o'.nk := by
            intro o' ho'
            obtain ⟨hi, hnk, hown⟩ := hInv.walletOwnedValid o' ho'
            have hi' : o'.noteIdx < newNotes.length := by rw [hNotesLen]; omega
            refine ⟨hi', hnk, ?_⟩
            rw [hNoteLeft _ hi hi']; split_ifs <;> exact hown
          have hRecBranch : ∀ (o' : OwnedNote9), o' ∈ (match walletRec with
              | some k => S.wallet.owned ++ ([⟨S.pool.notes.length, .issueAddr k,
                  deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) (.issueAddr k)⟩] : List OwnedNote9)
              | none => S.wallet.owned) →
              ∃ hi : o'.noteIdx < newNotes.length,
                o'.nk = deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) o'.keySrc ∧
                (newNotes[o'.noteIdx]'hi).owner =
                  splitOwner9 (walletAk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) o'.nk := by
            intro o' ho'
            cases hwr : walletRec with
            | none => rw [hwr] at ho'; exact hOldOwn o' ho'
            | some k =>
              rw [hwr] at ho'; simp only [List.mem_append, List.mem_singleton] at ho'
              rcases ho' with hoOld | rfl
              · exact hOldOwn o' hoOld
              · have hi' : S.pool.notes.length < newNotes.length := by rw [hNotesLen]; omega
                refine ⟨hi', rfl, ?_⟩
                change (newNotes[S.pool.notes.length]'hi').owner = _
                rw [hNoteEnd0 _ rfl hi']; exact hRecOwner k hwr
          cases hwc : walletChg with
          | false =>
            rw [hwc] at ho; simp only [Bool.false_eq_true, ↓reduceIte] at ho
            exact hRecBranch o ho
          | true =>
            rw [hwc] at ho; simp only [↓reduceIte, List.mem_append, List.mem_singleton] at ho
            rcases ho with ho1 | rfl
            · exact hRecBranch o ho1
            · have hi' : S.pool.notes.length + 1 < newNotes.length := by rw [hNotesLen]; omega
              refine ⟨hi', rfl, ?_⟩
              change (newNotes[S.pool.notes.length + 1]'hi').owner = _
              rw [hNoteEnd1 _ rfl hi']; exact hChgOwner hwc }
  | withdrawal inIdx inSk inNk wdVal chgVal feeVal chgOwner walletChg
      hPos hUnspent hOwner hBal hFresh outLane hLane hRoom hChgOwner =>
    set inNote := S.pool.notes[inIdx.val]
    set nf := nullifierNK9 inNk inNote.salt
    set spIdx := S.pool.spends.length
    set chgSlt := d1NK9 false inNk inNote.salt
    set chgCm := noteCommit9 chgOwner chgVal.val cfg.assetId chgSlt
    set leafIdx := (S.pool.lanes outLane).appendIndex
    set chgNote : CreatedNote9 :=
      ⟨.spendOutput spIdx false, chgOwner, chgVal, cfg.assetId, chgSlt, outLane, leafIdx, false, false, zeroDigest24, false⟩
    set leaf := pairHash9 false chgCm zeroDigest24
    set recRec : SpendRecord9 :=
      ⟨.withdrawal, inIdx.val, inNk, inNote.salt, inNote.value, wdVal, chgVal, feeVal,
        nf, zeroDigest24, chgSlt, outLane, leafIdx⟩
    have hMarkSum := markSpent9_unspentValueSum S.pool.notes inIdx.val inIdx.isLt hUnspent
    have hMarkLen := markSpent9_length S.pool.notes inIdx.val
    set newNotes := markSpent9 S.pool.notes inIdx.val ++ [chgNote]
    set newSpends := S.pool.spends ++ [recRec]
    have hNotesEq : (withdrawalPostState9 H dk enc40 cfg accountSeed S inIdx inNk wdVal chgVal feeVal chgOwner outLane walletChg).pool.notes = newNotes := rfl
    have hSpendsEq : (withdrawalPostState9 H dk enc40 cfg accountSeed S inIdx inNk wdVal chgVal feeVal chgOwner outLane walletChg).pool.spends = newSpends := rfl
    have hNotesLen : newNotes.length = S.pool.notes.length + 1 := by simp [newNotes, hMarkLen]
    have hSpendsLen : newSpends.length = S.pool.spends.length + 1 := by simp [newSpends]
    have hNoteLeft : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (h : k < newNotes.length),
        newNotes[k]'h = if k = inIdx.val then { S.pool.notes[k]'hk with spent := true } else S.pool.notes[k]'hk := by
      intro k hk h
      have h1 : k < (markSpent9 S.pool.notes inIdx.val).length := by rw [hMarkLen]; exact hk
      have h2 := getElem_append_left_any (markSpent9 S.pool.notes inIdx.val) [chgNote] k h1 h
      exact h2.trans (markSpent9_getElem S.pool.notes inIdx.val k hk)
    have hNoteEnd : ∀ (k : ℕ) (hk : k = S.pool.notes.length) (h : k < newNotes.length),
        newNotes[k]'h = chgNote :=
      fun k hk h => getElem_append_end0 (markSpent9 S.pool.notes inIdx.val) chgNote [] k (hk.trans hMarkLen.symm) h
    have hSpLeft : ∀ (k : ℕ) (hk : k < S.pool.spends.length) (h : k < newSpends.length),
        newSpends[k]'h = S.pool.spends[k]'hk :=
      fun k hk h => getElem_append_left_any S.pool.spends [recRec] k hk h
    have hSpEnd : ∀ (k : ℕ) (hk : k = S.pool.spends.length) (h : k < newSpends.length),
        newSpends[k]'h = recRec :=
      fun k hk h => getElem_append_end0 S.pool.spends recRec [] k hk h
    refine
      { masterV5 := hInv.masterV5
        seedEq := hInv.seedEq
        laneBound := laneBound_append S.pool.lanes outLane leaf hInv.laneBound hRoom
        ckptsNonempty := hInv.ckptsNonempty
        ckptsPrefix := fun c hc l' =>
          prefix_append_lane S.pool.lanes outLane leaf (c.laneLeaves l') l' (hInv.ckptsPrefix c hc l')
        vaultExact := by
          change S.pool.vaultBalance - (wdVal.val + feeVal.val) * cfg.assetMode.unitScale =
            cfg.rentMin + unspentValueSum9 newNotes * cfg.assetMode.unitScale
          have hOne : unspentValueSum9 [chgNote] = chgVal.val := by
            simp [unspentValueSum9, chgNote]
          rw [unspentValueSum9_append, hOne, hInv.vaultExact]
          have hSumEq : unspentValueSum9 (markSpent9 S.pool.notes inIdx.val) + chgVal.val + (wdVal.val + feeVal.val) =
              unspentValueSum9 S.pool.notes := by
            have hValEq : (S.pool.notes[inIdx.val]).value.val = wdVal.val + chgVal.val + feeVal.val := hBal
            omega
          have hMul : (unspentValueSum9 (markSpent9 S.pool.notes inIdx.val) + chgVal.val) *
              cfg.assetMode.unitScale + (wdVal.val + feeVal.val) * cfg.assetMode.unitScale =
              unspentValueSum9 S.pool.notes * cfg.assetMode.unitScale := by
            rw [← add_mul, hSumEq]
          rw [← hMul]
          omega
        noteInLane := by
          intro i
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          change let n := newNotes[i.val]'(hNotesEq ▸ i.isLt);
            n.asset = cfg.assetId ∧
            n.leafIdx < (appendLane9 S.pool.lanes outLane leaf n.lane).leaves.length ∧
            (appendLane9 S.pool.lanes outLane leaf n.lane).leaves.getD n.leafIdx zeroDigest24 = n.pairLeaf ∧
            (n.slot = true → n.secondOccupied = true)
          by_cases hi : i.val < S.pool.notes.length
          · rw [hNoteLeft i.val hi]
            obtain ⟨ha, hl, hgd, hocc⟩ := hInv.noteInLane ⟨i.val, hi⟩
            split_ifs
            · refine ⟨ha, ?_, ?_, hocc⟩
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte, List.length_append, List.length_singleton]; rw [hlEq] at hl; exact Nat.lt_succ_of_lt hl
                · simp only [hlEq, ↓reduceIte]; exact hl
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte]; rw [hlEq] at hl hgd; rw [getD_append_left _ _ _ hl]; exact hgd
                · simp only [hlEq, ↓reduceIte]; exact hgd
            · refine ⟨ha, ?_, ?_, hocc⟩
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte, List.length_append, List.length_singleton]; rw [hlEq] at hl; exact Nat.lt_succ_of_lt hl
                · simp only [hlEq, ↓reduceIte]; exact hl
              · unfold appendLane9
                by_cases hlEq : (S.pool.notes[i.val]).lane = outLane
                · simp only [hlEq, ↓reduceIte]; rw [hlEq] at hl hgd; rw [getD_append_left _ _ _ hl]; exact hgd
                · simp only [hlEq, ↓reduceIte]; exact hgd
          · have hEq : i.val = S.pool.notes.length := by omega
            rw [hNoteEnd i.val hEq]
            refine ⟨rfl, ?_, ?_, fun h => by cases h⟩
            · simp [appendLane9, chgNote, leafIdx, LaneState9.appendIndex]
            · simp only [appendLane9, chgNote, ↓reduceIte]
              exact getD_append_last (S.pool.lanes outLane).leaves leaf
        originsDistinct := by
          intro i j hij
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          have hjlt : j.val < S.pool.notes.length + 1 := hNotesLen ▸ (hNotesEq ▸ j.isLt)
          change (newNotes[i.val]'(hNotesEq ▸ i.isLt)).origin ≠ (newNotes[j.val]'(hNotesEq ▸ j.isLt)).origin
          have hOrigOld : ∀ (k : ℕ) (hk : k < S.pool.notes.length) (h : k < newNotes.length),
              (newNotes[k]'h).origin = (S.pool.notes[k]'hk).origin := by
            intro k hk h; rw [hNoteLeft k hk h]; split_ifs <;> rfl
          have hNewNeOld : ∀ (k : ℕ) (hk : k < S.pool.notes.length),
              (S.pool.notes[k]).origin ≠ NoteOrigin9.spendOutput spIdx false := by
            intro k hk hEq
            have hs := hInv.noteSaltOrigin ⟨k, hk⟩
            rw [hEq] at hs
            exact Nat.lt_irrefl _ hs.1
          by_cases hi : i.val < S.pool.notes.length <;> by_cases hj : j.val < S.pool.notes.length
          · rw [hOrigOld i.val hi, hOrigOld j.val hj]
            exact hInv.originsDistinct ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · have hjeq : j.val = S.pool.notes.length := by omega
            rw [hOrigOld i.val hi, hNoteEnd j.val hjeq]
            exact hNewNeOld i.val hi
          · have hieq : i.val = S.pool.notes.length := by omega
            rw [hNoteEnd i.val hieq, hOrigOld j.val hj]
            exact (hNewNeOld j.val hj).symm
          · exact absurd (Fin.ext (by omega)) hij
        noteSaltOrigin := by
          intro i
          have hilt : i.val < S.pool.notes.length + 1 := hNotesLen ▸ (hNotesEq ▸ i.isLt)
          change match (newNotes[i.val]'(hNotesEq ▸ i.isLt)).origin with
            | .deposit l s => (newNotes[i.val]'(hNotesEq ▸ i.isLt)).salt = depositSalt9 l.val s ∧
                s < (appendLane9 S.pool.lanes outLane leaf l).leaves.length
            | .spendOutput spI isRec => ∃ hsp : spI < newSpends.length,
                (newNotes[i.val]'(hNotesEq ▸ i.isLt)).salt =
                  d1NK9 isRec (newSpends[spI]'hsp).inputNk (newSpends[spI]'hsp).inputSalt
          by_cases hi : i.val < S.pool.notes.length
          · rw [hNoteLeft i.val hi]
            have hs := hInv.noteSaltOrigin ⟨i.val, hi⟩
            cases hOr : (S.pool.notes[i.val]).origin with
            | deposit l s =>
              rw [hOr] at hs
              split_ifs <;> simp only [hOr]
              · refine ⟨hs.1, ?_⟩
                unfold appendLane9
                by_cases hl : l = outLane
                · subst hl; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega
                · simp only [hl, ↓reduceIte]; exact hs.2
              · refine ⟨hs.1, ?_⟩
                unfold appendLane9
                by_cases hl : l = outLane
                · subst hl; simp only [↓reduceIte, List.length_append, List.length_singleton]; omega
                · simp only [hl, ↓reduceIte]; exact hs.2
            | spendOutput spI b =>
              rw [hOr] at hs
              obtain ⟨hsp, hEq⟩ := hs
              have hsp' : spI < newSpends.length := by rw [hSpendsLen]; omega
              split_ifs <;> simp only [hOr]
              · refine ⟨hsp', ?_⟩; rw [hSpLeft spI hsp hsp']; exact hEq
              · refine ⟨hsp', ?_⟩; rw [hSpLeft spI hsp hsp']; exact hEq
          · have hEq : i.val = S.pool.notes.length := by omega
            have hsp : spIdx < newSpends.length := by rw [hSpendsLen]; omega
            rw [hNoteEnd i.val hEq]; refine ⟨hsp, ?_⟩; rw [hSpEnd spIdx rfl hsp]
        spendsValid := by
          intro j
          have hjlt : j.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ j.isLt)
          change let sp := newSpends[j.val]'(hSpendsEq ▸ j.isLt);
            ∃ hi : sp.inputNoteIdx < newNotes.length,
              (newNotes[sp.inputNoteIdx]'hi).spent = true ∧
              (newNotes[sp.inputNoteIdx]'hi).salt = sp.inputSalt ∧
              sp.nullifier = nullifierNK9 sp.inputNk sp.inputSalt ∧
              sp.nullifier ∈ insert nf S.pool.spentNullifiers
          by_cases hj : j.val < S.pool.spends.length
          · rw [hSpLeft j.val hj]
            obtain ⟨hi, hsp, hslt, hnf, hmem⟩ := hInv.spendsValid ⟨j.val, hj⟩
            have hi' : (S.pool.spends[j.val]).inputNoteIdx < newNotes.length :=
              Nat.lt_of_lt_of_le hi (by rw [hNotesLen]; omega)
            refine ⟨hi', ?_, ?_, hnf, Finset.mem_insert_of_mem hmem⟩
            · rw [hNoteLeft _ hi hi']; split_ifs <;> simp [hsp]
            · rw [hNoteLeft _ hi hi']; split_ifs <;> simp [hslt]
          · have hjeq : j.val = S.pool.spends.length := by omega
            rw [hSpEnd j.val hjeq]
            have hInLt : inIdx.val < newNotes.length := by rw [hNotesLen]; exact Nat.lt_of_lt_of_le inIdx.isLt (Nat.le_add_right _ _)
            refine ⟨hInLt, ?_, ?_, rfl, Finset.mem_insert_self _ _⟩
            · rw [hNoteLeft inIdx.val inIdx.isLt hInLt]; simp only [↓reduceIte]
            · rw [hNoteLeft inIdx.val inIdx.isLt hInLt]; simp only [↓reduceIte]; rfl
        spendsDistinctNf := by
          intro i j hij
          have hilt : i.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ i.isLt)
          have hjlt : j.val < S.pool.spends.length + 1 := hSpendsLen ▸ (hSpendsEq ▸ j.isLt)
          change (newSpends[i.val]'(hSpendsEq ▸ i.isLt)).nullifier ≠ (newSpends[j.val]'(hSpendsEq ▸ j.isLt)).nullifier
          by_cases hi : i.val < S.pool.spends.length <;> by_cases hj : j.val < S.pool.spends.length
          · rw [hSpLeft i.val hi, hSpLeft j.val hj]
            exact hInv.spendsDistinctNf ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
          · have hjeq : j.val = S.pool.spends.length := by omega
            rw [hSpLeft i.val hi, hSpEnd j.val hjeq]
            intro hEq
            have hmem := (hInv.spendsValid ⟨i.val, hi⟩).2.2.2.2
            rw [hEq] at hmem; exact hFresh hmem
          · have hieq : i.val = S.pool.spends.length := by omega
            rw [hSpEnd i.val hieq, hSpLeft j.val hj]
            intro hEq
            have hmem := (hInv.spendsValid ⟨j.val, hj⟩).2.2.2.2
            rw [← hEq] at hmem; exact hFresh hmem
          · exact absurd (Fin.ext (by omega)) hij
        spentNfFromSpend := by
          intro nf' hnf'
          change nf' ∈ insert nf S.pool.spentNullifiers at hnf'
          rw [Finset.mem_insert] at hnf'
          rcases hnf' with rfl | hOld
          · have hlt : S.pool.spends.length < newSpends.length := by rw [hSpendsLen]; omega
            exact ⟨⟨S.pool.spends.length, hSpendsEq.symm ▸ hlt⟩, by
              change (newSpends[S.pool.spends.length]'hlt).nullifier = nf
              rw [hSpEnd _ rfl hlt]⟩
          · obtain ⟨j, hj⟩ := hInv.spentNfFromSpend nf' hOld
            have hlt : j.val < newSpends.length := by rw [hSpendsLen]; omega
            exact ⟨⟨j.val, hSpendsEq.symm ▸ hlt⟩, by
              change (newSpends[j.val]'hlt).nullifier = nf'
              rw [hSpLeft j.val j.isLt hlt]; exact hj⟩
        walletOwnedValid := by
          intro o ho
          dsimp only [withdrawalPostState9] at ho
          have hOldOwn : ∀ o' ∈ S.wallet.owned,
              ∃ hi : o'.noteIdx < newNotes.length,
                o'.nk = deriveNk9 H dk enc40 (walletFull9 H cfg.poolBytes cfg.domainBytes accountSeed) o'.keySrc ∧
                (newNotes[o'.noteIdx]'hi).owner =
                  splitOwner9 (walletAk9 H dk cfg.poolBytes cfg.domainBytes accountSeed) o'.nk := by
            intro o' ho'
            obtain ⟨hi, hnk, hown⟩ := hInv.walletOwnedValid o' ho'
            have hi' : o'.noteIdx < newNotes.length := by rw [hNotesLen]; omega
            refine ⟨hi', hnk, ?_⟩
            rw [hNoteLeft _ hi hi']; split_ifs <;> exact hown
          cases hwc : walletChg with
          | false =>
            rw [hwc] at ho; simp only [Bool.false_eq_true, ↓reduceIte] at ho
            exact hOldOwn o ho
          | true =>
            rw [hwc] at ho; simp only [↓reduceIte, List.mem_append, List.mem_singleton] at ho
            rcases ho with hoOld | rfl
            · exact hOldOwn o hoOld
            · have hi' : S.pool.notes.length < newNotes.length := by rw [hNotesLen]; omega
              refine ⟨hi', rfl, ?_⟩
              change (newNotes[S.pool.notes.length]'hi').owner = _
              rw [hNoteEnd _ rfl hi']; exact hChgOwner hwc }

/-- **Headline Reachable-State Invariant**: every state reachable after any finite history
of deposits, checkpoints, transfers, and withdrawals (SOL or SPL) satisfies `StateInv9`. -/
theorem reachable9_invariants
    (H : V2.KeysProof.Bytes → V2.KeysProof.Bytes → B32)
    (dk : B32 → Digest24) (enc40 : Digest24 → B40)
    (cfg : PoolConfig9) (accountSeed : B32) {S : SystemState9 cfg}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S) :
    StateInv9 H dk enc40 cfg accountSeed S := by
  induction hReach with
  | refl => exact initState9_inv H dk enc40 cfg accountSeed
  | tail _ hStep ih => exact step9_preserves_inv H dk enc40 cfg accountSeed ih hStep

/-! ## 5. Key Corollaries for Any Reachable State: Solvency, Merkle Inclusion, Nullifier Freshness -/

/-- **Vault solvency for any unspent note in a reachable state**: covers withdrawal + fee
(or fee alone for transfers) above `cfg.rentMin`. -/
theorem reachable9_vault_covers_unspent
    {H dk enc40 cfg accountSeed S}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (i : Fin S.pool.notes.length)
    (hUnspent : (S.pool.notes[i.val]).spent = false)
    {outVal chgVal feeVal : ℕ}
    (hBal : (S.pool.notes[i.val]).value.val = outVal + chgVal + feeVal) :
    cfg.rentMin + (outVal + feeVal) * cfg.assetMode.unitScale ≤ S.pool.vaultBalance ∧
    cfg.rentMin + feeVal * cfg.assetMode.unitScale ≤ S.pool.vaultBalance := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  have hGe := unspentValueSum9_ge_elem S.pool.notes i.val i.isLt hUnspent
  have h1 : outVal + feeVal ≤ unspentValueSum9 S.pool.notes := by omega
  have h2 : feeVal ≤ unspentValueSum9 S.pool.notes := by omega
  have hm1 := Nat.mul_le_mul_right cfg.assetMode.unitScale h1
  have hm2 := Nat.mul_le_mul_right cfg.assetMode.unitScale h2
  rw [hInv.vaultExact]
  exact ⟨by omega, by omega⟩

/-- **24-level Merkle inclusion for any checkpointed note in a reachable state**. -/
theorem reachable9_merkle_inclusion
    {H dk enc40 cfg accountSeed S}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (i : Fin S.pool.notes.length)
    (c : Checkpoint9) (hc : c ∈ S.pool.checkpoints)
    (hInCkpt : (S.pool.notes[i.val]).leafIdx < (c.laneLeaves (S.pool.notes[i.val]).lane).length) :
    b3Fold9 (S.pool.notes[i.val]).secondOccupied (S.pool.notes[i.val]).commitment 24
      (fullNotePath9 c S.pool.notes[i.val]) = c.globalRoot := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  obtain ⟨_, hLaneLt, hLeafEq, _⟩ := hInv.noteInLane i
  have hPref := hInv.ckptsPrefix c hc (S.pool.notes[i.val]).lane
  have hBound : (S.pool.notes[i.val]).leafIdx < 2 ^ 20 := by
    have := hInv.laneBound (S.pool.notes[i.val]).lane
    unfold LaneState9.appendIndex at this
    omega
  obtain ⟨rest, hRest⟩ := hPref
  have hGet : (c.laneLeaves (S.pool.notes[i.val]).lane).getD (S.pool.notes[i.val]).leafIdx zeroDigest24 =
      (S.pool.notes[i.val]).pairLeaf := by
    rw [← hLeafEq, ← hRest, getD_append_left _ _ _ hInCkpt]
  exact b3Fold9_fullNotePath9 c S.pool.notes[i.val] hBound hGet

/-- **D1 salt uniqueness across distinct created notes in any reachable state**. -/
theorem reachable9_salt_unique
    {H dk enc40 cfg accountSeed S}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoSalt : ¬ SaltFamilyCollision9)
    (i j : Fin S.pool.notes.length) (hne : i ≠ j) :
    (S.pool.notes[i.val]).salt ≠ (S.pool.notes[j.val]).salt := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  intro hEq
  apply hNoSalt
  have hOrigNe := hInv.originsDistinct i j hne
  have hi := hInv.noteSaltOrigin i
  have hj := hInv.noteSaltOrigin j
  cases hoi : (S.pool.notes[i.val]).origin with
  | deposit l₁ s₁ =>
    rw [hoi] at hi
    cases hoj : (S.pool.notes[j.val]).origin with
    | deposit l₂ s₂ =>
      rw [hoj] at hj
      have hp : (l₁.val, s₁) ≠ (l₂.val, s₂) := by
        intro h; apply hOrigNe; rw [hoi, hoj]
        have hl : l₁ = l₂ := Fin.ext (Prod.mk.inj h).1
        have hs : s₁ = s₂ := (Prod.mk.inj h).2
        rw [hl, hs]
      exact .depositDeposit l₁.val l₂.val s₁ s₂ hp (hi.1.symm.trans (hEq.trans hj.1))
    | spendOutput sp₂ b₂ =>
      rw [hoj] at hj
      obtain ⟨_, hs2⟩ := hj
      exact .depositD1 l₁.val s₁ b₂ _ _ (hi.1.symm.trans (hEq.trans hs2))
  | spendOutput sp₁ b₁ =>
    rw [hoi] at hi
    obtain ⟨hsp1, hs1⟩ := hi
    cases hoj : (S.pool.notes[j.val]).origin with
    | deposit l₂ s₂ =>
      rw [hoj] at hj
      exact .depositD1 l₂.val s₂ b₁ _ _ (hj.1.symm.trans (hEq.symm.trans hs1))
    | spendOutput sp₂ b₂ =>
      rw [hoj] at hj
      obtain ⟨hsp2, hs2⟩ := hj
      by_cases hspEq : sp₁ = sp₂
      · subst hspEq
        have hb : b₁ ≠ b₂ := fun h => hOrigNe (by rw [hoi, hoj, h])
        exact .d1D1 b₁ b₂ _ _ _ _ (fun h => hb (Prod.mk.inj h).1) (hs1.symm.trans (hEq.trans hs2))
      · have hpair : ((S.pool.spends[sp₁]).inputNk, (S.pool.spends[sp₁]).inputSalt) ≠
            ((S.pool.spends[sp₂]).inputNk, (S.pool.spends[sp₂]).inputSalt) := by
          intro hp
          have hnk := (Prod.mk.inj hp).1
          have hslt := (Prod.mk.inj hp).2
          have hnf1 := (hInv.spendsValid ⟨sp₁, hsp1⟩).2.2.2.1
          have hnf2 := (hInv.spendsValid ⟨sp₂, hsp2⟩).2.2.2.1
          apply hInv.spendsDistinctNf ⟨sp₁, hsp1⟩ ⟨sp₂, hsp2⟩ (fun h => hspEq (congrArg Fin.val h))
          rw [hnf1, hnf2, hnk, hslt]
        exact .d1D1 b₁ b₂ _ _ _ _ (fun h => hpair (Prod.mk.inj h).2) (hs1.symm.trans (hEq.trans hs2))

/-- **Unspent nullifier freshness in any reachable state**: absent `HistoryNoCollision9`
violations (`SaltFamilyCollision9` or `NullifierCollision9`), the nullifier of ANY unspent
note in `S` is fresh (`∉ S.pool.spentNullifiers`). -/
theorem reachable9_unspent_nullifier_fresh
    {H dk enc40 cfg accountSeed S}
    (hReach : Reachable9 H dk enc40 cfg accountSeed S)
    (hNoColl : HistoryNoCollision9)
    (i : Fin S.pool.notes.length)
    (hUnspent : (S.pool.notes[i.val]).spent = false)
    (nk : Digest24) :
    nullifierNK9 nk (S.pool.notes[i.val]).salt ∉ S.pool.spentNullifiers := by
  have hInv := reachable9_invariants H dk enc40 cfg accountSeed hReach
  intro hMem
  obtain ⟨j, hjEq⟩ := hInv.spentNfFromSpend _ hMem
  obtain ⟨hInIdx, hInSpent, hInSalt, hSpNf, _⟩ := hInv.spendsValid j
  have hNe : i ≠ ⟨(S.pool.spends[j.val]).inputNoteIdx, hInIdx⟩ := by
    intro hEq
    have hv : i.val = (S.pool.spends[j.val]).inputNoteIdx := congrArg Fin.val hEq
    have hEqNote : S.pool.notes[i.val] = S.pool.notes[(S.pool.spends[j.val]).inputNoteIdx] := by
      congr 1
    rw [hEqNote] at hUnspent
    rw [hUnspent] at hInSpent
    cases hInSpent
  have hSaltNe : (S.pool.notes[i.val]).salt ≠ (S.pool.spends[j.val]).inputSalt := by
    rw [← hInSalt]
    exact reachable9_salt_unique hReach hNoColl.1 i ⟨(S.pool.spends[j.val]).inputNoteIdx, hInIdx⟩ hNe
  exact hNoColl.2 nk (S.pool.notes[i.val]).salt (S.pool.spends[j.val]).inputNk (S.pool.spends[j.val]).inputSalt
    ⟨fun hp => hSaltNe (Prod.mk.inj hp).2, (hjEq.symm.trans hSpNf)⟩

#print axioms merklePathFold_subtreePath9
#print axioms appendFoldStep9_root
#print axioms appendFoldStep9_carry
#print axioms b3Fold9_fullNotePath9
#print axioms reachable9_invariants
#print axioms reachable9_vault_covers_unspent
#print axioms reachable9_merkle_inclusion
#print axioms reachable9_salt_unique
#print axioms reachable9_unspent_nullifier_fresh

end V2.Complete9
