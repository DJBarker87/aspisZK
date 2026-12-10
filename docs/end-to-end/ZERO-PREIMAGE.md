# Zero-Preimage Hypothesis for `noteCommitment` (`M-F1-7`)

> **Status**: **SEPARATE NAMED HYPOTHESIS — UNADOPTED (pending owner decision)**.  
> **Verdict**: **`ZEROPRE=EXTRA`** — zero-preimage resistance of `noteCommitment` does **not** follow from collision resistance of the adopted kind (`Poseidon2CR3Bound`), as proved formally by the black-box separation theorem `AspisE2E.UtxoConservation.cr_does_not_imply_zero_preimage` (`proofs/end-to-end/E2EUtxoConservation.lean`).  
> **Target Pin**: HVZK pin `codex/hvzk-pin-20261209` (`e2463e06235`).

---

## 1. Exact Statement

In the 8-lane depth-20 pair-leaf forest (`R0P/Semantics.lean:47-58`, `E2EUtxoConservation.lean:76,104-135`), every unallocated leaf slot in a depth-20 lane tree holds the canonical empty pair leaf:
$$\mathrm{emptyLeaf} := \mathrm{nodeCompress}(\mathrm{zeroDigest}, \mathrm{zeroDigest}), \qquad \mathrm{zeroDigest} := (0,0,0,0,0,0,0,0) \in \mathbb{F}_{2^{31}-1}^8.$$
Note the two levels of the depth-24 Merkle tree:
- **Height 0 (note slot level)**: each pair leaf holds two 8-limb note commitments `(firstCommitment, secondCommitment)`. For an unallocated pair leaf, both height-0 children are **`zeroDigest`**.
- **Height 1 (pair leaf level)**: the pair leaf digest itself is `nodeCompress firstCommitment secondCommitment`, so an unallocated pair leaf equals **`emptyLeaf = nodeCompress zeroDigest zeroDigest`**.

The exact hypothesis kept separate (and **not adopted**) in `proofs/end-to-end/E2EUtxoConservation.lean` is that **no spent note commitment equals `zeroDigest`** (the height-0 slot-0 child of `emptyLeaf`, so no valid spend witness can form a pair leaf matching `emptyLeaf` on slot 0 without a `nodeCompress` collision):

### 1.1 Deterministic / Sequence-Local Form (`E2EUtxoConservation.lean:549-552`)

```lean
def HasNoteCommitmentZeroPreimage : Prop :=
  ∃ p : NotePreimage, p.commit = zeroDigest

def SeqNoteCommitmentZeroPreimage (events : List LedgerEvent) (extW : Nat → Option SpendWitness) : Prop :=
  ∃ p ∈ seqNotePreimages events extW, p.commit = zeroDigest
```

where `NotePreimage.commit p = noteCommitment p.owner (p.value.val : M31) p.assetId p.salt`. In `utxo_conservation_dichotomy_split` (`E2EUtxoConservation.lean`), the combinatorial core is explicitly 3-way:
$$\text{Conservation} \;\lor\; \mathrm{SeqPoseidon2Collision}(\text{events}, \text{extW}) \;\lor\; \mathrm{SeqNoteCommitmentZeroPreimage}(\text{events}, \text{extW}).$$

### 1.2 Computational / Query-Bounded Form (`E2EUtxoConservation.lean`, UNADOPTED)

```lean
def NoteCommitmentZeroPreimageBound {Ω : Type}
    (prob : (Ω → Prop) → ℚ)
    (Q_P_tot : Nat)
    (ε_zero : Nat → ℚ)
    (zeroPreFound : Ω → Prop) : Prop :=
  (∀ (E1 E2 : Ω → Prop), (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2) ∧
  (∀ ω, zeroPreFound ω → HasNoteCommitmentZeroPreimage) ∧
  prob zeroPreFound ≤ ε_zero Q_P_tot
```

In `utxo_conservation_from_poseidon2_cr`, `NoteCommitmentZeroPreimageBound` is passed as an **independent named hypothesis** alongside the adopted 3-primitive collision-resistance assumption `Poseidon2CR3Bound` (`nodeCompress`, `noteCommitment`, `ownerKey`), never folded into `Poseidon2CR3Bound`.

---

## 2. Why It Is Needed (The Slot-0 / Empty-Leaf Attack)

Suppose an adversary wants to mint value out of thin air — spending a note that was **never created** by any deposit (`AS8D`) or prior spend output (`ASQ8`) — while respecting all three adopted assumptions:
1. verifier soundness (`SpendRelationCore` holds for the extracted witness `w`),
2. nullifier uniqueness (`(ledgerNullifiers events).Nodup`),
3. authentic anchors (`pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves` for an earlier checkpoint snapshot whose leaves all came from earlier deposits/terminals), and
4. collision resistance of `nodeCompress`, `noteCommitment`, and `ownerKey`.

Consider the depth-24 Merkle path `w.path` of an extracted witness `w` pointing to **any unallocated index `idx ≥ (laneLeaves lane).length`** (`idx < 2^20`) in an authentic checkpoint snapshot:
1. By `merkle_path_24_in_forest_or_local_collision` (`E2EUtxoConservation.lean:781`), under `nodeCompress` collision resistance, the height-1 pair-leaf digest of `w` must equal the leaf stored at `(lane, idx)`:
   $$\mathrm{nodeCompress}(w.\mathrm{pair.firstCommitment},\; w.\mathrm{pair.secondCommitment}) = \mathrm{emptyLeaf} = \mathrm{nodeCompress}(\mathrm{zeroDigest},\; \mathrm{zeroDigest}).$$
2. Applying `nodeCompress` collision resistance once more forces:
   $$w.\mathrm{pair.firstCommitment} = \mathrm{zeroDigest} \quad \text{and} \quad w.\mathrm{pair.secondCommitment} = \mathrm{zeroDigest}.$$
3. Now inspect the two slots of `w.pair` under `AspisPool.V7PairLeafOccupancy.PairLeaf` (`V7PairLeafOccupancy.lean:36-76`):
   - **Slot 1 (`(w.path 0).1 = true`) is ALREADY blocked without zero-preimage**: `SelectedSlotIsSpendable true` requires `pair.secondOccupied = 1`, which by `pair.Valid` requires `pair.secondSentinel * pair.secondOccupancyInverse = 1`, forcing `pair.secondCommitment 7 ≠ 0` (`valid_occupied_second_sentinel_ne_zero`). That immediately contradicts `pair.secondCommitment = zeroDigest`.
   - **Slot 0 (`(w.path 0).1 = false`) is UNCONDITIONALLY spendable**: `V7PairLeafOccupancy.first_slot_is_spendable` sets `SelectedSlotIsSpendable false := True`. There is **no** occupancy flag, sentinel, or non-zero constraint on `pair.firstCommitment`.
4. Therefore, if an adversary can find **any** tuple `(sk, value, assetId, salt)` with `value ∈ (0, 2^30)` such that
   $$\mathrm{noteCommitment}(\mathrm{ownerKey}(sk),\; \mathrm{value},\; \mathrm{assetId},\; \mathrm{salt}) = \mathrm{zeroDigest},$$
   then setting `w.pair := ⟨zeroDigest, 0, zeroDigest, 0⟩` satisfies **every clause** of `SpendRelationCore` (`PairLeaf.Valid`, `SelectedSlotIsSpendable false`, `pair.firstCommitment = zeroDigest`, sibling `zeroDigest`, valid depth-24 Merkle proof to any checkpoint root at any unallocated slot `idx`, and valid nullifier `nullifierHash sk salt`), **without causing any collision in `nodeCompress`, `noteCommitment`, or `ownerKey`**!
   - The adversary spends an uncreated note of value `value` (e.g., `2^30 - 1`) and withdraws it from the Pool vault, violating UTXO conservation (`totalWithdrawn > totalDeposited`).
   - Note that the `(zeroDigest, zeroDigest)` pair-leaf compression is **not** a `nodeCompress` collision because the witness pair `(zeroDigest, zeroDigest)` equals the empty-leaf pair `(zeroDigest, zeroDigest)`.

---

## 3. Does It Follow From Collision Resistance of the Adopted Kind, or Is It Genuinely Extra?

**Verdict: `ZEROPRE=EXTRA` — it is genuinely extra and does NOT follow from collision resistance of the adopted kind.**

### 3.1 Formal Black-Box Separation (Kernel-Proved in Lean)

Collision resistance of `H : α → DigestM31` constrains only **pairs** `(x, y)` with `x ≠ y` and `H(x) = H(y)`. It says nothing about whether a specific target point `zeroDigest ∈ DigestM31` has an easy-to-find preimage.

In `proofs/end-to-end/E2EUtxoConservation.lean`, we prove the exact black-box separation theorem **`cr_does_not_imply_zero_preimage`** (and its specialization **`cr_does_not_imply_zero_preimage_noteCommitment`**):
- Given **any** hash function `H : α → DigestM31` and **any** chosen input `x₀ : α`, define the involution `swapWithZero (H x₀) : DigestM31 → DigestM31` that exchanges `H(x₀)` and `zeroDigest` while fixing all other digests, and set
  $$H'(x) := \mathrm{swapWithZero}(H(x_0))(H(x)).$$
- Because `swapWithZero (H x₀)` is a **bijection** (`swapWithZero_injective`),
  $$\forall x, y : \alpha, \qquad H'(x) = H'(y) \iff H(x) = H(y).$$
- Hence `H'` has the **exact same collision set and exact same collision-resistance advantage** as `H` against **every** adversary class (query-bounded, time-bounded, non-uniform, or quantum), with **zero** security loss.
- Yet `H'(x₀) = zeroDigest` trivially: a **0-query** adversary breaks zero-preimage resistance of `H'` with **probability 1**.

### 3.2 Why Known-Preimage Reductions and Domain Separation Do Not Close the Gap

One might ask whether the Pool/circuit already possesses a known dummy preimage `x_dummy` with `noteCommitment(x_dummy) = zeroDigest`, in which case any adversary finding a spend preimage `x_spend ≠ x_dummy` with `noteCommitment(x_spend) = zeroDigest` would immediately produce a `noteCommitment` collision `(x_spend, x_dummy)`.

That does **not** hold for Aspis:
- `noteCommitment` (`R0P/Semantics.lean:47-51`, `crates/aspis-statement/src/spend.rs:146-167`) initializes the width-16 Poseidon2 sponge with `(0^8, 0x4153_0003, 18, 0^6)` and absorbs 3 chunks through 3 calls to `poseidonPermutation`.
- `zeroDigest = 0^8` is the algebraic zero vector, **not** the output of `noteCommitment` on any known input. Finding a dummy preimage `x_dummy` with `noteCommitment(x_dummy) = zeroDigest` is itself the zero-preimage problem.
- Likewise, `nodeCompress` CR and `ownerKey` CR do not imply `noteCommitment` zero-preimage resistance, because the slot-0 attack uses identical inputs `(zeroDigest, zeroDigest)` to `nodeCompress` and only a single secret key `sk` to `ownerKey`.

### 3.3 Owner Decision Options

Because `ZEROPRE=EXTRA`, closing M-F1-7 requires an explicit owner decision between two clean options:
1. **Option A — Adopt `NoteCommitmentZeroPreimageBound` (zero code/circuit change)**: in the ideal-permutation / random-oracle model for Poseidon2 (the same heuristic backing the already-adopted Poseidon2 CR assumption), finding a preimage of the fixed target `zeroDigest` in `Q_P_tot` queries has probability at most `Q_P_tot / (2^31 - 1)^8` — strictly dominated by the already-adopted birthday CR term `3 · Q_P_tot^2 / (2 · (2^31 - 1)^8)` for every `Q_P_tot ≥ 1`.
2. **Option B — Eliminate the assumption at the circuit/Pool level (future pin)**: enforce `pair.firstCommitment ≠ zeroDigest` (e.g., an occupancy sentinel/inverse on slot 0 in `V7PairLeafOccupancy`, matching slot 1), or define `emptyLeaf` as a domain-separated hash not equal to `nodeCompress zeroDigest zeroDigest`. Under Option B, the slot-0 empty-leaf attack is blocked purely by `PairLeaf.Valid` + `nodeCompress` CR, with no zero-preimage assumption at all.

---

## 4. Exact Probability Term as a Multiple of `2^-100`

Over the 8-limb M31 digest space `|M31Exact|^8 = (2^31 - 1)^8 > 2^247` (`poseidon2DigestCard_ge_2pow247`), each Poseidon2 evaluation hits the fixed target `zeroDigest` with probability at most `1 / (2^31 - 1)^8 ≤ 1 / 2^247`:

$$\varepsilon_{\mathrm{zero}}(Q_{P,\mathrm{tot}}) := \mathrm{epsZeroPreimage}(Q_{P,\mathrm{tot}}) = \frac{Q_{P,\mathrm{tot}}}{(2^{31}-1)^8} \le \frac{Q_{P,\mathrm{tot}}}{2^{247}}.$$

All bounds below are **kernel-proved in Lean** (`proofs/end-to-end/E2EUtxoConservation.lean`, `[propext, Classical.choice, Quot.sound]` only):

| Regime | Query Budget `Q_P_tot` | Exact Bound as a Multiple of `2^-100` | Lean Theorem |
|---|---|---|---|
| **General (unconditional in `Q_P_tot`)** | Any `Q_P_tot : Nat` | **`2^-147 · (Q_P_tot / 2^100)`** | `epsZeroPreimage_le_2pow100` |
| **At extreme budget `Q_P_tot ≤ 2^100`** | `Q_P_tot ≤ 2^100` | **`2^-47 · 2^-100`** (`= 2^-147`) | `epsZeroPreimage_le_2pow100_at_budget` |
| **With literal extractor + Pool overhead (unconditional)** | `Q_P_tot = Q_P + 8,081 · k` | **`2^-134 · ((Q_P + k) / 2^100)`** (`8,081 / 2^147 ≤ 1 / 2^134`) | `epsZeroPreimage_with_extractor_overhead_le_2pow100` |
| **With overhead at `Q_P, k ≤ 2^100`** | `Q_P, k ≤ 2^100` | **`2^-33 · 2^-100`** (`2 · 2^-134 = 2^-133`) | Immediate corollary of above |
| **Realistic adversary (`Q_P ≤ 2^64, k ≤ 2^30`)** | `Q_P + 8,081 · k ≤ 2^65` | **`≤ 2^-82 · 2^-100`** (`= 2^-182`) | Immediate from `epsZeroPreimage_le_2pow100` |

By comparison, the already-adopted 3-primitive birthday collision term is `epsP2Coll Q_P_tot = 3 · Q_P_tot^2 / (2 · (2^31 - 1)^8) ≤ (3 / 2^48) · (Q_P_tot / 2^100)` (`epsP2Coll_le_2pow100`), which is **`~2^99` times larger** than `epsZeroPreimage` at `Q_P_tot = 2^100`. Thus, while `NoteCommitmentZeroPreimageBound` is **logically extra (`ZEROPRE=EXTRA`)**, its numeric contribution to the `2^-100` error budget is negligible (`≤ 2^-134 · ((Q_P + k) / 2^100)`).
