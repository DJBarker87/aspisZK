# M-F1-7 Phase A Result — `utxo_conservation_from_poseidon2_cr`

> **Phase E (job `e2ef17e`) supersedes statements below about the Pool count (`81` per transaction, assumed) and the unadopted status of `NoteCommitmentZeroPreimageBound`: see §21 to §25. Pool count proved: 64 per accepted instruction (`PERTX=64`); zero-preimage ADOPTED 9 Dec 2026 ~20:35 GMT ("Adopt now, remove later").**

> **Job**: `gm-e2ef17` (Phase A)  
> **Target Pin**: HVZK pin `codex/hvzk-pin-20261209` (`e2463e06235f896abaddf85aafd7ad17fdcc056c`), QUICK prover translation, 32-bit wasm page (`AspisX1` verifier changed via muted `copy_residual`; `AspisX2` Pool byte-identical to `main`).  
> **Branch**: `codex/e2e-f17-20261209` (pushed to `archive` only; `main` untouched).  
> **Build Host**: `BUILD_USER@BUILD_HOST`, root `OFFLOADS/codex-e2e-f17-20261209`, read-only pin3 cache `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (unchanged transitive imports only; zero HVZK-cone rebuild).

---

## 1. Executive Summary

All four Phase A deliverables for **M-F1-7** (`utxo_conservation_from_poseidon2_cr`) are complete and kernel-verified with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only):

| Deliverable | File(s) | Status | Key Result |
|---|---|---|---|
| **1. Exact Statement & `2^-100` Error Budget** | `proofs/end-to-end/E2EUtxoConservation.lean` (`L1646-L1869`) | **PROVED** | Exact Lean statement `utxo_conservation_from_poseidon2_cr`, adversary & work metric pinned per `AGENTS.md` §2, each error term explicitly bounded as a multiple of `2^-100`. |
| **2. Combinatorial Core + Concrete Non-Vacuity** | `proofs/end-to-end/E2EUtxoConservation.lean` (`L781-L1640`), `proofs/end-to-end/E2EPoseidon16.lean`, `proofs/end-to-end/E2EUtxoConservationNonVacuity.lean` | **PROVED & NON-VACUOUS** | Pure deterministic conservation theorem `utxo_conservation_core` + dichotomy `utxo_conservation_dichotomy` from exact upstream M-F1-3 / M-F1-5 / M-F1-6 conclusions; concrete 5-event `deposit(100) → privateTransfer(70+28, fee 2) → withdrawal(50+19, fee 1)` witness over real `M31Exact` + real `R0P.poseidonPermutation` (`50 + 3 + 47 = 100`, 90 kernel-checked Poseidon2 permutations). |
| **3. Extractor Cost Scoping & Plan** | `docs/end-to-end/EXTRACTOR-COST.md` | **SCOPED** | Full stage-by-stage audit of `GSByteJointSpendExtractor*` + `SpendRelation.checkM31`: `≤ 80` literal (`57` CSE) Poseidon2 permutations/candidate × `≤ 100` candidates = `≤ 8,000` literal (`5,700` CSE) perms/spend, `0` new SHA-256 queries; `Q_P_tot ≤ Q_P + 8,081 · k`; two-stage formalization plan (zero new axioms). |
| **4. Phase A Report** | `docs/end-to-end/M-F1-7-RESULT.md` | **COMPLETE** | Full receipts, `#print axioms`, assumptions, HVZK-cone list, and Phase B roadmap. |

---

## 2. Exact Statement, Adversary Class, Work Metric, and `2^-100` Bounds

### 2.1 Adversary Class & Work Metric (Per `AGENTS.md` §2)

- **Adversary**: **unaided adversary** `A` (F1 scope — no honest-user proofs, deposits, or spend transcripts; F2 honest-user traffic is explicitly deferred) interacting adaptively with a single-master Pool program (`AspisX2`, byte-identical to `main`), the SHA-256 Fiat–Shamir random oracle, and the Poseidon2 permutation oracle.
- **Work metric (D4 / query-bounded ideal-permutation model)**:
  - `Q_H : Nat` — SHA-256 random-oracle queries issued by `A` (each verifier run / proof attempt charges `Q_H`, matching M-F1-3's `E2ENativeDebitsJoin` / `E2EVerifierSoundness`).
  - `Q_P : Nat` — Poseidon2 width-16 permutation (`R0P.poseidonPermutation`) queries issued directly by `A`.
  - `k : Nat` — number of committed Pool transactions in the sequence `events` (`AS8D` deposits, `AS8C` checkpoints, `ASQ8` terminal spends).
  - **Reduction query budget** for `B = (A, Pool, E)` (`docs/end-to-end/EXTRACTOR-COST.md` §3):
    $$Q_{P,\mathrm{tot}} = Q_P + 8{,}081\,k \quad (\text{where } 8{,}000\,k \text{ is the literal extractor bound and } 81\,k \text{ is on-chain Pool compression}), \qquad Q_{H,\mathrm{tot}} = Q_H.$$
- **Standard-model caveat (explicit, no silent swap)**: in the non-ideal concrete-Poseidon2 standard model, collision resistance requires bounding total field/bit operations `T_B = T_A + T_pool(k) + k · T_ext` (dominated by Stage 2 GS/RR decoding, `21,377,328` field-pair samples), NOT only `Q_P_tot`. See `docs/end-to-end/EXTRACTOR-COST.md` §4 & §6 (Stage B2).

### 2.2 Exact Lean Statement (`E2EUtxoConservation.lean:1698-1748`)

```lean
theorem utxo_conservation_from_poseidon2_cr
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (events : Ω → List LedgerEvent)
    (extW : Ω → Nat → Option SpendWitness)
    (eps_sound eps_marker : ℚ) (Q_P_tot : Nat)
    (hSound :
      eventProb (fun ω => ¬ (∀ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8)
          (pub : R0P.Public M31),
          (events ω)[i]'hi = .terminal laneId pub →
          ∃ w, extW ω i = some w ∧ SpendRelationCore pub w)) ≤ eps_sound)
    (hMarker :
      eventProb (fun ω => ¬ (ledgerNullifiers (events ω)).Nodup) ≤ eps_marker)
    (hAuthentic :
      ∀ ω, ∀ (i : Nat) (hi : i < (events ω).length) (laneId : Fin 8) (pub : R0P.Public M31),
        (events ω)[i]'hi = .terminal laneId pub →
        ∃ (cIdx : Nat) (hc : cIdx < i) (laneLeaves : Fin 8 → List DigestM31),
          (events ω)[cIdx]'(Nat.lt_trans hc hi) = .checkpoint laneLeaves ∧
          pub.anchor = forestGlobalRoot nodeCompress emptyLeaf laneLeaves ∧
          ∀ (lane : Fin 8) (leaf : DigestM31), leaf ∈ laneLeaves lane →
            ∃ (eIdx : Nat) (he : eIdx < cIdx),
              ((events ω)[eIdx]'(Nat.lt_trans he (Nat.lt_trans hc hi))).pairLeaf = some leaf)
    (hP2CR : Poseidon2FullCRBound events extW Q_P_tot) :
    eventProb (fun ω =>
      ¬ (totalWithdrawn (events ω) + totalFees (events ω) +
           unspentValue (events ω) (extW ω) ≤ totalDeposited (events ω) ∧
         totalWithdrawn (events ω) + totalFees (events ω) +
           unspentDistinctValue (events ω) (extW ω) ≤ totalDeposited (events ω) ∧
         totalWithdrawn (events ω) + totalFees (events ω) ≤ totalDeposited (events ω)))
      ≤ eps_sound + eps_marker + epsP2CR Q_P_tot
```

### 2.3 Error Terms as Multiples of `2^-100` (With Query Counts)

| Error Term | Exact Formula | Query Count | Bound as Multiple of `2^-100` | Lean Theorem / Reference |
|---|---|---|---|---|
| **`ε_sound`** (verifier knowledge soundness across `≤ k` accepted spends) | `k · ε_R1(Q_H)` where `ε_R1(Q_H)` is M-F1-3's concrete R1 verifier soundness bound (at `Q_H ≤ 2^80`: `ε_R1(Q_H) ≤ c_sound · 2^-100` per M-F1-3 / `E2E-SCOPE.md` §1) | `Q_H` SHA-256 ROM queries, `k` spends | `k · (ε_R1(Q_H) · 2^100) · 2^-100` (from M-F1-3 `E2ENativeDebitsJoin` on pin3; pending HVZK-pin soundness cone replay) | M-F1-3 (`codex/e2e-f13-20261209`, `7f8864b4bc1`, `docs/end-to-end/M-F1-3-RESULT.md`) |
| **`ε_marker`** (nullifier double-spend / marker collision) | **Exact soundness value: `ε_marker = 0`** (M-F1-5 proves `(committedNullifiers pool ts).Nodup` deterministically: equal nullifiers always derive the same marker PDA and abort; a 224-bit SHA-256 marker-seed collision only rejects two *distinct* nullifiers — liveness, never conservation).<br>**Conservative 224-bit marker-injectivity term** (matching `E2E-SCOPE.md`): `epsMarker224 Q k = (Q + k)^2 / 2^225` | `Q` SHA-256 queries + `k` txs | **`0 · 2^-100`** (for conservation soundness);<br>conservative `epsMarker224`: **`≤ 2^-25 · (Q + k) · 2^-100`** for `Q + k ≤ 2^100` | M-F1-5 (`codex/ds-inv-20261208`, `7f7ddd1594d`, `PoolDoubleSpendSeq4.lean:1115-1167`); `epsMarker224_le_2pow100` (`E2EUtxoConservation.lean:1776`) |
| **`ε_P2CR`** (adopted Poseidon2 CR + zero-preimage across 4 primitives over `|M31Exact|^8 = (2^31-1)^8 > 2^247`) | `epsP2CR Q_P_tot = (2 · Q_P_tot^2 + Q_P_tot) / 2^247` | `Q_P_tot = Q_P + 8,081 · k` Poseidon2 permutations (`Q_P` adversary + `8,000 · k` extractor + `81 · k` Pool) | Without overhead (`Q_P_tot ≤ 2^100`): **`≤ 2^-46 · Q_P_tot · 2^-100`**;<br>With full `8,081 · k` extractor + Pool overhead (`Q_P, k ≤ 2^100`): **`≤ 2^-20 · (Q_P + k) · 2^-100`** | `epsP2CR_le_2pow100` (`E2EUtxoConservation.lean:1795`), `epsP2CR_with_extractor_overhead_le_2pow100` (`E2EUtxoConservation.lean:1811`) |

**Key security finding surfaced by formalization**:
1. **Zero-preimage of `noteCommitment` is strictly necessary**: in `V7PairLeafOccupancy.lean:73-76` (`first_slot_is_spendable`), slot 0 of any `PairLeaf` is unconditionally spendable, while unallocated lane-tree slots hold `emptyLeaf = nodeCompress zeroDigest zeroDigest`. Collision resistance of `nodeCompress`, `noteCommitment`, and `ownerKey` alone does **not** rule out spending slot 0 of an unallocated empty leaf if an adversary finds a note preimage with `noteCommitment (ownerKey sk) value asset salt = zeroDigest`. `Poseidon2FullCRBound` therefore includes all four Poseidon2 clauses (`nodeCompress`, `noteCommitment`, `ownerKey` collisions, plus `noteCommitment` zero-preimage, adding `Q_P_tot / 2^247`).
2. **`ε_marker = 0` for conservation**: because `markerKey` (`programs/aspis-pool/src/nullifier.rs:53-161`) is deterministic, identical canonical nullifiers always collide on the same marker account and fail with `NullifierAlreadySpent`. We record both `ε_marker = 0` (exact) and `epsMarker224 ≤ 2^-25 · (Q + k) · 2^-100` (conservative, matching `E2E-SCOPE.md`).

---

## 3. What Is Proved (Phase A)

1. **Ported Forest Model (`proofs/end-to-end/E2EMerkleForestModel.lean`)**:
   - Ported verbatim from M-F1-6 (`codex/e2e-f16-20261209`, `349d6fe1524`) with zero modifications; provides `emptyNode`, `subtreeAt`, `forestSuperRoot`, `forestGlobalRoot`, `merklePathFold`, and `HasCompressionCollision`.
2. **Exact Combinatorial Core (`proofs/end-to-end/E2EUtxoConservation.lean`)**:
   - `merkleRoot_eq_merklePathFold` (`L156`): exact equality between `R0P.merkleRoot` (depth 24) and `E2EMerkleForestModel.merklePathFold`.
   - `merkle_path_24_in_forest_or_local_collision` (`L781`): any depth-24 Merkle path ending at `forestGlobalRoot nodeCompress emptyLeaf laneLeaves` either starts from `nodeCompress pair.firstCommitment pair.secondCommitment` equal to a leaf in `laneLeaves` (or `emptyLeaf`), or exhibits a **sequence-local** `nodeCompress` collision in `seqCompressInputs`.
   - `spent_note_mem_createdNotes` (`L999`): under `LedgerHypotheses` and `¬ SeqPoseidon2Break`, every spent note `(inputCommitment pub w, w.inputValue.val)` belongs to `createdNotes events extW` (recovering the exact note value via `noteCommitment` collision resistance + `m31_natCast_inj_lt_2pow30`, and ruling out empty-leaf slot 0 via `¬ SeqNoteCommitmentZeroPreimage` and empty-slot-1 via `PairLeaf.Valid` + `SelectedSlotIsSpendable`).
   - `spentNotes_nodup` (`L1341`): under `hNullifiersNodup` + `¬ SeqNoteCommitmentCollision` + `¬ SeqOwnerKeyCollision`, `spentNotesList` has no duplicate commitments (hence no duplicate `(commitment, value)` entries), because equal commitments force equal `(ownerKey sk, salt)` which forces equal `sk` (`ownerKey` CR), hence equal `nullifierHash sk salt`, contradicting `hNullifiersNodup`.
   - `spentNotes_le_createdNotes` (`L1419`): multiset inclusion `spentNotes events extW ≤ createdNotes events extW`.
   - `notesValue_spentNotes_eq_withdrawn_add_fees_add_outputs` (`L1458`): exact accounting identity `notesValue (spentNotes) = totalWithdrawn + totalFees + notesValue (spendOutputNotes)` from `SpendRelationCore`'s value balance `inputValue = outputValue + changeValue + fee_amount`.
   - **`utxo_conservation_core`** (`L1586`): proves simultaneously from `LedgerHypotheses events extW` and `¬ SeqPoseidon2Break events extW`:
     - `spentNotes ≤ createdNotes`;
     - **exact multiset conservation**: `totalWithdrawn + totalFees + unspentValue = totalDeposited`;
     - `totalWithdrawn + totalFees + unspentValue ≤ totalDeposited`;
     - `totalWithdrawn + totalFees + unspentDistinctValue ≤ totalDeposited`;
     - `totalWithdrawn + totalFees ≤ totalDeposited`.
   - **`utxo_conservation_dichotomy`** (`L1622`): unconditional `(conservation) ∨ SeqPoseidon2Break events extW`.
   - **`utxo_conservation_from_poseidon2_cr`** (`L1698`): probabilistic union bound `≤ eps_sound + eps_marker + epsP2CR Q_P_tot`.
   - **`epsMarker224_le_2pow100`** (`L1776`), **`epsP2CR_le_2pow100`** (`L1795`), **`epsP2CR_with_extractor_overhead_le_2pow100`** (`L1811`): exact `2^-100`-multiple bounds.
3. **Linear-Time Verified Poseidon2 Mirror (`proofs/end-to-end/E2EPoseidon16.lean`)**:
   - Flat 16-word `Nat` state `S16` + 8-word digest `D8` mirroring `R0P.poseidonPermutation` modulo `P = 2147483647`, with kernel-proved equivalence theorems `perm16_spec`, `ownerKey8_spec`, `nullifierHash8_spec`, `noteCommitment8_spec`, `nodeCompress8_spec`.
   - Note: avoids Lean 4 kernel's O(P) recursion on `Nat.add _ P` / `Nat.sub _ lit` by writing `PM + a % PM` and `addP 1095962629 right.d7`.
4. **Concrete Non-Vacuity Witness (`proofs/end-to-end/E2EUtxoConservationNonVacuity.lean`)**:
   - Concrete 5-event ledger over **real `M31Exact = ZMod 2147483647`** and **real `R0P.poseidonPermutation`**:
     - Event 0: `deposit` 100 to Alice (`c0`, lane 0, slot 0);
     - Event 1: `checkpoint` 1 (`lane 0 = [leaf0]`, lanes 1–7 empty);
     - Event 2: `privateTransfer` (fee 2): Alice spends `c0` (100) → 70 to Bob (`c1`) + 28 change to Alice (`c2`, sentinel `c2[7] = 82450682`, inverse `358410337` mod `P`);
     - Event 3: `checkpoint` 2 (`lane 0 = [leaf0, leaf1]`, lanes 1–7 empty);
     - Event 4: `withdrawal` (fee 1): Bob spends `c1` (70) → 50 withdrawn + 19 change to Bob (`c3`).
   - `utxo_conservation_non_vacuous`: discharges **both** `LedgerHypotheses witnessEvents witnessExtW` and `¬ SeqPoseidon2Break witnessEvents witnessExtW` (90 kernel-verified Poseidon2 permutations across all 72 unique `nodeCompress` input pairs, 6 note preimages, 2 secret keys, 2 nullifiers) and instantiates `utxo_conservation_core` to obtain `totalDeposited = 100`, `totalWithdrawn = 50`, `totalFees = 3`, `unspentValue = 47`, and `50 + 3 + 47 = 100`.

---

## 4. What Is Assumed (With Exact References)

### 4.1 Adopted Cryptographic Assumption
- **`Poseidon2FullCRBound`** (`E2EUtxoConservation.lean:1663`, adopted per owner decision, 9 Dec 2026): query-bounded collision resistance of `nodeCompress`, `noteCommitment`, and `ownerKey`, plus zero-preimage resistance of `noteCommitment`, bounded by `epsP2CR Q_P_tot = (2 · Q_P_tot^2 + Q_P_tot) / 2^247`. This is passed as an explicit theorem hypothesis (zero global `axiom`).

### 4.2 Upstream Proved Theorems Consumed as Hypotheses (Exact Shapes)
`LedgerHypotheses` (`E2EUtxoConservation.lean:404`) takes ONLY the exact conclusions of the upstream proved theorems:
1. **M-F1-3 (`codex/e2e-f13-20261209`, `7f8864b4bc1`, `docs/end-to-end/M-F1-3-RESULT.md`)**: `E2ENativeDebitsJoin.native_debits_backed_unaided` + `GSByteJointSpendExtractor.returned_valid` → every accepted terminal spend has an extracted witness satisfying `AspisR1.SpendRelation.Rspend` (whose spend-accounting clauses are `SpendRelationCore` verbatim from `proofs/foundations/relayer-updates/SpendRelation.lean:16-47` and `proofs/foundations/core/R1InputWitnessCore.lean:13-22`).
2. **M-F1-5 (`codex/ds-inv-20261208`, `7f7ddd1594d`, `PoolDoubleSpendSeq4.lean:1115-1167`)**: `PoolSeq4.pool_sequence_no_double_spend` (single master) → `(committedNullifiers pool ts).Nodup` (mirrored verbatim as `(ledgerNullifiers events).Nodup`).
3. **M-F1-6 (`codex/e2e-f16-20261209`, `349d6fe1524`, `E2ELeafProvenanceInvariant.lean`, `REVIEW-gm-e2ef16b.md`)**: `checkpoint_tree_sequence_invariant(_with_p2cr)` → every accepted terminal spend's anchor equals `forestGlobalRoot nodeCompress emptyLeaf laneLeaves` of a strictly earlier checkpoint snapshot whose leaves were all inserted by strictly earlier deposits or terminals.
4. **M-F1-9 (`wip/e2e-exh`, `06be99afbc3`, `E2E-EXH-RESULT.md`)**: instruction-dispatch exhaustiveness (`AS8D`, `AS8C`, `ASQ8` + non-mutating/rejected variants) ensuring no unmodeled Pool opcode mutates the forest, nullifier set, or vault balance.

### 4.3 HVZK-Pin Changed Modules NOT Rebuilt in Phase A (Explicit List)
Per the quiet build-host directive, modules modified between `main` (`f8885630f3c`) and the HVZK pin (`e2463e06235`) were **NOT** replayed in Phase A:
- **Verifier & Prover translations**: `proofs/extracted/relayer-base/verifier/src/AspisX1/{Funs,Types}.lean`, `build/proofs/frozen-pin/pin/packages/client-quick/src/ProverAspis/{Funs,Types}.lean`, `build/proofs/frozen-pin/pin/packages/verifier/SHA256SUMS`.
- **Copy-residual & soundness cone**: `proofs/foundations/core/R0P/{Copy,CopyDegMuted,CopyMuted,HelperTotal,LogUpChain,LogUpChainMuted}.lean`, `proofs/foundations/relayer-updates/R0P/SemDegFamilies.lean`, `proofs/soundness/verifier-and-pool/refine/{AspisHonestCopyZero,AspisSemBCopyResidual,AspisSemanticCopyTransport}.lean`.
- **Transitive consequence**: `proofs/foundations/relayer-updates/SpendRelation.lean` and `proofs/foundations/core/R0P/Semantics.lean` are byte-identical to `main`, but transitively import `R0P/Copy.lean` (via `R1InputPairSelection → R1SpendSemantics → R0P/PositivityChain`). Rather than rebuilding that cone, `E2EUtxoConservation.lean` imports ONLY HVZK-unchanged modules from `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (`R0P.Core`, `R0P.Poseidon`, `AspisV8R15.ExactTowerBase`, `AspisFormal.Pool.V7PairLeafOccupancy`, `PublicOptionShape`) and reproduces `R0P/Semantics.lean:24-71` and `SpendRelation.lean:16-47` verbatim over the exact imported `R0P.poseidonPermutation`.

---

## 5. Build Receipts & `#print axioms` Audit

All compiles ran on `BUILD_USER@BUILD_HOST` one at a time (`-j1 -M7000 -DElab.async=false`), under `nice -n 19` in dedicated systemd scopes (`CPUQuota=150% MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256`), with `72 GiB` free disk (`≥ 60 GiB` floor). Source base revision: `e2463e06235f896abaddf85aafd7ad17fdcc056c`.

| Target Module | Exit | Wall Time | Peak RSS | Swap | Source SHA-256 | `.olean` SHA-256 | `#print axioms` |
|---|---:|---:|---:|---:|---|---|---|
| `E2EMerkleForestModel` | `0` | `0:03.39` | `1,928,168 KiB` (`1.84 GiB`) | `0` | `f4c72fe3e6111b5856891991d88bd1138cb3a828d1c73a7a33c9bf78a7724ce9` | `04989572b16550eb41fa58d1f7d35e3c798a55993d981e692932dc0baa072b57` | `[propext, Classical.choice, Quot.sound]` |
| `E2EUtxoConservation` | `0` | `0:06.00` | `3,551,052 KiB` (`3.39 GiB`) | `0` | `ef2c8944cfe1253d12123cf7f97c25cc4bbd686f25d65e9a3d891788a1d709e6` | `dfe0cd5f60f3f8634e127dafcd96f3b8134ea4ac47d9b8da02405091f1061394` | `[propext, Classical.choice, Quot.sound]` (all 11 audited theorems) |
| `E2EPoseidon16` | `0` | `0:09.81` | `3,988,736 KiB` (`3.80 GiB`) | `0` | `a764a8918bd4f013b6c2edda8dbf83a3046da8b274d8d37fa7ed2c906ade02b9` | `130217165a37f2b895bd195493bdc13de8904ac6f6faf753c0babc7e08491e4c` | `[propext, Classical.choice, Quot.sound]` (all 5 spec theorems) |
| `E2EUtxoConservationNonVacuity` | `0` | `0:17.26` | `3,791,816 KiB` (`3.62 GiB`) | `0` | `4c07afb8010255525392bb34381404128350ca75a52658b6291a877a4961cf9d` | `230b499e6c7dc4e055cd73b2034e2aff941a0a9b599ff63c728db54d44ce37cc` | `[propext, Classical.choice, Quot.sound]` (`witness_hyps`, `witness_no_poseidon2_break`, `utxo_conservation_non_vacuous`) |

Zero warnings, zero errors, zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms across all four modules.

---

## 6. What Remains (Phase B Roadmap)

1. **HVZK-pin soundness cone replay & 1-line `Rspend → SpendRelationCore` bridge**: once the HVZK soundness cone (`AspisX1` / `R0P/Copy.lean` / `SpendRelation.lean` / M-F1-3) is replayed on `e2463e06235`, import `SpendRelation` directly and prove the definitional projection `AspisR1.SpendRelation.Rspend pub w → SpendRelationCore pub w` (plus `R0P.Semantics` identity by `rfl`).
2. **Extractor Poseidon2 query-cost proof (`EXTRACTOR-COST.md` §6, Stage B1)**: formalize `checkM31WithP2Count ≤ 80` and lift via `CandidateListWitnessExtract.scanCount_le_100` to prove `Q_P_tot ≤ Q_P + 8,081 · k` with zero new axioms.
3. **Single-master Pool-to-`LedgerEvent` projection bridge**: unify the concrete transaction-sequence carriers of M-F1-3 (`E2ENativeDebitsJoin`), M-F1-5 (`PoolDoubleSpendSeq4`), M-F1-6 (`E2ELeafProvenanceInvariant`), and M-F1-9 (`E2E-EXH`) into one Pool execution trace projecting to `events : List LedgerEvent` (also discharging `SplHostParametricity` / multi-oracle SPL accounting from M-F1-3).
4. **Standard-model runtime bound (`EXTRACTOR-COST.md` §6, Stage B2)** (optional hardening beyond ideal-permutation Poseidon2): discharge `RawExtractorCostComposedBin.LedgerRefinement e (params Q) Q` for the fixed Aspis R1 GS/RR parameters.
5. **F2 honest-user traffic** (separate milestone): extend the unaided F1 adversary to adaptive honest-user deposits/spends using the HVZK simulator.

---

# Phase B (`gm-e2ef17b`) — Pool-Side Refinement, Zero-Preimage Separation, and HVZK-Cone Audit

> **Job**: `gm-e2ef17b` (Phase B, extending Phase A commit `41ecec84d9f`)  
> **Target Pin**: HVZK pin `codex/hvzk-pin-20261209` (`e2463e06235f896abaddf85aafd7ad17fdcc056c`). `AspisX1` (verifier) changed; `AspisX2` (Pool) is byte-identical to `main`.  
> **Verdicts**: **`COST=BLOCKED`** | **`REFINE=PARTIAL`** | **`ZEROPRE=EXTRA`**  
> **Build Host**: `BUILD_USER@BUILD_HOST`, root `OFFLOADS/codex-e2e-f17-20261209`, read-only pin3 Pool cache `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (unchanged Pool modules only; zero HVZK-cone rebuild).

---

## 7. Phase B Summary & Verdicts

| Phase B Task | Deliverable(s) | Verdict | Key Outcome |
|---|---|---|---|
| **Task 1 — Extractor Cost (Stage B1)** | `docs/end-to-end/EXTRACTOR-COST.md` §7 | **`COST=BLOCKED`** | Audited `SELECTION-PIN-NEXT.tsv` (10,211 entries) against all 80 `.lean` files changed on HVZK pin `e2463e06235`. `GSByteJointSpendExtractor` / `*Completeness` / `SpendRelation` sit behind 3 changed HVZK roots (`R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies`), yielding **148 / 149 / 23 dirty transitive modules**. Per the no-cone-rebuild and no-separate-model rules, Stage B1 is reported blocked (not faked with an unlinked mirror) until the HVZK `.olean` root is sealed. |
| **Task 2 — Ledger Refinement (Pool Side)** | `proofs/end-to-end/E2EPoolPoseidonBridge.lean`, `proofs/end-to-end/DoubleSpendInductionMulti.lean`, `proofs/end-to-end/E2EPoolLedgerRefinement.lean` | **`REFINE=PARTIAL`** | Defined `projectTxSeq : List ObservedTransaction13 → List LedgerEvent` over the real Pool transaction model (`AspisVaultTransactionSequence13`). **Proved `hNullifiersNodup` unconditionally** from M-F1-5's exact verbatim conclusion `(committedNullifiers pool ts).Nodup`. **Proved `hAuthenticAnchors`** from M-F1-6's conclusion tightened with the 5 root-call binding equalities already witnessed inside M-F1-6's proof body (`LeafEventFromRootBound`, plus unadopted `FieldProjection2` for `pool_v1_note_commitment`). Left verifier-side `hSpendValid` (M-F1-3) as an explicit hypothesis waiting on the HVZK root. |
| **Task 3 — Zero-Preimage Hypothesis** | `proofs/end-to-end/E2EUtxoConservation.lean` (`L1657-L1951`), `docs/end-to-end/ZERO-PREIMAGE.md` | **`ZEROPRE=EXTRA`** | Separated `NoteCommitmentZeroPreimageBound` (was unadopted; **ADOPTED** 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later") from adopted `Poseidon2CR3Bound`. Proved black-box cryptographic separation `cr_does_not_imply_zero_preimage` (bijection `swapWithZero`) and exact `2^-100` bounds (`≤ 2^-147 · (Q_P_tot / 2^100)`, `≤ 2^-134 · ((Q_P + k) / 2^100)`). |
| **Task 4 — Phase B Documentation** | `docs/end-to-end/M-F1-7-RESULT.md` §§7–11 | **COMPLETE** | Before/after statements, proved vs assumed matrix, exact build receipts and `#print axioms`. |

---

## 8. Before / After Statements (Phase A vs Phase B)

### 8.1 Splitting Zero-Preimage Out of Adopted Poseidon2 CR (`E2EUtxoConservation.lean`)

**Before (Phase A, `41ecec84d9f`)**:
- `Poseidon2FullCRBound` bundled all four Poseidon2 clauses (`nodeCompress`, `noteCommitment`, `ownerKey` collisions AND `noteCommitment` zero-preimage) under one hypothesis with combined bound `epsP2CR Q_P_tot`.
- `utxo_conservation_dichotomy` returned a 2-way disjunction `Conservation ∨ SeqPoseidon2Break`.

**After (Phase B)**:
- **Adopted 3-primitive CR (`Poseidon2CR3Bound`, `L1728-L1735`)**: strictly collision resistance of `nodeCompress`, `noteCommitment`, and `ownerKey` with bound `epsP2Coll Q_P_tot = 3 * poseidon2BirthdayBound Q_P_tot ≤ (3 / 2^48) · (Q_P_tot / 2^100)`.
- **Separate zero-preimage hypothesis, now **ADOPTED** (owner, 9 December 2026 about 20:35 GMT: "Adopt now, remove later"; it is retired in the Faerie Gold pin; see §21) (`NoteCommitmentZeroPreimageBound`, `L1744-L1751`)**: strictly `noteCommitment ... = zeroDigest` (ruling out the slot-0 / empty-leaf attack) with bound `epsZeroPreimage Q_P_tot = Q_P_tot / (2^31 - 1)^8 ≤ 2^-147 · (Q_P_tot / 2^100)` (`≤ 2^-134 · ((Q_P + k) / 2^100)` with `8,081·k` overhead).
- **3-way deterministic dichotomy (`utxo_conservation_dichotomy_split`, `L1657-L1672`)**:
  ```lean
  theorem utxo_conservation_dichotomy_split
      (events : List LedgerEvent) (extW : Nat → Option SpendWitness)
      (hHyp : LedgerHypotheses events extW) :
      (totalWithdrawn events + totalFees events + unspentValue events extW = totalDeposited events ∧
       totalWithdrawn events + totalFees events + unspentValue events extW ≤ totalDeposited events ∧
       totalWithdrawn events + totalFees events + unspentDistinctValue events extW ≤ totalDeposited events ∧
       totalWithdrawn events + totalFees events ≤ totalDeposited events) ∨
      SeqPoseidon2Collision events extW ∨
      SeqNoteCommitmentZeroPreimage events extW
  ```
- **Updated probabilistic theorem (`utxo_conservation_from_poseidon2_cr`, `L1783-L1840`)**: takes `hP2Coll : Poseidon2CR3Bound prob Q_P_tot epsP2Coll collFound` (adopted) and `hZeroPre : NoteCommitmentZeroPreimageBound prob Q_P_tot epsZeroPreimage zeroPreFound` (**UNADOPTED**, separate named hypothesis) and concludes:
  $$\Pr[\text{conservation fails}] \le \varepsilon_{\mathrm{sound}} + \varepsilon_{\mathrm{marker}} + \mathrm{epsP2Coll}(Q_{P,\mathrm{tot}}) + \mathrm{epsZeroPreimage}(Q_{P,\mathrm{tot}}).$$
- **Formal separation (`cr_does_not_imply_zero_preimage`, `L1871-L1886`)**: for any `H : α → DigestM31` and `x₀ : α`, `H'(x) := swapWithZero (H x₀) (H x)` satisfies `∀ x y, H' x = H' y ↔ H x = H y` (identical CR advantage) while `H' x₀ = zeroDigest` (0-query probability-1 zero-preimage break). See `docs/end-to-end/ZERO-PREIMAGE.md`.

### 8.2 Pool-Side Ledger Refinement (`E2EPoolPoseidonBridge.lean` + `E2EPoolLedgerRefinement.lean`)

**Before (Phase A, `41ecec84d9f`)**:
- `events : List LedgerEvent` was an abstract event list; `hNullifiersNodup` and `hAuthenticAnchors` were unrefined hypotheses in `LedgerHypotheses`.

**After (Phase B)**:
- **Real Pool Poseidon2 & instruction bridge (`proofs/end-to-end/E2EPoolPoseidonBridge.lean`)**: proves 100% symbolically (zero kernel Poseidon2 reduction) that the Aeneas-extracted Pool Poseidon2 (`AspisPoolHashChainCertified3`) refines `R0P.poseidonPermutation` / `nodeCompress` / `emptyLeaf` / `forestGlobalRoot` / `noteCommitment` over `M31Exact` under canonical embedding `digest12ToM31`:
  - `m31ToExact_inj`, `digest12ToM31_inj`, `digest12ToM31_zeroDigest`
  - `permute_optimized_untraced_toM31`, `poolCompress_toM31`, `poolEmptyLeaf_toM31`, `forestGlobalRoot_pool_toM31`, `single_output_leaf_digest_toM31`
  - `pool_v1_note_commitment_toM31` (explicitly parameterized by `AspisContracts.CoreSliceIteratorModel.FieldProjection2 view`)
  - `load_terminal_inputs_nullifier_canon`, `decode_deposit_canon_and_lt`, `load_terminal_inputs_magic`, `load_deposit_vs_terminal_disjoint` (strict disjointness between `AS8D` deposit magic `0x44385341` and `ASQ8` terminal magic `0x38515341`)
- **Real Pool transaction-sequence projection (`proofs/end-to-end/E2EPoolLedgerRefinement.lean`)**:
  - `projectTxSeq pool master masterBytes ckAt ts : List LedgerEvent` maps committed transactions in `ts : List ObservedTransaction13` (`AspisVaultTransactionSequence13`) root-by-root to `AS8D` `.deposit` events, `ASQ8` `.terminal` events (with `terminalInputsToPublic`), and `ckAt i j` `.checkpoint` snapshots.
  - **`pool_nullifiers_nodup_refines` (UNCONDITIONAL from verbatim M-F1-5)**:
    ```lean
    theorem pool_nullifiers_nodup_refines
        (pool master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
        (ckAt : Nat → Nat → List (Fin 8 → List Digest12))
        (ts : List ObservedTransaction13)
        (hF15 : (committedNullifiers pool ts).Nodup) :
        (ledgerNullifiers (projectTxSeq pool master masterBytes ckAt ts)).Nodup
    ```
  - **`pool_authentic_anchors_refines` (from root-bound M-F1-6 + `FieldProjection2`)**:
    proves `LedgerHypotheses.hAuthenticAnchors` for `projectTxSeq` from `M_F1_6_BoundConclusion` (exact M-F1-6 `checkpoint_tree_sequence_invariant` conclusion with `LeafEventFromRootBound`, which restores the 5 root-call binding equalities already witnessed in M-F1-6's proof body `E2ELeafProvenanceInvariant.lean:4506,4532` + `leafEventFromRootBound_to_f16`), `FieldProjection2`, and `TerminalRootExecutes`.
  - **`pool_ledger_refinement_to_conservation`**: combines M-F1-5 (`hF15`), M-F1-6 (`hF16`), and the explicit verifier-side `hSpendValid` hypothesis (referencing M-F1-3 `E2ENativeDebitsJoin.native_debits_backed_unaided` + `GSByteJointSpendExtractor.returned_valid`, waiting on the HVZK root) into `utxo_conservation_dichotomy_split`.

---

## 9. Proved vs Assumed / Blocked Matrix (Phase B)

| Component | Status | Classification | Exact Location / Dependency |
|---|---|---|---|
| Combinatorial core (`utxo_conservation_core`, `utxo_conservation_dichotomy_split`, `utxo_conservation_from_poseidon2_cr`) | **PROVED** | Kernel-checked Lean (0 `sorry`, 0 custom axioms) | `proofs/end-to-end/E2EUtxoConservation.lean` |
| Concrete 5-event non-vacuity witness over real `M31Exact` + `R0P.poseidonPermutation` | **PROVED** | Recompiled clean against Phase B `E2EUtxoConservation` | `proofs/end-to-end/E2EUtxoConservationNonVacuity.lean` |
| Zero-preimage separation (`cr_does_not_imply_zero_preimage`) & `2^-100` bounds | **PROVED** | Kernel-checked Lean (`ZEROPRE=EXTRA`) | `proofs/end-to-end/E2EUtxoConservation.lean`, `docs/end-to-end/ZERO-PREIMAGE.md` |
| Pool Poseidon2 (`permute`, `nodeCompress`, `emptyLeaf`, `forestGlobalRoot`, `single_output_leaf_digest`) & `AS8D`/`ASQ8` disjointness/canonicity | **PROVED** | Kernel-checked Lean against pin3 Pool `.olean`s (byte-identical to HVZK pin) | `proofs/end-to-end/E2EPoolPoseidonBridge.lean` |
| `hNullifiersNodup` from verbatim M-F1-5 `(committedNullifiers pool ts).Nodup` | **PROVED (UNCONDITIONAL)** | Kernel-checked Lean; zero extra hypotheses beyond M-F1-5 | `proofs/end-to-end/E2EPoolLedgerRefinement.lean` (`pool_nullifiers_nodup_refines`) |
| `hAuthenticAnchors` from root-bound M-F1-6 (`M_F1_6_BoundConclusion`) | **PROVED (PARTIAL)** | Depends on (a) 5-line M-F1-6 interface tightening `LeafEventFromRootBound` (already witnessed inside M-F1-6's proof body `E2ELeafProvenanceInvariant.lean:4506,4532`, plus `PoolTreeStateInv.eventsCanonical`), (b) unadopted `FieldProjection2` (`AspisPoolHashNote2`) for `pool_v1_note_commitment_toM31`, and (c) `TerminalRootExecutes` linking accepted root call to `pair_forest_terminal_body_exec_v1` | `proofs/end-to-end/E2EPoolLedgerRefinement.lean` (`pool_authentic_anchors_refines`) |
| Adopted 3-primitive Poseidon2 CR (`Poseidon2CR3Bound`) | **ADOPTED ASSUMPTION** | Adopted computational assumption (owner, 9 Dec 2026); explicit theorem hypothesis (no global `axiom`) | `proofs/end-to-end/E2EUtxoConservation.lean:1728` |
| `noteCommitment` zero-preimage (`NoteCommitmentZeroPreimageBound`) | **ADOPTED HYPOTHESIS** (9 Dec 2026 ~20:35 GMT, "Adopt now, remove later"; was: unadopted, owner decides) | Separate named hypothesis, Option A (`≤ 2^-134 · ((Q_P + k)/2^100)`); to be retired in the Faerie Gold pin |  `proofs/end-to-end/E2EUtxoConservation.lean:1744`, `docs/end-to-end/ZERO-PREIMAGE.md` |
| Verifier-side `hSpendValid` (M-F1-3: `E2ENativeDebitsJoin.native_debits_backed_unaided` + `GSByteJointSpendExtractor.returned_valid`) | **EXPLICIT HYPOTHESIS (WAITING HVZK ROOT)** | Verifier `AspisX1` changed on HVZK pin `e2463e06235`; awaits HVZK soundness-cone replay | `proofs/end-to-end/E2EPoolLedgerRefinement.lean` (`pool_ledger_refinement_to_conservation`) |
| Extractor query cost (Stage B1: `Q_P_tot ≤ Q_P + 8,081·k` over actual `GSByteJointSpendExtractor`) | **SUPERSEDED by Phase D: extractor term PROVED; Pool 81/tx term retained** (was `COST=BLOCKED`) | 148-module dirty cone on HVZK pin `e2463e06235` rooted at `R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies`; awaits HVZK `.olean` root | `docs/end-to-end/EXTRACTOR-COST.md` §7 |

---

## 10. Phase B Build Receipts & `#print axioms` Audit

All Phase B compiles ran on `BUILD_USER@BUILD_HOST` strictly one at a time (`-j1 -M7000 -DElab.async=false`), under `nice -n 19` in dedicated systemd scopes (`CPUQuota=150% MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256`), with `72 GiB` free disk (`≥ 60 GiB` floor), under `OFFLOADS/codex-e2e-f17-20261209`. Base revision: `41ecec84d9f` (Phase A) targeting HVZK pin `e2463e06235f896abaddf85aafd7ad17fdcc056c`.

| Target Module | Exit | Wall Time | Peak RSS | Swap | Source SHA-256 | `.olean` SHA-256 | `#print axioms` |
|---|---:|---:|---:|---:|---|---|---|
| `E2EUtxoConservation` | `0` | `0:06.75` | `3,566,120 KiB` (`3.40 GiB`) | `0` | `e70038933197ff76d01a3d76944f6d6b126fc5a91dd464b8f9605a02afd0222e` | `2dee6266dab2c1156675cfd392191c46f2d1c780eb366cdb8deb6870c9ba081b` | `[propext, Classical.choice, Quot.sound]` (all 18 audited theorems; 0 warnings) |
| `E2EUtxoConservationNonVacuity` | `0` | `0:17.53` | `3,791,324 KiB` (`3.62 GiB`) | `0` | `4c07afb8010255525392bb34381404128350ca75a52658b6291a877a4961cf9d` | `230b499e6c7dc4e055cd73b2034e2aff941a0a9b599ff63c728db54d44ce37cc` | `[propext, Classical.choice, Quot.sound]` (all 3 audited theorems; 0 warnings) |
| `E2EPoolPoseidonBridge` | `0` | `0:38.60` | `5,442,116 KiB` (`5.19 GiB`) | `0` | `7c6f4d36446758d57fabceb6b64ac2ee25ea3913b86172e686f488f96e121566` | `807379af41061dcd76e07ed86c1fb414226d80d9e9b0f6bc8d5d484301f886c8` | `[propext, Classical.choice, Quot.sound]` on all 9 pure math/Poseidon2/decode theorems; plus standard Aeneas `core.slice.iter.Chunks` / `solana_pubkey` / `Rc` / `RefCell` / `AccountInfo.try_borrow_data` opaque FFI constants on the 4 Solana account-loader/note-commitment theorems (all 13 audited; 0 `sorryAx`, 0 warnings) |
| `DoubleSpendInductionMulti` | `0` | `0:00.33` | `486,224 KiB` (`0.46 GiB`) | `0` | `cec4b9fb1a0a18cf42b9352aa6ca69ab7f0a7e8eb42868b81ae4d59f7a0a04f5` | `d81193b6d88c75c8a58bd1bf2214381f0159b5886ba82697e3052e48809dd4c2` | `[propext, Quot.sound]` (all 4 audited theorems; 0 warnings) |
| `E2EPoolLedgerRefinement` | `0` | `0:04.93` | `4,945,400 KiB` (`4.72 GiB`) | `0` | `2203d5a4e080c727eefcfc9f9117ca0efd476c385f3d86f05941f5a27f881641` | `829de17cd4233621a94bdd791d0c2f17a2f75b874c395786dbae7f576d610907` | `[propext, Classical.choice, Quot.sound]` + standard Aeneas Pool/Solana opaque FFI constants only on all 4 audited theorems (`leafEventFromRootBound_to_f16`, `pool_nullifiers_nodup_refines`, `pool_authentic_anchors_refines`, `pool_ledger_refinement_to_conservation`; 0 `sorryAx`, 0 warnings) |

Zero errors, zero warnings, zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms across all modules.

---

## 11. Next Steps After Phase B (Unblocked Once HVZK Root Is Sealed)

1. **Unblock `COST=BLOCKED` (Stage B1)**: compile `checkM31WithP2Count` (`fst = SpendRelation.checkM31`, `snd ≤ 80`) and lift via `CandidateListWitnessExtract.scanCount_le_100` against the sealed HVZK `.olean` root for `e2463e06235` to prove `Q_P_tot ≤ Q_P + 8,081 · k` with zero new axioms.
2. **Discharge verifier-side `hSpendValid` (M-F1-3)**: link `E2ENativeDebitsJoin.native_debits_backed_unaided` + `GSByteJointSpendExtractor.returned_valid` (replayed on `e2463e06235`) into `pool_ledger_refinement_to_conservation`.
3. **Close the two Pool-side `REFINE=PARTIAL` items**:
   - Export the 5 root-call binding equalities + canonicality from M-F1-6's `E2ELeafProvenanceInvariant.lean:4293-4326` (`LeafEventFromRoot` → `LeafEventFromRootBound`, already proved inside `L4506,L4532`).
   - Either discharge or adopt `FieldProjection2` (`AspisPoolHashNote2`) for `core.slice.Slice.chunks` in `pool_v1_note_commitment`.
4. **Owner decision on `ZEROPRE=EXTRA`**: DECIDED, 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later" (Option A for now, to be retired in the Faerie Gold pin; Phase E).


---

# Phase C (`gm-e2ef17c`) — Campaign Probability Assembly, M-F1-6 Root-Bound Closure, and `FieldProjection2` Adoption Audit

> **Job**: `gm-e2ef17c` (Phase C, extending Phase B commit `c90b33be066`)  
> **Target Pin**: HVZK pin `codex/hvzk-pin-20261209` (`e2463e06235f896abaddf85aafd7ad17fdcc056c`). `AspisX1` (verifier) changed; `AspisX2` (Pool) is byte-identical to `main`.  
> **Verdicts**: **`PROB=PROVED`** | **`REFINE=PROVED`** | **`FP2=ADOPTED`** (`ZEROPRE=EXTRA` separate, now ADOPTED 9 Dec 2026 ~20:35 GMT; `COST=BLOCKED` Stage B1 superseded by Phases D and E)  
> **Build Host**: `BUILD_USER@BUILD_HOST`, root `OFFLOADS/codex-e2e-f17-20261209`, read-only pin3 cache `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (unchanged transitive imports only; zero HVZK-cone rebuild; `72 GiB` free disk `≥ 60 GiB` floor).

---

## 12. Phase C Summary & Verdicts

| Phase C Task | Deliverable(s) | Verdict | Key Outcome |
|---|---|---|---|
| **Task 1 — Campaign Probability Assembly** | `proofs/end-to-end/E2ECampaignConservation.lean` | **`PROB=PROVED`** | Proved the campaign-level M-F1-7 theorem over the **exact same probability space (`campaignMass S g`) and extraction event (`BadExtract = rustFails`) as M-F1-3** (`codex/e2e-f13-20261209` `871688573d4`: `native/spl_debits_backed_unaided` and `_with_kappa`), **counting soundness ONCE** across M-F1-3 and M-F1-7. Proved exact `2^-100` multiples for every term (`ε_sound` absorbed & with `kappa`, `ε_P2CR(Q_P + 8,081k)`, `ε_zero(Q_P + 8,081k)`, and `ε_marker = 0` from deterministic M-F1-5). Isolated all HVZK-dependent terms in an explicit **"Waits for the HVZK root"** list with exact references. |
| **Task 2 — Close `REFINE=PARTIAL` Item (a)** | Ported 9 imported M-F1-6 modules (`b1151deb739`), `proofs/end-to-end/E2EF16BoundCorollary.lean`, `proofs/end-to-end/E2EPoolDecodeCanon.lean`, updated `proofs/end-to-end/E2EPoolLedgerRefinement.lean` | **`REFINE=PROVED`** (Pool side complete; verifier `hSpendValid` waits for HVZK root) | Noted that M-F1-6's literal `LeafEventFromRoot` (`E2ELeafProvenanceInvariant.lean:4296-4329`) omits the 5 root-call binding equalities (and `LeafProvenanceSnapshot` omits `hLeavesCanon`) and should export them. Proved the strengthened M-F1-6 corollary `E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound` directly from M-F1-6's proof (plus unconditional decoder canonicality in `E2EPoolDecodeCanon`), **eliminating** Phase B's `LeafEventFromRootBound`, `M_F1_6_BoundConclusion`, and `TerminalRootExecutes` bridges from `E2EPoolLedgerRefinement`. |
| **Task 3 — `FieldProjection2` / `poolChunks8_2` Audit** | Audit below + `E2EPoolDecodeCanon.poolChunksM31_12_implies_fieldProjection2` | **`FP2=ADOPTED`** (Item (b) **CLOSED**) | Verified on `main` (`origin/main`) that `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` was **ADOPTED by the owner on 18 November 2026 (~22:00 UTC)** (`history/research/future-version/OWNER-DECISIONS-20261118.md` §11: `"agree with rec"`). Via `contracts.CoreSliceIteratorModel_poolChunks8_2.full_implies_eight2`, adopted `poolChunksM31_12` implies `poolChunks8_2` and `∃ view, FieldProjection2 view`. Updated `E2EPoolLedgerRefinement` and `E2ECampaignConservation` to take adopted `poolChunksM31_12` directly. |
| **Task 4 — Zero-Preimage Separation** | `proofs/end-to-end/E2ECampaignConservation.lean` | **`ZEROPRE=EXTRA`** (separate, **ADOPTED** 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later") | `NoteCommitmentZeroPreimageBound` remains a separate named hypothesis in all campaign headlines (Option A of `docs/end-to-end/ZERO-PREIMAGE.md`; it is retired in the Faerie Gold pin). |
| **Task 5 — Phase C Documentation & Receipts** | `docs/end-to-end/M-F1-7-RESULT.md` §§12–17 | **COMPLETE** | Before/after statements, `FieldProjection2` adoption audit, "Waits for the HVZK root" table, exact `2^-100` bounds, build receipts, and `#print axioms`. |

---

## 13. `FieldProjection2` / `poolChunks8_2` Adoption Audit (`FP2=ADOPTED`, Item (b) CLOSED)

**Answer: ADOPTED (`FP2=ADOPTED`) — Item (b) of Phase B's `REFINE=PARTIAL` is CLOSED.**

### Exact References on `main` (`origin/main`, commit `96c9bc2b071`)

1. **Owner adoption decision (`history/research/future-version/OWNER-DECISIONS-20261118.md:245-257`, §11)**:
   - Heading: `## 11. Slice chunks iterator at the field-word type, with totality, ADOPTED (owner, 18 November, about 22:00 UTC)`.
   - Question put to the owner (in both the soundness lead and landing lead sessions): adopt, as a Rust core library row, *"Splitting a list into fixed-size chunks (with a chunk size above zero) and stepping through the chunks one at a time never fails."* Recommendation: adopt. Owner's answer in both sessions: **`"agree with rec"`**.
   - Lean form explicitly named in §11: **`AspisContracts.CoreSliceIteratorModel.poolChunksM31_12`** (`proofs/soundness/verifier-and-pool/refine/contracts/CoreSliceIteratorModel_poolChunksM31_12.lean`, SHA-256 `868b20d173f34bcc83b34ec1eeb8489ee52a92174d61bbc8ec1ef8fbc2cd86c7`): *"the adopted projection `CoreSliceIteratorModel.poolChunks10` at the field-word element type, PLUS totality of `core.slice.Slice.chunks` for a positive chunk size and of the `Chunks` iterator's `next` on a positive-size iterator. Class: Rust core library, member of `CoreSliceIteratorModel` (slice `Chunks`). ... Consequence: `HashFieldsGoal12` and `NoteCommitmentGoal12` are statements under an adopted row."*
2. **Corroborating history and pin records on `main`**:
   - `history/research/future-version/refine/BORROW-FIX-20261118.md`: Round 12 (`L2021-2022`) raised `poolChunksM31_12` for an owner ruling; Round 13 (`L2035`) recorded *"including the separately named M31 Chunks premise, now adopted by owner decision item 11"*; Round 28 (`L2611`) and Round 34 (`L2783`) cite `poolChunksM31_12` in *"hypotheses are adopted rows only"*.
   - `history/research/future-version/ASPIS-PIN-RECORD.md` (`L83`): *"Three (`Chunks`, `Chunks::next`, `slice::chunks`) are also reached on chain by Pool `hash_fields` under the existing `CoreSliceIteratorModel` row."*
   - `build/proofs/selection/SELECTION-PIN-NEXT.tsv:10009-10011` (`SELECTION-RELEASE-20261208.tsv:9682-9684`, `SELECTION.tsv:9058-9060`): all three contract modules (`CoreSliceIteratorModel_poolChunks10`, `CoreSliceIteratorModel_poolChunks8_2`, `CoreSliceIteratorModel_poolChunksM31_12`) are included in the sealed selection.
   - `build/proofs/audit/FundAxioms.out`, `build/proofs/release-20261208/audits/out/FundAxiomsV11.out`, and `build/proofs/pin-next-20261209/audits/out/FundAxiomsV11.out`: `AspisX2.core.slice.Slice.chunks` is an allowlisted Pool opaque external constant across the custody headlines.
   - Note on `docs/privacy/real-prover/OWNER-APPROVAL-LIST.md` and `build/proofs/frozen-pin/pin/PIN-RECORD.md`: those two documents track the client/prover (`ProverAspis`) privacy and verifier-bridge rows adopted in December 2026 (`Rel2RelBrowser`, `PASliceArrayNe`, `PAIteratorAnyChunksExactU8`, `X1OptionEqU64`, etc.); the Pool (`AspisX2`) `CoreSliceIteratorModel` row `poolChunksM31_12` was already adopted earlier on 18 November 2026 in `OWNER-DECISIONS-20261118.md` §11 and never withdrawn.
3. **Why `CoreSliceIteratorModel_poolChunks8_2.lean` carried an outdated comment, and formal Lean link**:
   - `proofs/soundness/verifier-and-pool/refine/contracts/CoreSliceIteratorModel_poolChunks8_2.lean` (SHA-256 `386553bc...`) and `AspisPoolHashNote2.lean` were written in Round 12 *before* the 18 November 22:00 UTC owner decision and kept frozen thereafter, so their module docstrings still said "unadopted".
   - `CoreSliceIteratorModel_poolChunks8_2.lean:40` itself proves `full_implies_eight2 : poolChunksM31_12 → poolChunks8_2` (where `poolChunks8_2 := ∃ view, FieldProjection2 view ∧ FieldTotal8_2 view`).
   - `E2EPoolDecodeCanon.poolChunksM31_12_implies_fieldProjection2` derives `∃ view, FieldProjection2 view` directly from adopted `poolChunksM31_12` (`[propext, Classical.choice, Quot.sound]` + the 3 allowlisted `core.slice.iter.Chunks` constants), and both `E2EPoolLedgerRefinement` and `E2ECampaignConservation` now take `hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` directly.

---

## 14. Before / After Statements (Phase B vs Phase C)

### 14.1 Pool-Side Ledger Refinement (`E2EPoolLedgerRefinement.lean` + `E2EF16BoundCorollary.lean`)

**Before (Phase B, `c90b33be066`)**:
- `pool_authentic_anchors_refines` took three unproved Pool-side bridge hypotheses:
  1. `hF16 : M_F1_6_BoundConclusion ...` (using hand-tightened `LeafEventFromRootBound` with the 5 root-call binding equalities and `CanonicalInsertedInputs` not yet derived from M-F1-6),
  2. `hTermExec : ... → TerminalRootExecutes ...`,
  3. `(view : FieldView2) (proj : FieldProjection2 view)` (classified as unadopted).
- `ckAt` was an unconstrained external parameter.

**After (Phase C)**:
- **Note on M-F1-6 (`codex/e2e-f16-20261209` `b1151deb739`)**: M-F1-6's literal `LeafEventFromRoot` (`E2ELeafProvenanceInvariant.lean:4296-4329`) omits the 5 root-call binding equalities (`r = .call ix infos ...`, `ix.program_id = pool`, `accounts = infos`, `data = ix.data.slice`, and `decode_pair_forest_deposit_instruction_v1 ix.data.slice = .ok (.Ok drv)`) and its literal `LeafProvenanceSnapshot` omits `hLeavesCanon`. M-F1-6's literal statement should be updated to export them directly.
- **Strengthened M-F1-6 corollary proved (`E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound`)**: importing the 9 ported M-F1-6 modules from `b1151deb739` (with a 1-conjunct export of `decode_pair_forest_deposit_instruction_v1 data = .ok (.Ok drv)` from `deposit_load_extract` / `deposit_preserves_tree_inv`, leaving M-F1-6's original `checkpoint_tree_sequence_invariant` verbatim unchanged), proves directly from M-F1-6's exact premises `F16SequenceHyps`:
  - constructs the concrete checkpoint table `ckAt` (`f16CheckpointTable hF16`) directly from the sequence's recorded snapshots `snProvs`;
  - proves all 5 root-call binding equalities (`LeafEventFromRootBound`) and `hLeavesCanon` (from `PoolTreeStateInv.eventsCanonical`);
  - discharges `EntryOwner8` / `EntryData` on every committed Pool terminal call targeting `masterBytes` from `RootClassF16P` + `hInitMagic` (eliminating `TerminalRootExecutes` / `hTermExec`).
- **Unconditional decoder canonicality (`E2EPoolDecodeCanon.lean`)**: proves `load_deposit_inputs_asset_id_canon` and `load_terminal_inputs_commitments_canon` directly from `AspisX2.Funs`.
- **Updated `pool_authentic_anchors_refines` (`E2EPoolLedgerRefinement.lean`)**:
  ```lean
  theorem pool_authentic_anchors_refines
      {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
      {cellBytes : PoolCellBytes} {cellLamports : PoolCellLamports}
      {initTx : ObservedTransaction13} {rest : List ObservedTransaction13}
      {before after : PhysicalAccountState}
      (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
      (hF16 : F16SequenceHyps pool token system master masterBytes cellBytes cellLamports initTx rest before after) :
      -- exact LedgerHypotheses.hAuthenticAnchors on `projectF16Seq hF16`
  ```
  Plus `totalDeposited_ckAt_indep`, `totalWithdrawn_ckAt_indep`, `totalFees_ckAt_indep` proving that on-chain deposited, withdrawn, and fee totals are completely independent of `ckAt`.

### 14.2 Campaign-Level Probability Assembly (`E2ECampaignConservation.lean`)

**Before (Phase B, `c90b33be066`)**:
- `utxo_conservation_from_poseidon2_cr` (`E2EUtxoConservation.lean`) worked over an abstract `(Ω, prob)`, abstract `events : Ω → List LedgerEvent`, abstract `BadSound` / `BadMarker`, and an unlinked `Q_P_tot : Nat`. It was not wired to M-F1-3's concrete `(H, coins)` probability space (`campaignMass`) or to M-F1-5/M-F1-6 Pool refinement (`projectF16Seq`).

**After (Phase C, `E2ECampaignConservation.lean`)**:
- **Exact M-F1-3 probability space (`campaignMass S g`)**:
  ```lean
  def campaignMass (S : Finset Bytes) (g : Bytes → State)
      (E : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) : ℚ :=
    mean (fun h : {q // q ∈ S} → State =>
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (E (extendWith S h g) coins)))
  ```
  Uses the exact `AspisV8R19.OracleResampling.mean`, `AspisV8R19.CausalFirstHitUnionBound.indicator`, `AspisV8R19.DuplexFrames.Bytes`, `AspisV8R19.SourceDuplexStep.State`, and `GSConcreteByteDecoderBank.RawCoins` (all 0 dirty HVZK modules). When `S = embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k`, `campaignMass S g` is **definitionally identical (`rfl`)** to M-F1-3's `e2eNativeDebitsFailureMass`, `e2eSplDebitsFailureMass`, and `AspisBlitzRustFinal.rustCampaignMass`.
- **Single soundness count across M-F1-3 and M-F1-7 (`m_f1_7_campaign_conservation_unaided` and `_with_kappa`)**:
  Composes M-F1-3 (`DebitsBacked` covered by `¬ BadExtract`), M-F1-5 (`hF15`, deterministic → `ε_marker = 0`), M-F1-6 (`hF16`, via `projectF16Seq`), adopted `poolChunksM31_12`, adopted `Poseidon2CR3Bound`, and separate unadopted `NoteCommitmentZeroPreimageBound` by a union bound over the **same** `(H, coins)` space and **same** `BadExtract` (`rustFails`) event:
  - **Absorbed (`m_f1_7_campaign_conservation_unaided` & `_2pow100`)**:
    $$\mathrm{campaignMass}\;S\;g\;(\lambda H\,\mathrm{coins}.\; \neg\mathrm{DebitsBacked}\;H\;\mathrm{coins} \;\lor\; \mathrm{utxoConservationBad}\;\dots) \le \frac{Q + k}{2^{100}} + \mathrm{epsP2Coll}(Q_P + 8{,}081\,k) + \mathrm{epsZeroPreimage}(Q_P + 8{,}081\,k)$$
    $$\le (Q + k)\cdot 2^{-100} + \bigl(2^{-20}(Q_P + k)\bigr)\cdot 2^{-100} + \bigl(2^{-134}(Q_P + k)\bigr)\cdot 2^{-100} \qquad (Q_P, k \le 2^{100}).$$
  - **Unabsorbed with `kappa` (`m_f1_7_campaign_conservation_unaided_with_kappa` & `_2pow100`)**:
    $$\mathrm{campaignMass}\;S\;g\;(\lambda H\,\mathrm{coins}.\; \neg\mathrm{DebitsBacked}\;H\;\mathrm{coins} \;\lor\; \mathrm{utxoConservationBad}\;\dots) \le \frac{Q + k}{2^{100}} + \kappa(Q + 1{,}111\,k) + \mathrm{epsP2Coll}(Q_P + 8{,}081\,k) + \mathrm{epsZeroPreimage}(Q_P + 8{,}081\,k)$$
    $$\le \bigl((1 + 2^{-33})(Q + k)\bigr)\cdot 2^{-100} + \bigl(2^{-20}(Q_P + k)\bigr)\cdot 2^{-100} + \bigl(2^{-134}(Q_P + k)\bigr)\cdot 2^{-100} \qquad (Q, Q_P, k \le 2^{100}).$$
  - **Pure conservation corollary (`m_f1_7_utxo_conservation_unaided`)**: specializes `DebitsBacked := fun _ _ => True` to obtain `campaignMass S g (utxoConservationBad ...) ≤ (Q + k)/2^100 + epsP2Coll(Q_P + 8081k) + epsZeroPreimage(Q_P + 8081k)`.

---

## 15. Per-Term `2^-100` Budget (Phase C, All Terms Kernel-Proved)

| Error Term | Exact Formula | Bound as Multiple of `2^-100` | Regime | Kernel-Proved Lean Lemma | Classification |
|---|---|---|---|---|---|
| **`ε_sound` (absorbed, counted ONCE)** | `(Q + k) / 2^100` | **`(Q + k) · 2^-100`** | All `Q, k : Nat` (`1 ≤ k` in M-F1-3) | `epsSoundStrict_eq_2pow100` | **Waits for HVZK root** (Item H1a; pin3 ref `871688573d4`) |
| **`kappa(Q + 1111k)` (in unabsorbed `ε_sound`)** | `6 · (Q + 1111·k)^2 / 2^256` | **`(2^-33 · (Q + k)) · 2^-100`** (combined `ε_sound`: **`((1 + 2^-33)·(Q + k)) · 2^-100`**) | `Q ≤ 2^100, k ≤ 2^100` | `kappa_overhead_le_2pow100` | **Waits for HVZK root** (Item H1b; pin3 ref `871688573d4`) |
| **`ε_P2CR(Q_P + 8,081k)` (`epsP2Coll`)** | `3 · (Q_P + 8081·k)^2 / (2 · (2^31 - 1)^8)` | **`(2^-20 · (Q_P + k)) · 2^-100`** | `Q_P ≤ 2^100, k ≤ 2^100` | `epsP2Coll_with_extractor_overhead_le_2pow100` | **ADOPTED** (9 Dec 2026) + Stage B1 cost **Waits for HVZK root** (Item H3) |
| **`ε_zero(Q_P + 8,081k)` (`epsZeroPreimage`)** | `(Q_P + 8081·k) / (2^31 - 1)^8` | **`(2^-134 · (Q_P + k)) · 2^-100`** | Unconditional in `Q_P, k` | `epsZero_with_extractor_overhead_as_2pow100` | **ADOPTED** (separate; owner 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later") + Stage B1 cost: superseded by Phases D and E (Item H3) |
| **`ε_marker`** | **`0`** (M-F1-5 deterministic) | **`0 · 2^-100`** | All `Q, k : Nat` | `pool_nullifiers_nodup_refines` (M-F1-5) | **PROVED** (no marker collision term arises for conservation) |

---

## 16. "Waits for the HVZK Root" Named Hypotheses (Exact References)

Once the sealed HVZK `.olean` root for `codex/hvzk-pin-20261209` (`e2463e06235`) is available, exactly three named hypotheses in `E2ECampaignConservation.lean` are discharged (with zero changes to the Pool-side or combinatorial theorems):

| ID | Named Hypothesis in `E2ECampaignConservation.lean` | What It States | Exact Upstream Reference (Pin3 / Plan) |
|---|---|---|---|
| **H1a / H1b** | `VerifierCampaignSoundnessStrictD4_HVZK` / `VerifierCampaignSoundnessWithKappa_HVZK` | `campaignMass S g BadExtract ≤ (Q + k)/2^100` (absorbed) or `≤ (Q + k)/2^100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)` (unabsorbed) on M-F1-3's `BadExtract = rustFails` (`S = embDomainF ...`). | M-F1-3 (`codex/e2e-f13-20261209` `871688573d4`): `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`, `AspisBlitzRustClean.rust_campaign_soundness_final`, `AspisE2E.NativeJoin.native_debits_backed_unaided(_with_kappa)`, `AspisE2E.SplJoin.spl_debits_backed_unaided(_with_kappa)`. |
| **H2** | `SpendExtractionCoversTerminals_HVZK` (`hSpendValid`) | On `¬ BadExtract H coins` (`¬ rustFails H coins`), every `.terminal laneId pub` event in `projectF16Seq (hF16 H)` has an extracted witness `w` with `extW H coins i = some w ∧ SpendRelationCore pub w` (and on the same `¬ BadExtract`, M-F1-3's `DebitsBacked H coins` holds). | M-F1-3 (`codex/e2e-f13-20261209` `871688573d4`): `AspisE2E.Verifier.not_rustFails_extracts_valid`, `AspisR1.GSByteJointSpendExtractor.returned_valid`, `AspisE2E.NativeJoin.oracle_step_backed_of_not_rustFails`, `AspisE2E.SplJoin.oracle_spl_step_backed_of_not_rustFails`, plus 1-line projection `SpendRelation.Rspend → SpendRelationCore`. |
| **H3** | `ExtractorPoseidon2QueryCostBound_HVZK` | `Q_P_tot ≤ Q_P + 8,081 · k` (`≤ 80` literal Poseidon2 perms/candidate × `≤ 100` candidates + `≤ 81` Pool perms/tx; `0` new SHA-256 queries). | `docs/end-to-end/EXTRACTOR-COST.md` §§3, 6 (Stage B1), 7 (`COST=BLOCKED`, 148-module dirty HVZK cone on `e2463e06235` rooted at `R0P.Copy`, `R0P.LogUpChain`, `R0P.SemDegFamilies`), using `CandidateListWitnessExtract.scanCount_le_100` and `GSConcreteInitialRuntimeJointCandidates.jointCandidates_length_le_100`. |

*(Separate from the HVZK root: `NoteCommitmentZeroPreimageBound` was an unadopted cryptographic hypothesis; the owner ADOPTED it on 9 Dec 2026 ~20:35 GMT ("Adopt now, remove later", Option A at `≤ 2^-134 · ((Q_P + k)/2^100)`); it is retired in the Faerie Gold pin.)*

---

## 17. Phase C Build Receipts & `#print axioms` Audit

All Phase C compiles ran on `BUILD_USER@BUILD_HOST` strictly one at a time (`-j1 -M7000 -DElab.async=false`), under `nice -n 19` in dedicated systemd scopes (`CPUQuota=150% MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256`), with `72 GiB` free disk (`≥ 60 GiB` floor), under `OFFLOADS/codex-e2e-f17-20261209`. Base revision: `c90b33be066` (Phase B) targeting HVZK pin `e2463e06235f896abaddf85aafd7ad17fdcc056c`, with the 9 imported M-F1-6 modules ported from `codex/e2e-f16-20261209` (`b1151deb739`).

| Target Module | Origin | Exit | Wall Time | Peak RSS | Swap | Source SHA-256 (prefix) | `.olean` SHA-256 (prefix) | `#print axioms` |
|---|---|---:|---:|---:|---:|---|---|---|
| `PoolCombinedNative32` | Ported verbatim (`b1151deb739`) | `0` | `0:05.35` | `4,765,428 KiB` (`4.54 GiB`) | `0` | `37aab21346da` | `74b581ce57bd` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `PoolNativeLamportBounds32` | Ported verbatim (`b1151deb739`) | `0` | `0:02.95` | `4,731,036 KiB` (`4.51 GiB`) | `0` | `c1de2903354c` | `64919e9bd910` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `PoolDispatchAndInit6` | Ported verbatim (`b1151deb739`) | `0` | `0:02.95` | `4,883,432 KiB` (`4.66 GiB`) | `0` | `654d188fc80c` | `9683a952aa6e` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `PoolInvocationEnv7` | Ported verbatim (`b1151deb739`) | `0` | `0:05.88` | `4,978,276 KiB` (`4.75 GiB`) | `0` | `c4429324c7cc` | `0af5cddf612e` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2EForestCarriedBorrow` | Ported verbatim (`b1151deb739`) | `0` | `0:18.32` | `5,286,096 KiB` (`5.04 GiB`) | `0` | `88734a0af2cc` | `57defc557833` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2EPoolDispatch32` | Ported verbatim (`b1151deb739`) | `0` | `0:08.89` | `5,105,804 KiB` (`4.87 GiB`) | `0` | `edc376308750` | `57a46e86f654` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2ECheckpointRootInvariant` | Ported verbatim (`b1151deb739`) | `0` | `0:29.23` | `5,359,184 KiB` (`5.11 GiB`) | `0` | `fac9712f6bdd` | `2dc7008bbd53` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2ELeafTreeCore` | Ported verbatim (`b1151deb739`) | `0` | `0:22.62` | `5,190,180 KiB` (`4.95 GiB`) | `0` | `ef4ec4e7c482` | `ca5a252b049c` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2ELeafProvenanceInvariant` | Ported (`b1151deb739`) + 1-conjunct `drv` export | `0` | `0:48.22` | `6,082,280 KiB` (`5.80 GiB`) | `0` | `c7e2543b07bb` | `7419f81db778` | Std + allowlisted `AspisX2` FFI only; 0 `sorryAx` |
| `E2EPoolDecodeCanon` | **New (Phase C)** | `0` | `0:08.04` | `4,901,440 KiB` (`4.67 GiB`) | `0` | `74e6ce5567ba` | `e2bc0e281f1e` | `[propext, Classical.choice, Quot.sound]` + allowlisted `AspisX2` FFI only (all 3 theorems; 0 warnings, 0 `sorryAx`) |
| `E2EF16BoundCorollary` | **New (Phase C)** | `0` | `0:04.37` | `5,016,344 KiB` (`4.78 GiB`) | `0` | `848e92885938` | `56b8a3fe5e04` | `[propext, Classical.choice, Quot.sound]` + allowlisted `AspisX2` FFI only (all 3 theorems; 0 warnings, 0 `sorryAx`, 0 `runtime_stack_height_v1`, 0 `Clock.get`) |
| `E2EPoolLedgerRefinement` | **Updated (Phase C)** | `0` | `0:04.55` | `5,000,020 KiB` (`4.77 GiB`) | `0` | `74786bb419b0` | `0712a4e86ab0` | `[propext, Classical.choice, Quot.sound]` + allowlisted `AspisX2` FFI only (all 6 theorems; 0 warnings, 0 `sorryAx`, 0 `runtime_stack_height_v1`, 0 `Clock.get`) |
| `E2ECampaignConservation` | **New (Phase C)** | `0` | `0:03.55` | `4,973,780 KiB` (`4.74 GiB`) | `0` | `d7aae85d9871` | `ac2120578a24` | `[propext, Classical.choice, Quot.sound]` ONLY on all 9 probability-space / `2^-100` lemmas; + allowlisted `AspisX2` FFI only on all 6 campaign theorems (all 15 audited; 0 warnings, 0 `sorryAx`, 0 `runtime_stack_height_v1`, 0 `Clock.get`) |

Zero errors, zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero `Lean.trustCompiler`, zero custom axioms across all 13 Phase C compiled modules (and zero warnings on all 4 new/updated Phase C modules).

---

# Phase D (`e2ef17d`) — M-F1-7 Stage B1: Poseidon2 query cost of the real extractor

> **Verdict**: **`COST=PARTIAL`**, per-spend extractor count **`PERSPEND=8000`** (proved upper bound), headline hypothesis H3 **changed, not removed**: the extractor term is now a theorem on the real definition; the Pool term (`81` permutations per transaction) is still a retained field, because it is not derived from the Aeneas Pool code anywhere.
> **Revision**: Phase C `5ae6e1528ef` merged with `codex/hvzk-pin-20261209` `e8b9f0a16db` (complete HVZK cone root, 8475/8475 modules), Phase D on top. Build against `OFFLOADS/hvzk2-20261209/cone-root/objects` only (no `pnland` objects), own root `OFFLOADS/codex-e2e-f17d-20261210/objects` first on `LEAN_PATH`. New top-level module names only, so no directory shadowing.

## 18. What is proved (`proofs/end-to-end/E2EExtractorCost.lean`)

Cost-annotated copies of exactly the definitions on the Poseidon2 path of `AspisR1.GSByteJointSpendExtractor.extract`. Each mirror takes the permutation as an explicit parameter `π` and returns `(value, count)`; the count increases only by calls of that parameter (`spongeStepP`, `nodeCompressP` = 1 each). For `π := R0P.poseidonPermutation` the value component is proved equal to the original definition at every level:

| Original | Mirror | Output equality | Count bound |
|---|---|---|---|
| `ownerKey`, `nullifierHash`, `noteCommitment`, `nodeCompress` | `*P` | `rfl` | `1`, `2`, `3`, `1` (`rfl`) |
| `merkleRoot` (depth 24) | `merkleRootP` | `merkleRootP_fst` | `≤ 24` |
| `InputWitnessCheck.check` | `inputCheckP` | `inputCheckP_fst` | `≤ 34` (commitment is recomputed at each of its two occurrences, as in the source: 4 + 4 + 2 + 24) |
| `AppendPath.pathPrefix`, `step` | `pathPrefixP` | `pathPrefixP_fst` | `≤ n` |
| `SpendRelation.outputPair`, `appendCheck` | `outputPairP`, `appendCheckP` | `appendCheckP_fst` | `≤ 1`, `≤ 40` (1 + 20 + carry, carry `≤ 19`) |
| `variantOutputCheck`, `changeCommitment` | `variantOutputCheckP`, `changeCommitmentP` | `variantOutputCheckP_fst` | `≤ 3`, `3` |
| `SpendRelation.check` (= `checkM31`) | `checkP` | `checkP_fst` | `34 + 3 + 3 + 40 = 80` |
| `TraceWitnessExtract.extract` | `traceExtractP` | `traceExtractP_fst` | `≤ 80` |
| `ListWitnessExtract.extractList` | `listExtractP` | `listExtractP_fst` | `≤ 80 * length` |
| `CandidateListWitnessExtract.extract` | `candidateExtractP` | `candidateExtractP_fst` | `≤ 80 * length` |
| `LiteralComputedCandidateExtract.extract` | `literalExtractP` | `literalExtractP_fst` | `≤ 8000` via `jointCandidates_length_le_100` |
| `GSByteJointSpendExtractor.extract` | `extractP` | **`extractP_fst`**: `(extractP poseidonPermutation pub W V coins).1 = GSByteJointSpendExtractor.extract pub W V coins` | **`extractP_snd_le_8000`**: `(extractP π pub W V coins).2 ≤ 8000` for every `π` |

Campaign accounting: `SpendInstance.countBounded` is `(extractP poseidonPermutation ...).2` with its bound; `extractor_total_le : Σ i<k, count_i ≤ 8000 * k`; `ReductionQueryAccount Q_P k Q_P_tot` has `Q_P_tot = Q_P + Σ extractor counts + Σ poolCount i` and the retained field `poolCount i ≤ 81`; `ReductionQueryAccount.bound : Q_P_tot ≤ Q_P + 8081 * k`.

**Counting convention.** A literal count: each syntactic call site is counted once per evaluation, no sharing, every conjunct of `&&` evaluated. This is an upper bound for a lazy or sharing evaluation of the same term. Per candidate the maximum is 80 (private transfer, carry 19); the CSE figure 57 in `EXTRACTOR-COST.md` is not used. The per-spend bound is the literal 8000, not rounded.

**Coverage audit (mechanical, in the compile log).** `#reach_audit` walks the definition closure of `GSByteJointSpendExtractor.extract` (1572 definitions) and lists every definition that reaches `R0P.poseidonPermutation`: exactly 26: `AppendPath.{pathPrefix,step}`, `CandidateListWitnessExtract.extract`, `GSByteJointSpendExtractor.extract`, `InputWitnessCheck.check`, `ListWitnessExtract.extractList`, `LiteralComputedCandidateExtract.extract`, `SpendRelation.{appendCheck,changeCommitment,check,checkM31,outputPair,recipientCommitment,variantOutputCheck}`, `TraceWitnessExtract.extract`, `R0P.{merkleRoot,merkleRootAux,merkleStep,nodeCompress,noteCommitment,nullifierHash,ownerKey,spongeStep}` (plus the `_f` auxiliaries). Every one of them has a mirror above. Stages 1 to 3 (`RunView` parsing, decoder bank, `jointCandidates`), `TraceValueDecode.decode`, `ComputableTraceWitness.fromTrace` and `PublicOptionShape.check` are not in the list. Definitions whose name contains `sha2`: none. What is not mechanical: that a mirror's call structure equals the original is established by the `*_fst` theorems (equal output) and by reading; the mirrors do not mention `poseidonPermutation` except at the instantiation.

**SHA-256.** The extractor `extract pub W V coins` takes no oracle and no transcript log; its signature admits no SHA-256 query, so the extractor adds `0` queries (type-level statement, not a counted theorem). Any per-run log-scan cost of recovering `W`, `V` is Stage B2 and is not in this theorem.

## 19. Headline change (H3)

| | Phase C | Phase D |
|---|---|---|
| Hypothesis in the five campaign theorems | `hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P k Q_P_tot` (i.e. `Q_P_tot ≤ Q_P + 8081 * k`, assumed) | `hAcct : ReductionQueryAccount Q_P k Q_P_tot`; `hCost` is derived (`hAcct.bound`) |
| Extractor part (`8000 * k`) | assumed | **proved** on the real extractor (`extractP_snd_le_8000`) |
| Pool part (`81 * k`) | assumed | **still assumed**: field `pool_le : ∀ i, poolCount i ≤ 81`; no Lean proof counts the permutation calls of the Aeneas Pool code |
| Link between `Q_P_tot` and counts | free number | `total_eq : Q_P_tot = Q_P + Σ extractor counts + Σ poolCount i`; this equation is the model of what the reduction `B` spends and is an assumption of the reduction, not derived from an execution |

So the "waits for the HVZK root" label on H3 is gone, but the 8081 term is not unconditional: it rests on the 81-per-transaction Pool count. The `2^-100` terms are unchanged (the extractor count is the one already used, 8000): `epsP2Coll(Q_P + 8081k) <= (2^-20 (Q_P + k)) 2^-100` (the exact value at `Q_P = k = 2^100` is `2^-22.45`) and `epsZeroPreimage(...) <= 2^-134 ...`. No target is lowered. Still open for M-F1-7 as a whole: H1a/H1b and H2 (M-F1-3 on the HVZK pin), the unadopted zero-preimage hypothesis, the Pool count, and Stage B2 (standard-model runtime).

## 20. Receipts

One Lean compile at a time, own systemd user scope, `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`, `-j1 -M7000`, `nice 19`, 66 GiB free (floor 60). The campaign chain was recompiled against the cone root (the Phase C objects were built on `pnland` objects and were not reused).

| Module | Exit | Wall | Peak RSS | Swap |
|---|---:|---|---:|---:|
| `E2EExtractorCost` (new) | 0 | 0:04.23 | 3.65 GiB | 0 |
| `E2EMerkleForestModel` | 0 | 0:03.39 | 1.83 GiB | 0 |
| `E2EUtxoConservation` | 0 | 0:06.83 | 3.40 GiB | 0 |
| `E2EPoolPoseidonBridge` | 0 | 0:39.56 | 5.18 GiB | 0 |
| `E2EPoolDecodeCanon` | 0 | 0:08.10 | 4.67 GiB | 0 |
| `PoolCombinedNative32` | 0 | 0:05.52 | 4.53 GiB | 0 |
| `PoolDispatchAndInit6` | 0 | 0:03.14 | 4.65 GiB | 0 |
| `PoolInvocationEnv7` | 0 | 0:06.30 | 4.74 GiB | 0 |
| `E2EForestCarriedBorrow` | 0 | 0:20.06 | 5.03 GiB | 0 |
| `PoolNativeLamportBounds32` | 0 | 0:03.22 | 4.50 GiB | 0 |
| `E2EPoolDispatch32` | 0 | 0:09.54 | 4.86 GiB | 0 |
| `E2ECheckpointRootInvariant` | 0 | 0:31.15 | 5.10 GiB | 0 |
| `E2ELeafTreeCore` | 0 | 0:24.55 | 4.94 GiB | 0 |
| `E2ELeafProvenanceInvariant` | 0 | 0:53.93 | 5.79 GiB | 0 |
| `E2EF16BoundCorollary` | 0 | 0:04.69 | 4.78 GiB | 0 |
| `DoubleSpendInductionMulti` | 0 | 0:00.38 | 0.46 GiB | 0 |
| `E2EPoolLedgerRefinement` | 0 | 0:04.90 | 4.76 GiB | 0 |
| `E2ECampaignConservation` (edited: `hAcct`) | 0 | 0:03.80 | 4.74 GiB | 0 |

Source SHA-256 prefixes: `E2EExtractorCost.lean` `c1fda9931297`, `E2ECampaignConservation.lean` `f3fe69a1b829`. `.olean` prefixes: `E2EExtractorCost` `1944da5531c7`, `E2ECampaignConservation` `d4bf972fa4b2`.

`#print axioms`: `extractP_fst`, `extractP_snd_le_8000`, `extractor_total_le`, `ReductionQueryAccount.bound`: `[propext, Classical.choice, Quot.sound]`; `checkP_fst`, `appendCheckP_snd_le`: `[propext, Quot.sound]`. The six campaign theorems in `E2ECampaignConservation` carry the same allowlisted `AspisX2` FFI constants as in Phase C and nothing else (15 audited, 0 `sorryAx`, 0 `ofReduceBool`).

Kernel note (retained failure): stating `count s = (extractP ...).2` by `rfl` or comparing a `def`-wrapped count with the `Prod.snd` term makes the kernel evaluate the decoder bank and die with deep recursion; the count is therefore carried as `{n // n ≤ 8000}` (`countBounded`) and used by projection only. No kernel evaluation of the extractor was done.

---

## 21. Phase E (job `e2ef17e`): Pool Poseidon2 cost counted on the Aeneas Pool code; zero-preimage status

> **Verdicts**: **`POOLCOST=PROVED`** for accepted Pool executions, **`PERTX=64`**, **`QPTOT=MODELLED`** (the Pool and extractor terms are computed from counted executions; one named modelling hypothesis remains, §24).
> **Revision**: Phase D `8d547e88dd5` plus the Phase E commit named in the final handoff. Build as in Phase D (complete HVZK cone root, own root `OFFLOADS/codex-e2e-f17e-20261210/objects` on top of the Phase D root). No cone replay, no full manifest replay.

### 21.1 Zero-preimage hypothesis: ADOPTED (bookkeeping)

`NoteCommitmentZeroPreimageBound` (`E2EUtxoConservation.lean`) was ADOPTED by the owner on 9 December 2026 at about 20:35 GMT, in the words "Adopt now, remove later": it is adopted for the current pin and is retired in the Faerie Gold pin. This supersedes the sentences above that call it unadopted or "owner decides"; the earlier text is kept as history. The statement of the hypothesis did not change; only its status and the docstrings (`E2EUtxoConservation.lean`, `E2ECampaignConservation.lean`) did. Note that `SeqNoteCommitmentZeroPreimage` in `E2EPoolLedgerRefinement.lean` is a different proposition (sequence-level) and is not covered by this decision.

## 22. What is proved

**Method.** Same as Phase D, adapted to monadic Aeneas code. `E2EPoolCostMirrors.lean` is GENERATED (`tools/e2e/gen_pool_cost_mirrors.py`, validated by `tools/e2e/pool_cost_gen.sh --check`) from the text of `proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean` (SHA-256 `b4cfd476...`, the file of the compiled `AspisX2.Funs` object): each of the 37 definitions that reach `aspis_statement.poseidon2.permute_optimized_untraced` is copied with its callees on that path renamed to mirrors, `loop` renamed to `loopC`, and the result type `Result T` replaced by `CR T = StateT Nat Result T`; callees off the path are lifted with count 0. The only increment of the counter is `tick`, executed by the mirror of the permutation (one call of the real function, then `tick`).

`E2EPoolCostProofs.lean` is GENERATED from the same table (`tools/e2e/pool_costs.tsv`) plus hand-written fragments (`tools/e2e/pool_manual.lean`). For every definition on the path it proves

`SimCost mirror original N`: for every start count `s`, whenever the ORIGINAL returns `ok a`, the mirror returns `ok (a, s')` with the same value `a` and `s' ≤ s + N`.

This is the counted copy proved equal to the real function (on accepted runs) together with the count. No kernel evaluation of a concrete term was done: the Poseidon2 permutation is never unfolded, and no `rfl` over a large term is used; loops are handled by induction on a measure with the generic lemmas `loopC_simcost` (Core).

| Definition (real name under `AspisX2`) | Bound N | Reason |
|---|---|---|
| `merkle_node_compress_v3`, `pool_v1_tree_parent` | 1 | one permutation |
| `spend.note_commitment`, `pool_v1_note_commitment` | 3 | 18 field words, `Chunks` of 8: 3 iterations, the exit step costs 0 (needs `FieldProjection2 view`, the adopted slice-iterator projection; the Vec length 18 is derived from `append_digest_spec`) |
| `IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level` | `20 - start_level` | one compression per level, loop measure `end - start` |
| `append_one_core_v1` | 20 | carry loop `c` compressions then reconstruction `20 - c`, dependent bound `cost(loop) + (20 - out) ≤ 20 - start` |
| `validate_with_empty_roots`, `encode_with_empty_roots`, `decode_with_empty_roots`, lane-state encode/decode | 20 (general), 0 when `next_leaf_index = 0` | the reconstruction runs only for `0 < next_leaf_index < capacity` |
| `PoolV1PairLeafWitnessV1.leaf_digest` | 1 | |
| `pool_v1_pair_forest_global_root_v1` | 7 | seven `pool_v1_tree_parent` |
| `prepare_deposit_append_v1` | 40 | append 20 + encode of the new lane 20 |
| `load_deposit_inputs_v1` / `process_pair_forest_deposit_with_runtime_v1` | **64** | decode of the lane 20 + note commitment 3 + leaf digest 1 + prepare 40 |
| `process_pair_forest_checkpoint_with_runtime_v1` | **7** | global root only |
| `process_pair_forest_initialize_with_runtime_v1`, `..native_initialize..` | **0** | genesis lanes have `next_leaf_index = 0` (`genesis_state_zero`) |
| `processor.process_instruction` (every instruction kind) | **64** | `dispatch_pool_instruction_v1` is the maximum 64 |

The Pool performs no permutation call in any terminal-spend handler: none of the terminal handlers is among the 37 definitions (mechanical audit below), so a terminal spend costs the Pool 0; the extractor cost is the separate Phase D term. The deposit bound 64 is the sum of the callee bounds; it is attained on the code path of a lane with `0 < next_leaf_index < capacity` (argued by reading the shared terms, not proved as a lower bound).

**Coverage audit (mechanical, in the compile logs).**
- `E2EPoolReach.lean`: `#reach_audit` over the closure of `processor.process_instruction` (2329 definitions) lists exactly 37 definitions reaching the permutation; `#reach_all` shows that no definition under `AspisX2` reaches it from outside that closure. SHA-named definitions in the closure: `solana_sha256_hasher.hashv` only (a host SHA-256 call, not a Poseidon2 query).
- `E2EPoolCostAudit.lean`: `#mirror_audit` re-derives the set in the kernel environment (38 including the permutation) and throws unless (1) each has its mirror, (2) no mirror other than the counted permutation mentions a real definition that reaches the permutation (no permutation call is hidden in a count-0 lifted callee), (3) all are reachable from `process_instruction`. It succeeded.
- What is not mechanical: that a mirror's call structure equals the original is established by the generator (a text transformation of the extracted file, validated by `--check`) and by the proved `SimCost` statements (same value on accepted runs); callees outside the list are lifted at count 0 on the strength of the reach audit.

## 23. Before / after statements

| | Phase D | Phase E |
|---|---|---|
| Pool term of `ReductionQueryAccount` | field `pool_le : poolCount i ≤ 81`, number assumed | `PoolRun` (an accepted real execution `process_instruction program_id accounts data = ok result`), `PoolRun.count` := count of its counted mirror run, theorem `PoolRun.count_le : count ≤ 64` (`E2EPoolCost.lean`) |
| Link to `Q_P_tot` | field `total_eq : Q_P_tot = Q_P + Σ extractor + Σ poolCount` (an equation, assumed) | field `total_le : Q_P_tot ≤ Q_P + Σ extractor + Σ pool counts` (an inequality, assumed; named in §24) |
| Account bound | `Q_P_tot ≤ Q_P + 8081 * k` | `Q_P_tot ≤ Q_P + 8064 * k` (`ReductionQueryAccountV2.bound`); `bound_8081` keeps the old shape |
| Campaign hypothesis `hAcct` | `ExtractorCost.ReductionQueryAccount Q_P k Q_P_tot` | `PoolCost.QueryAccount Q_P k Q_P_tot` (some `view`, `proj : FieldProjection2 view`, and a `ReductionQueryAccountV2`) |
| Campaign constant | `8081` | `8064` in the six theorems and `ExtractorPoseidon2QueryCostBound_HVZK`; the two `2^-100` lemmas (Terms 2 and 3) are derived from the existing `8081` lemmas of `E2EUtxoConservation` by monotonicity (`epsP2Coll_mono`, `epsZeroPreimage_mono`) |

The number 81 was not the true Pool count: the true worst case on accepted instructions is 64, so 8064 replaces 8081. No quantity is rounded down: the old 8081 lemmas remain valid upper bounds and are used only as such. Exact values of the formulas (arithmetic on `epsP2Coll N = 3 N^2 / (2 (2^31-1)^8)` and `epsZeroPreimage N = N / (2^31-1)^8`, computed in rational arithmetic, not a Lean theorem) at `Q_P = k = 2^100`: with `N = 8082 · 2^100` (old): `epsP2Coll = 2^-21.454`, `epsZeroPreimage = 2^-135.02`; with `N = 8065 · 2^100` (new): `epsP2Coll = 2^-21.460`, `epsZeroPreimage = 2^-135.023`. Both satisfy the stated Lean bounds `≤ 2^-20 · (Q_P + k) · 2^-100` (= `2^-19` at this point) and `≤ 2^-134 · (Q_P + k) · 2^-100`. **Correction**: §19 of Phase D quotes the exact value `2^-22.45` for `epsP2Coll` at this point; the formula gives `2^-21.45`. The Lean bounds were not affected (they use the constants above), the prose figure was wrong and is superseded by this paragraph.

## 24. Remaining modelling step and open items (exact)

1. **`total_le` (modelling).** The account assumes `Q_P_tot ≤ Q_P + Σ (extractor counts) + Σ (Pool counts)`: the reduction `B = (A, Pool, E)` answers each permutation call of the extractor and of the Pool with at most one query to the permutation oracle, adds no other query, and the adversary's own queries are `Q_P`. Identifying one call of `permute_optimized_untraced` with one query of the ideal permutation uses the already proved refinement `permute_optimized_untraced_toM31` (`E2EPoolPoseidonBridge`); the identification itself is the definition of the query-counting experiment, not a theorem. This is an inequality, so caching or sharing of repeated calls can only help.
2. **Rejected Pool executions are not counted.** `PoolRun` contains accepted executions (`process_instruction = ok`). A rejected instruction can still have executed up to 64 permutation calls before failing, and the reduction that simulates the Pool would pay them. `SimCost` says nothing about failing or diverging runs of the original. Either those submissions belong to the adversary's budget (then they must be added to `Q_P` or to the interaction count in the campaign statement) or the account needs `+ 64 · (#rejected)`. This is NOT proved here; it is the first thing to settle for the campaign statement. A failure-aware cost semantics is the proof route.
3. **Pool count assumes the adopted slice-iterator projection contract** `FieldProjection2 view` (only for the 3 chunks of the note commitment). The remaining axioms are the opaque Aeneas/Solana FFI constants of the Pool entry point (61 constants plus `propext`, `Classical.choice`, `Quot.sound`), the same family as in Phase C but a larger set because `process_instruction` mentions the whole Pool.
4. **Not covered:** the standard-model (bit-operation) cost of the reduction (Stage B2); SHA-256 queries of the Pool (`hashv`, outside the Poseidon2 count).
5. **Count tightness** (64 attained) is argued, not proved.

## 25. Receipts (Phase E)

One Lean compile at a time, own systemd user scope, `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`, `-j1 -M7000`, `nice 19`, 65 GiB free (floor 60).

| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 prefix | `.olean` prefix |
|---|---:|---|---:|---:|---|---|
| `E2EPoolReach` | 0 | 0:01.72 | 2.60 GiB | 0 | `0d2d6dfd0ce2` | `c1e515a3fc2e` |
| `E2EPoolCostCore` | 0 | 0:01.88 | 2.62 GiB | 0 | `09a65d23daa1` | `92d7c1ba9d4a` |
| `E2EPoolCostMirrors` | 0 | 0:02.98 | 2.66 GiB | 0 | `953cb4215c13` | `51112fd72879` |
| `E2EPoolCostProofs` | 0 | 0:33.23 | 4.87 GiB | 0 | `6b36efef7e77` | `cbabf7c32a3c` |
| `E2EPoolCostAudit` | 0 | 0:02.41 | 4.53 GiB | 0 | `513dcd0de3f9` | `1bceeae8e54a` |
| `E2EPoolCost` | 0 | 0:02.04 | 4.52 GiB | 0 | `858ea82a766d` | `5ff961d62497` |
| `E2EUtxoConservation` (docstring only) | 0 | 0:07.35 | 3.39 GiB | 0 | `104f468491b4` | `d2ca7f35de0b` |
| `E2ECampaignConservation` (edited) | 0 | 0:03.95 | 4.74 GiB | 0 | `8bcf6af3dbc3` | `1d129f5d0545` |

`#print axioms`: `pool_run_cost`, `PoolRun.count_le`, `ReductionQueryAccountV2.bound`, `QueryAccount.bound`, `sim_processor_process_instruction`, the deposit, checkpoint, initialize and native-initialize simulation theorems and the six campaign theorems: `propext`, `Classical.choice`, `Quot.sound` plus 61 opaque Aeneas/Solana FFI constants (identical set, 64 names, for `pool_run_cost` and the campaign theorems); 0 `sorryAx`, 0 `ofReduceBool`. `sim_aspis_statement_pool_v1_format_pool_v1_tree_parent`, `..pair_forest_global_root_v1`: `[propext, Classical.choice, Quot.sound]`. `sim_aspis_statement_spend_note_commitment`: those three plus the opaque `core.slice.Slice.chunks`, `core.slice.iter.Chunks` and `Chunks.next` (the adopted iterator contract's subject).

Reused, not rerun: the Phase D modules downstream of `E2EUtxoConservation` were not rebuilt (their sources are unchanged; `E2EUtxoConservation` changed only in docstrings, rebuilt alone, interface identical); no cone or manifest replay. `E2ECampaignConservation` was recompiled against the Phase D objects of its other imports.

Retained failure: a first attempt at an automatic exit analysis (a recursive tactic macro `exit_inv` that inverted mirror runs) did not terminate; it was stopped by me after 375 s at 6.1 GiB RSS (my own process, `MemoryHigh` not exceeded for long, no OOM kill) and replaced by explicit inversions in the loop-body lemmas (`rec_body_exit`, `app_body_exit`, `hf0_body_exit`). Earlier unproductive designs (a value-only `Refines` predicate, then separate sim/cost predicates) were dropped in favour of the single `SimCost`.
