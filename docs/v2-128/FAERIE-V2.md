# Aspis V2 Faerie Gold specification (`V2-PIN-3`)

This specification defines the width-24 Faerie Gold fix for Aspis V2, extending `V2-PIN-2` (`docs/v2-128/V2-PIN-2.md`) to construct `V2-PIN-3`. It ports the owner decisions of 10 December 2026 (`archive/codex/faerie-design-20261209:docs/design/FAERIE-GOLD-FIX.md`) onto the width-24 Plonky3 `0.6.1` Poseidon2 sponge, the 30-column hardened Circle STARK verifier and prover, and the width-24 Pool handlers. Downstream model proofs, Lean refinements, and wallet implementations build on the constants, row coordinates, link indices, wire layouts, and error rules fixed below.

Target not yet established. The project objective remains more than 128 bits of classical attack-work security without grinding and at most `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. In `V2-PIN-2`, the exact-field STARK and interactive oracle proof sum in [PROOF128.md](PROOF128.md) gives `133.546341` bits per submission without grinding, SHA-256 binding sits at the generic `2^128` birthday scale, and the single-proof statistical distance bound in [ZK128.md](ZK128.md) is below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries. Establishing the contract for `V2-PIN-3` still requires host measurements of every runtime gate, re-extraction of all three Aeneas Lean targets, updated accepted-run verifier refinement, prover refinement, Pool funds-preservation refinement, salt-uniqueness and collision-bound formalisation under the adopted assumptions below, a campaign bound accounting for shared hash logs, and correspondence across the Solana runtime and SBF compiler.

Throughout this document, quantities are labelled as **measured** (observed from compiled execution), **estimated** (derived from operation counts or `V2-PIN-2` slopes), or **proved** (established by exact finite-field calculation or source inspection).

## 1. Owner decisions applied to width 24

The six owner decisions of 10 December 2026 bind this design without modification.

1. **Q1 (Option A, capacity-lane derivation).** Output note salts are derived inside the spend relation from the ten capacity lanes of the width-24 nullifier sponge final state, adding no new Poseidon2 permutation block and leaving the 1,024-row trace layout intact. The change note uses the capacity lanes directly, and the recipient note adds a fixed nonzero 10-limb offset digest lane-wise modulo `p = 2^31 - 1`.
2. **Q2 (named standard assumptions).** Collision resistance of the derived salt family (`SaltFamilyCR_24`) and collision resistance of `derive_nullifier_24` (`NullifierHashCR_24`) are adopted as named standard assumptions alongside the existing width-24 Poseidon2 collision assumptions (`ownerKey`, `noteCommitment`, `nodeCompress`).
3. **Q3 (Option A, spent-side and output/deposit-side empty-slot rejection).** Both the spent input commitment and every created commitment (first output, second output, and deposit) must have final limb `cm[9] != 0`. This rules out the V2 empty-slot value `PAIR_EMPTY_ROOTS_24[0] = [0; 10]` on both the spend and creation paths, retiring the zero-preimage assumption (`NoteCommitmentZeroPreimageBound`) on width 24 while preserving liveness for created notes.
4. **Q4 (Option A) and Q5 (Pool-derived deposit salt with depositor-chosen lane).** The Pool `AS2D` handler drops caller-supplied deposit salts, accepts a depositor-chosen `lane_id` in `0..8` and an `expected_leaf_index` hint, aborts if the hint disagrees with `lane.tree.next_leaf_index`, and derives the deposit salt deterministically from `(lane_id, next_leaf_index)` using one width-24 Poseidon2 permutation under a dedicated domain tag.
5. **Q6 (Option A, wallet duplicate-nullifier check retained).** Wallet-side duplicate-nullifier detection stays in place as a defensive check.

## 2. Width-24 Poseidon2 sponge and salt formulas

Aspis V2 uses Plonky3 `0.6.1` Poseidon2 over `M31` (`p = 2^31 - 1`) with state width `w = 24`, rate `r = 14` (lanes `0..14`), capacity `c = 10` (lanes `14..24`), digest length `d = 10` (lanes `0..10`), `R_F = 8` full rounds, and `R_P = 22` partial rounds (`crates/aspis-statement/src/poseidon24.rs`). A canonical digest `Digest24 = [M31; 10]` occupies 40 bytes in little-endian limb order with every limb strictly below `p`.

### 2.1 Full-state sponge and nullifier state

Define `hash_fields_state_24(domain: M31, input: &[M31]) -> [M31; 24]` by initialising `st = [0; 24]`, setting `st[14] = domain` and `st[15] = M31(input.len() as u32)`, absorbing consecutive chunks of up to 14 limbs by adding `input[offset + lane]` into `st[lane]` modulo `p`, applying `permute24(&mut st)` after each chunk (or once when `input` is empty), and returning the complete 24-lane final state `st`. The existing `hash_fields_24(domain, input)` returns `st[0..10]`.

The nullifier sponge evaluates `derive_nullifier_state_24(nk, s_in)` with `domain = DOMAIN_NULLIFIER = M31(0x4153_0002)` and `input = nk || s_in` of length 20 (`10 + 10` limbs):

1. Initial state: `st[0..14] = 0`, `st[14] = 0x4153_0002`, `st[15] = 20`, `st[16..24] = 0`.
2. Permutation 0 (trace block 25, rows `400..415`, absorb row `412`): absorbs `nk[0..10]` into lanes `0..10` and `s_in[0..4]` into lanes `10..14`, then applies `permute24`.
3. Permutation 1 (trace block 26, rows `416..431`, absorb row `428`): absorbs `s_in[4..10]` into lanes `0..6` (lanes `6..14` zero), then applies `permute24`.

Let `S = derive_nullifier_state_24(nk, s_in)` be the resulting 24-lane state, which sits in the trace at row `26 * 16 + 11 = 427`. The public nullifier and the private capacity projection are disjoint slices of `S`:

```text
nf     = S[0..10]    (first 10 rate lanes, public, 40 bytes)
cap(S) = S[14..24]   (all 10 capacity lanes, private, 10 M31 limbs)
```

Lanes `S[10..14]` are the remaining four rate lanes and are neither published nor used for salt derivation. Because the capacity width `c = 10` equals the digest length `d = 10`, `cap(S)` is directly a `Digest24` with roughly `310` bits of state (`p^10`), matching the generic birthday scale `p^5 ≈ 2^155.0` of width-24 Poseidon2 digests.

### 2.2 Recipient offset digest and spend output salts

Define the fixed nonzero 10-limb offset digest `RECIPIENT_SALT_OFFSET_24: Digest24` (written `d`) from two labelled SHA-256 hashes, decoded as little-endian `u32` words reduced modulo `p = 2^31 - 1`:

```text
h0 = SHA-256("Aspis/FaerieGold/recipient-offset/v2/0")   (32 bytes -> limbs 0..8)
h1 = SHA-256("Aspis/FaerieGold/recipient-offset/v2/1")   (first 8 bytes -> limbs 8..10)
d[j] = u32::from_le_bytes(raw[4*j .. 4*j+4]) % p         for j = 0..10
```

Its exact ten limbs (verified in Python) are:

```text
RECIPIENT_SALT_OFFSET_24 = [
    M31(0x7bdadee9), M31(0x3be856f4), M31(0x2bc8f149), M31(0x5ee51f40), M31(0x0472058a),
    M31(0x35aff69e), M31(0x630ea046), M31(0x30f37b3c), M31(0x09bdd504), M31(0x520438da),
]
```

Every limb lies strictly in `(0, p)`, so `d != 0`. For every spend with input secrets `(nk, s_in)` and final nullifier state `S = derive_nullifier_state_24(nk, s_in)`, the spend relation fixes both output salts deterministically:

```text
change_salt[j]    = S[14 + j]                    for j = 0..10
recipient_salt[j] = (S[14 + j] + d[j]) mod p     for j = 0..10   (private transfer only)
```

In a withdrawal there is no recipient note and trace blocks `27..29` remain zero permutations. Owner keys and values remain free witness fields, so wallets keep using a fresh nullifier key per change note. In Rust, `OutputNoteWitness24` drops its `salt` field and keeps `{ owner_key: Digest24, value: u32 }`. The helper `derive_output_salts_24(nk, s_in) -> (Digest24, Digest24)` returns `(change_salt, recipient_salt)` in that order.

### 2.3 Deposit salt formula

Deposits have no input nullifier. Define the deposit-salt domain constant `DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006)` (matching V1 and distinct from `DOMAIN_OWNER_KEY = 0x4153_0001`, `DOMAIN_NULLIFIER = 0x4153_0002`, `DOMAIN_NOTE = 0x4153_0003`, and the Merkle tweak `0x4153_1005` on lane 23). A deposit position `(lane_id, leaf_index)` is valid when `lane_id < 8` and `leaf_index < PAIR_CAPACITY_24 = 2^20 < p`. For every valid position, define:

```text
derive_deposit_salt_24(lane_id, leaf_index)
  = hash_fields_24(DOMAIN_DEPOSIT_SALT, &[M31(lane_id as u32), M31(leaf_index as u32)])
```

This runs one width-24 Poseidon2 permutation on initial state `[lane_id, leaf_index, 0^12, 0x4153_0006, 2, 0^8]` and returns `st[0..10]`. The deposit salt is public and reconstructible by the recipient from `(lane_id, leaf_index)`. Because `derive_deposit_salt_24` is a domain-separated Poseidon2-24 sponge output, deposit-versus-deposit and deposit-versus-spend salt collisions both fall under `SaltFamilyCR_24`:

```text
SaltFamilyCR_24: no two distinct inputs to
  (0, nk, s_in)          |-> cap(derive_nullifier_state_24(nk, s_in))
  (1, nk, s_in)          |-> cap(derive_nullifier_state_24(nk, s_in)) + d   (mod p)
  (2, lane_id, leaf_idx) |-> derive_deposit_salt_24(lane_id, leaf_idx)
collide, where distinct spends already have distinct (nk, s_in) because accepted
nullifiers are pairwise distinct via the Pool B1 marker account, and distinct
deposits have distinct (lane_id, leaf_idx) because each lane's tree index is
strictly increasing.
```

Under `ownerKey` CR, `NullifierHashCR_24`, and `SaltFamilyCR_24`, any two distinct notes created in a fresh `V2-PIN-3` Pool for the same owner have distinct salts and therefore distinct nullifiers.

### 2.4 Privacy note on derived spend salts

Because `cap(S)` is never published in the public statement (which exposes only `nf = S[0..10]`), in the ideal-permutation model the capacity half `S[14..24]` retains 310 bits of min-entropy conditioned on `nf`. Anyone who later compromises the sender's spent-note secrets `(nk, s_in)` can recompute `change_salt` and `recipient_salt` and test candidate `(owner, value)` pairs against the published output commitments. Wallets should erase spent-note secrets after settlement. The zero-knowledge proof theorems in [ZK128.md](ZK128.md) quantify over arbitrary valid witnesses and do not assume uniform note salts, so restricting the witness relation to derived salts does not weaken the simulation argument once the updated trace layout passes the exact rank checks in Section 4.

## 3. Empty-slot rejection and width-24 AIR changes

### 3.1 Empty-slot value and sentinel rule

In V2 width 24, `PAIR_EMPTY_ROOTS_24[0]` is the all-zero 10-limb digest `[M31::ZERO; 10]`. An empty second slot in a pair leaf is `[M31::ZERO; 10]`, and an occupied second slot already enforces `second_commitment[9] != M31::ZERO` through the degree-2 occupancy residual `z[11] * z[1] - z[0] = 0` on rows `1017` and `1018` (`f5w24_terminal.rs`).

`V2-PIN-3` promotes the same final-limb predicate `cm[9] != M31::ZERO` to a protocol-wide rule on every commitment:

1. **Spent input commitment (soundness).** The spend AIR enforces `input_cm[9] * input_cm_inv - 1 = 0`. Because `PAIR_EMPTY_ROOTS_24[0][9] = 0`, no valid proof can spend the empty-slot value `[0; 10]`, eliminating the slot-0 empty-leaf attack without any zero-preimage hash assumption.
2. **First output commitment (liveness).** The spend AIR enforces `first_out_cm[9] * first_out_cm_inv - 1 = 0`. For a private transfer, `first_out_cm` is `recipient_commitment`; for a withdrawal, `first_out_cm` is `change_commitment`.
3. **Second output commitment (liveness, already present).** For a private transfer, `OUTPUT_OCCUPANCY_ROW_24` (row `1018`) already enforces `second_cm[9] * second_inv - 1 = 0` (here `second_cm` is `change_commitment`).
4. **Public statement codec defence in depth.** `PaymentPublic24::validate` also rejects `recipient_commitment[9] == M31::ZERO` on private transfers and `change_commitment[9] == M31::ZERO` on both transfers and withdrawals.
5. **Deposit commitment (liveness).** The Pool `AS2D` handler rejects any deposit whose computed commitment has `commitment[9] == M31::ZERO` with `PoolV1ProgramError::NonCanonicalLeaf` (`0x4153_2007`).

For a uniform commitment, `cm[9] == 0` occurs with probability `1 / (2^31 - 1) ≈ 2^(-31)` per note (`≈ 2^(-30)` per two-output transfer, `≈ 2^(-31)` per withdrawal or deposit). When a spend's derived output commitment hits `cm[9] == 0`, resampling salts is no longer possible; the wallet selects a different input note (or adjusts the amount or change owner key), and completeness statements record this refusal boundary explicitly. For a deposit, the depositor retries with another lane or amount.

### 3.2 Committed columns and trace layout

The `V2-PIN-2` hardened quad-partial AIR uses **30 committed columns** (`COLS = 30`): 27 base `M31` columns (`state[0..24]` and quad-partial intermediate witnesses `aux[0..3]`), 2 `F`-valued copy-helper columns (`H1` col 27, `H2` col 28 in `C2`), and 1 `F`-valued sumcheck mask column (`D` col 29 in `C1`), upgraded in `f5h_security.py` from the earlier single-helper 29-column layout. `V2-PIN-3` preserves **all 30 committed columns**, the 1,024-row trace (64 blocks of 16 rows), the 57 Poseidon2 blocks, the 6 path-aux blocks, and the 1 value/occupancy block.

Only four previously relation-free cells change role, all on **row `1019`** (`SENTINEL_ROW_24 = VALUE_AUX_BLOCK * 16 + 11 = 63 * 16 + 11`, previously free on all 24 state columns):

| Row `1019` column | Witness value | Link source | Residual (degree 2 in trace) |
|---:|---|---|---|
| `state[0][1019]` | `input_cm[9]` | `(row 43, col 9)` (block 2 row 11) | `z[0] * z[1] - 1 = 0` |
| `state[1][1019]` | `input_cm[9]^(-1)` in `M31` | witness inverse | (same) |
| `state[2][1019]` | `first_out_cm[9]` | `(row 540, col 9)` (block 33 row 12) | `z[2] * z[3] - 1 = 0` |
| `state[3][1019]` | `first_out_cm[9]^(-1)` in `M31` | witness inverse | (same) |

Columns `4..24` of row `1019` and all three `aux` columns of row `1019` remain relation-free. In `f5w24_trace.rs`, `B63_FREE[11]` changes from `0` to `4`:

```text
V2-PIN-2: B63_FREE = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0]
V2-PIN-3: B63_FREE = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0]
```

In `f5w24_terminal.rs`, `add_occupancy_lanes_24` packs the two new sentinel residuals into **unpacked semantic lanes `14` and `15`** (slots 2 and 3 of `packed[3]`, weighted by `sel.row(1019)`). On `V2-PIN-2`, `add_occupancy_lanes_24` used lanes `0..14` on rows `1017` and `1018`, leaving lanes `14` and `15` unused on block `63`, while `add_schedule_lanes_24` uses blocks `0..56` only. Thus `PACKED_SEMANTIC_LANES_W24 = 24` and `THETA_LANES_W24 = 33` (degree 32 in `theta`) remain **unchanged**, and the maximum individual sumcheck variable degree remains **27** (the sentinel terms have degree 3).

### 3.3 Copy-link schedule (133 to 139 links) and patterns (13 to 16)

In width-24 `note_commitment_24`, input `[owner(10), salt(10), value(1), asset(1)]` absorbs `salt[0..4]` into lanes `10..14` of the first note block's absorb row (local row 12) and `salt[4..10]` into lanes `0..6` of the second note block's absorb row (local row 12). The existing 133-link schedule (`COPY_LINKS_24`, tags `0x4400_0000` through `0x4400_0084`) gains **six links** (tags `0x4400_0085` through `0x4400_008a`, total `COPY_LINKS_24_COUNT = 139`) and **three new patterns** (total `COPY_PATTERNS_24_COUNT = 16`, still fitting in a `u16` bitmask):

- Pattern `13`: lanes `14..18` (4 limbs, `cap(S)[0..4]`)
- Pattern `14`: lanes `18..24` (6 limbs, `cap(S)[4..10]`)
- Pattern `15`: lane `[9]` (1 limb, sentinel limb `cm[9]`)

| Link index | Tag | Name | Producer row (slot, pat) | Consumer row (slot, pat) | Weight | Producer offset |
|---:|---|---|---|---|---|---|
| 133 | `0x4400_0085` | `ChangeSaltHead` | `427` (blk 26 r11, p0, pat 13: `14..18`) | `492` (blk 30 r12, c0, pat 5: `10..14`) | `Always` (`wk=0`) | none |
| 134 | `0x4400_0086` | `ChangeSaltTail` | `427` (blk 26 r11, p1, pat 14: `18..24`) | `508` (blk 31 r12, c0, pat 6: `0..6`) | `Always` (`wk=0`) | none |
| 135 | `0x4400_0087` | `RecipientSaltHead` | `492` (blk 30 r12, p0, pat 5: `10..14`) | `444` (blk 27 r12, c0, pat 5: `10..14`) | `PrivateTransfer` (`wk=1`) | `d[0..4]` |
| 136 | `0x4400_0088` | `RecipientSaltTail` | `508` (blk 31 r12, p1, pat 6: `0..6`) | `460` (blk 28 r12, c0, pat 6: `0..6`) | `PrivateTransfer` (`wk=1`) | `d[4..10]` |
| 137 | `0x4400_0089` | `InputCmSentinel` | `43` (blk 2 r11, p1, pat 15: `[9]`) | `1019` (blk 63 r11, c0, pat 7: `[0]`) | `Always` (`wk=0`) | none |
| 138 | `0x4400_008a` | `FirstOutputCmSentinel` | `540` (blk 33 r12, p0, pat 15: `[9]`) | `1019` (blk 63 r11, c1, pat 9: `[2]`) | `Always` (`wk=0`) | none |

Every row preserves the hard capacity limit of at most two producer endpoints and at most two consumer endpoints (`prod_cnt[r] <= 2`, `cons_cnt[r] <= 2`, **proved** by script verification over all 1,024 rows). Chaining `RecipientSaltHead` and `RecipientSaltTail` from the change-note absorb rows (`492` and `508`) rather than from row `427` keeps `prod_cnt[427] = 2`, while row `508` holds `ValueSource` (change value) in `p0` and `RecipientSaltTail` in `p1`, and row `43` holds `PrivatePathCurrent` level 0 in `p0` and `InputCmSentinel` in `p1`. On withdrawals, links 135 and 136 have weight zero in the LogUp numerator while keeping their unique tags in the denominator, matching existing `PrivateTransfer`-weighted links (`OutputPairFirst`, `OutputSecondCommitment`, `RecipientValue`, `SpongeCarry 27->28`).

For links 135 and 136, the constant producer offset shifts the producer endpoint tuple by a fixed `F`-valued scalar polynomial in `lambda`:

```text
offset_head(lambda) = sum_{k=0..3} lambda^(k+1) * d[k]
offset_tail(lambda) = sum_{k=0..5} lambda^(k+1) * d[4 + k]
```

In `evaluate_pair_with_selectors_24` (and `evaluate_with_selectors_24`, `evaluate_literal_24`, `build_copy_helper_f5w24`), the verifier adds `sel.row(492) * offset_head(lambda)` to producer slot `values[0]` and `sel.row(508) * offset_tail(lambda)` to producer slot `values[1]` for each of `lambda1` and `lambda2`. Because `offset_head` and `offset_tail` have degrees 4 and 6 in `lambda` and are constant in the trace openings, neither the maximum `lambda` degree (24) nor the sumcheck variable degree (27) increases.

In `pattern_values_windowed_24`, patterns 13, 14, and 15 reuse the existing `powers[0..10]` and `tail4` calculation:

```text
w14_4 = sum_{k=0..3} powers[k] * z[14 + k]             (pattern 13: 14..18)
w18_2 = powers[0] * z[18] + powers[1] * z[19]
w10   = w10_4 + powers[3] * w14_4 + powers[7] * w18_2  (pattern 4:  10..20)
w18_6 = w18_2 + powers[1] * tail4                      (pattern 14: 18..24)
lz9   = lambda * z[9]                                  (pattern 15: [9])
```

This identity was verified algebraically across 20 random M31 trials and adds only four `F * F` multiplications per call to `pattern_values_windowed_24`.

### 3.4 Soundness term adjustment

In the exact-field soundness model of [PROOF128.md](PROOF128.md), increasing the copy link count from `133` to `139` raises the single-test copy-check error factor from `(133 * 24 + 267 + 265) a = 3,724 a` to `(139 * 24 + 279 + 277) a = 3,892 a` (**proved** by direct substitution into the degree and pole count), where `a = ceil(2^256 / p^5) / 2^256 ≈ 2^(-155)`. Because both independent copy tests must fail simultaneously for the same projected `C1` candidate, the squared term `(3,892 a)^2` stays near `2^(-286)` and changes the `133.546341`-bit submission sum by less than `10^(-6)` bits. Every other STARK/IOP row in [PROOF128.md](PROOF128.md) is unaffected because `COLS = 30`, `THETA_LANES_W24 = 33`, `N = 2^21`, `q = 21`, and max sumcheck degree `27` do not change.

## 4. Masking-rank and privacy impact

Four rows transition from copy-inactive to copy-active: rows `427` (blk 26 r11), `444` (blk 27 r12), `492` (blk 30 r12), and `1019` (blk 63 r11). Rows `43`, `460`, `508`, and `540` were already copy-active. All 278 endpoints of the 139 links lie strictly inside constrained cells, none of the 211 copy-active rows intersects the 280 selected `D` mask positions (`selected(j)`), and row `1023` remains copy-inactive and relation-free in all 27 base columns (**proved** by exact Python check).

| Privacy layout metric | `V2-PIN-2` | `V2-PIN-3` | Delta | Status |
|---|---:|---:|---:|---|
| Copy links (`COPY_LINKS_24_COUNT`) | `133` | `139` | `+6` | Exact |
| Copy patterns (`COPY_PATTERNS_24_COUNT`) | `13` | `16` | `+3` | Exact |
| Copy-active rows (`COPY_ACTIVE_ROWS_24_COUNT`) | `207` | `211` | `+4` | Exact |
| Copy-inactive rows (`|H|`) | `817` | `813` | `-4` | Exact |
| Relation-free base cells (`row < 1023`, `draws`) | `8,250` | `8,246` | `-4` | Exact |
| Total relation-free base cells (incl. row `1023`) | `8,277` | `8,273` | `-4` | Exact |
| Common free base rows (`|B|`, `row < 1023`) | `221` | `220` | `-1` | Exact |
| Spare `D` columns (`|S|`) | `744` | `744` | `0` | Exact |
| `S2_INACTIVE_MASKS` unique count (`f5w24_weights.rs`) | `14` | `14` | `0` | Exact |
| `ACTIVE_ROW_MASKS_24` blocks modified | none | blks `26, 27, 30, 63` | `4` blocks | `6145, 6144, 6144, 3797` |

Running the exact finite-field Gaussian elimination kernel from [zk128.py](zk128.py) on the `V2-PIN-3` layout (`ACTIVE_ROW_MASKS_24` with 211 active rows, `B63_FREE[11] = 4`) verified **full rank on all three minors** (**measured** via optimised Rust elimination):

| Minor (`zk128.py` exact elimination over `M31`) | Matrix shape | Expected full rank | Measured rank | Pivot product | Matrix SHA-256 prefix |
|---|---|---:|---:|---:|---|
| `trace` (`B` columns, balanced at row 1023) | `119 x 220` | `119` | `119` | `991342565` | `baa7f6e6565b5dd7` |
| `helper` (`H` copy-inactive columns) | `254 x 813` | `209` | `209` | `573738708` | `adc41f6f56d38612` |
| `D` (`S` spare columns) | `416 x 744` | `319` | `319` | `1778379911` | `37b447f9ad35fe5d` |

In the `zk128.py` privacy calculation, `live` drops from `2,655` to `2,647`, total prover hash calls per 8-attempt budget drop from `151,520,064` to `151,520,000`, and the single-proof statistical distance bound with exact `F` sampling at `Q = 2^96` remains **`130.999813` bits** (**proved** from the rational formula in `zk128.py`). In `f5w24_rank.rs`, the comment/documentation group sizes for the `600 x 3,072` joint `(D, H1, H2)` matrix update from `(744, 280, 1634, 414)` to `(744, 280, 1626, 422)`.

## 5. Pool changes (`programs/aspis-pool`)

All Pool edits target `programs/aspis-pool/src/pair_forest_w24.rs` (plus `crates/aspis-statement/src/poseidon24.rs` and `f5w24_types.rs` imported by the Pool). `AS2I` and `AS2C` are unchanged. `ASQ2` gains defense-in-depth rejection of `recipient_commitment[9] == 0` / `change_commitment[9] == 0` via `PaymentPublic24::validate`, and continues to dispatch to the registered verifier ELF (which in `V2-PIN-3` is the new verifier ELF).

### 5.1 `AS2D` v2 instruction wire format

`AS2D` bumps the instruction version byte at offset 4 from `1` to `2`, drops the 40-byte caller-supplied `salt`, adds the depositor-chosen `lane_id` and `expected_leaf_index`, and retains the V1 encrypted-note payload parity (`0..=512` bytes). The header shrinks from 96 bytes to **64 bytes**:

```text
0..4    magic "AS2D"
4       version = 2  (rejects V2-PIN-2 version 1 instructions)
5       0 (reserved zero)
6       24 (ROOT_PAGE_24_DIGEST_VER)
7       0 (reserved zero)
8..48   owner_key (40 bytes, canonical Digest24)
48..52  amount (u32 LE, 0 < amount < VALUE_LIMIT)
52      lane_id (u8, 0..8, depositor-chosen)
53      0 (reserved zero)
54..56  encrypted_note_payload_len (u16 LE, <= 512)
56..64  expected_leaf_index (u64 LE, < PAIR_CAPACITY_24 = 2^20)
64..N   exact opaque encrypted-note payload (N = 64 + payload_len <= 576)
```

### 5.2 `AS2D` validation and execution steps

In `load_deposit_inputs_24` and `compute_deposit_append_w24` (porting V1 `codex/fg-deposit-20261211:programs/aspis-pool/src/pair_forest.rs:1295-1340` alongside all `V2-PIN-2` checks):

1. Decode `AS2D` v2: reject wrong magic, version `!= 2`, nonzero reserved bytes (`[5]`, `[7]`, `[53]`), wrong digest version (`[6] != 24`), `payload_len > 512` (`InvalidEncryptedNotePayload`), `bytes.len() != 64 + payload_len` (`InvalidInstructionData`), non-canonical `owner_key` (`InvalidInstructionData`), `amount == 0 || amount >= VALUE_LIMIT` (`InvalidDepositAmount`), `lane_id >= 8` (`InvalidInstructionData`), or `expected_leaf_index >= PAIR_CAPACITY_24` (`InvalidInstructionData`).
2. Authenticate `master` PDA (`InvalidPoolStateAddress` / `InvalidAccountType`) and confirm `master.initialized_lane_mask & (1 << lane_id) != 0` (`StateHistoryMismatch`).
3. Authenticate `lane` PDA using `req.lane_id` (`InvalidPoolStateAddress`), check `lane.master == master.key` and `lane.lane_id == req.lane_id` (`StateHistoryMismatch`), and check `lane.tree.next_leaf_index < PAIR_CAPACITY_24` (`TreeFull`).
4. Check `req.expected_leaf_index == lane.tree.next_leaf_index`; abort with `PoolV1ProgramError::StateHistoryMismatch` (`0x4153_2003`) on mismatch.
5. Derive `salt = derive_deposit_salt_24_pool(req.lane_id, lane.tree.next_leaf_index)` using one width-24 Poseidon2 permutation (`DOMAIN_DEPOSIT_SALT = 0x4153_0006`, input `[lane_id, leaf_index]`, length 2).
6. Compute `commitment = note_commitment_24_pool(&req.owner_key, req.amount, master.identity.asset_id, &salt)`.
7. Check `digest24_canonical(&commitment)` and `commitment[9] != M31::ZERO`; abort with `PoolV1ProgramError::NonCanonicalLeaf` (`0x4153_2007`) if either fails.
8. Compute `leaf_digest = merkle_node_compress_24_pool(&commitment, &[M31::ZERO; 10])` and append via `append_one_24_pool`. All downstream page selection, transfer planning, CPI settlement, exact delta validation, and `write_account_data_v1` writes remain identical to `V2-PIN-2`.

## 6. Verifier, prover, and wire-format changes

### 6.1 Domain separation and proof format

`V2-PIN-3` keeps `PROOF_BYTES == 65,372` bytes exact (identical column count `COLS = 30`, identical 21 binary SHA-256 opening queries, identical 3-point OOD layout, identical `888`-byte `ASR24V01` return data, and identical 316-byte `PaymentPublic24` statement layout). To prevent cross-version proof replay between `V2-PIN-2` and `V2-PIN-3`, `f5w24_format.rs` updates the proof magic and transcript domain tag:

```text
MAGIC      = b"ASPIS5FG"                     (was b"ASPIS5BG")
DOMAIN_TAG = b"v2-f5h-a2t-gaff-b21-q21-fg"   (was b"v2-f5h-a2t-gaff-b21-q21")
```

A `V2-PIN-3` Pool must be deployed fresh and registered with a `V2-PIN-3` verifier ELF; pre-fix notes cannot share a tree with `V2-PIN-3`.

### 6.2 Verifier and prover source changes

The `V2-PIN-3` overlay layers cleanly on top of `pin2/prepare_v2_pin2.sh` without modifying any file in `v2-pin1.sha256` or `v2-pin2.sha256`:

1. `crates/aspis-statement/src/poseidon24.rs`: add `DOMAIN_DEPOSIT_SALT`, `RECIPIENT_SALT_OFFSET_24`, `hash_fields_state_24`, `derive_nullifier_state_24`, `derive_output_salts_24`, `is_valid_deposit_position_24`, and `derive_deposit_salt_24`.
2. `crates/aspis-statement/src/pool_v1/f5w24_types.rs`: drop `salt` from `OutputNoteWitness24`, enforce `commitment[9] != M31::ZERO` in `PairLeafWitness24::single_output` and `PaymentPublic24::validate`, and keep `pair_forest_output_lane_24` (nullifier-driven spend lane).
3. `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`: derive `change_salt` and `recipient_salt` from the nullifier state in `build_transfer_trace_24` and `build_withdrawal_trace_24`; reject `input_cm[9] == 0` or `first_out_cm[9] == 0`; write row `1019` cols `0..4` (`SENTINEL_ROW_24`); update `B63_FREE[11]` from `0` to `4`.
4. `crates/aspis-statement/src/pool_v1/f5w24_copy.rs`: update to 139 links, 16 patterns, 211 active rows, updated `ACTIVE_ROW_MASKS_24` / `INACTIVE_ROW_GROUPS_24` / `GL_*` / `GPL_*` / `TAG_*`, factored `pattern_values_windowed_24` with patterns `13..15`, simplified 5-term `Selectors24::active`, and producer offsets on links 135 and 136 in `evaluate_pair_with_selectors_24`, `evaluate_with_selectors_24`, `evaluate_literal_24`, and `build_copy_helper_f5w24`.
5. `crates/aspis-statement/src/pool_v1/f5w24_terminal.rs`: add the two row-`1019` sentinel residuals into `add_occupancy_lanes_24` at unpacked lanes `14` and `15` (`packed[3]` slots 2 and 3).
6. `crates/aspis-r1-cost-probe/src/f5w24_format.rs`: update `MAGIC` and `DOMAIN_TAG`; retain `PROOF_BYTES == 65,372`.
7. `crates/aspis-r1-cost-probe/src/f5w24_weights.rs`: regenerate `S2_INACTIVE_GROUPS`, `S2_INACTIVE_MASKS` (still 14 masks), and `inactive_tensor_f` from the 211-active-row schedule.
8. `programs/aspis-pool/src/pair_forest_w24.rs`: implement `AS2D` v2 (64-byte header, depositor-chosen lane, `expected_leaf_index` check, `derive_deposit_salt_24_pool`, and `commitment[9] != 0` check).

Because `f5w24_copy.rs`, `f5w24_terminal.rs`, `f5w24_weights.rs`, `f5w24_format.rs`, `f5w24_types.rs`, `f5w24_trace.rs`, `poseidon24.rs`, and `pair_forest_w24.rs` all change, `V2-PIN-3` produces a **new verifier SBF v3 ELF**, a **new Pool SBF v3 ELF**, and **three new Aeneas extractions** (`AspisV2`, `AspisV2Prover`, and `AspisV2Pool`).

## 7. Expected compute-unit, proof-size, and timing impact

All figures in this section are **estimated** from `V2-PIN-2` measurements (`V2-PIN-2.md` §6) and operation counts; Phase 2 replaces every estimate with build-host measurements.

| Metric | `V2-PIN-2` (measured) | `V2-PIN-3` (estimated) | Reason for change |
|---|---:|---:|---|
| Proof size (`PROOF_BYTES`) | `65,372` bytes | `65,372` bytes | Exact layout unchanged |
| `AS2I` peak CU (SPL prefunded) | `135,031` CU | `~135,031` CU | Handler unchanged |
| `AS2D` peak CU (SPL rollover + 512 B payload) | `730,059` CU | `~758,000` CU | `+1` Poseidon2-24 permutation (`derive_deposit_salt_24`) |
| `AS2C` peak CU (prefunded, max lanes) | `272,224` CU | `~272,224` CU | Handler unchanged |
| `ASQ2` genesis peak CU (`SPL-withdrawal-fee37`) | `1,268,041` CU | `~1,270,000–1,272,000` CU | `+6` copy links, `+4` `F*F` muls/pattern call, `+4` offset muls, `+3` sentinel muls, `-1` active term |
| `ASQ2` worst-case search CU (`pool_rol127_wc_max_odd_prefunded`) | `1,276,068` CU | `~1,278,000–1,280,000` CU | Same constant verifier delta; `~20,000` CU headroom below `1,299,999` CU |
| Host prover wall time | baseline | within `+1%` of `V2-PIN-2` | Six extra copy-link terms in `build_copy_helper_f5w24` and two M31 inversions in trace build (<< `1` ms); well within `+10%` gate |
