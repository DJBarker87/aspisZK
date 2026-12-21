# Aspis V2 Faerie Gold specification (`V2-PIN-4` candidate, Option D1)

This specification defines the width-24 Faerie Gold remediation for Aspis V2 under the `V2-PIN-4` candidate (`Option D1` / `B1_packed` from [SALT-OPTIONS.md](SALT-OPTIONS.md), replacing the `V2-PIN-3` capacity-plus-offset rule while preserving the `V2-PIN-3` Pool program and `AS2D` v2 deposit derivation). It ports the owner decisions of 10 December 2026 (`archive/codex/faerie-design-20261209:docs/design/FAERIE-GOLD-FIX.md`) together with the parallel two-block domain-separated squeeze upgrade onto the width-24 Plonky3 `0.6.1` Poseidon2 sponge, the 30-column hardened Circle STARK verifier and prover, and the width-24 Pool handlers. Downstream model proofs, Lean refinements, and wallet implementations build on the constants, row coordinates, link indices, wire layouts, and error rules fixed below.

Target not yet established. The project objective remains more than `128` bits of classical attack-work security without grinding and at most `1,300,000` compute units (CU) for verification and settlement in one Solana transaction after proof staging. In the exact-field model of [PROOF128.md](PROOF128.md), the STARK and interactive oracle proof sum gives `133.546341` bits per submission without grinding, SHA-256 binding sits at the generic `2^128` birthday scale, the single-proof statistical distance bound recomputed in [pin4/zk128_pin4.py](pin4/zk128_pin4.py) is below `2^(-130.9998)` at `Q <= 2^96` external random-oracle queries, and the rational campaign privacy bound at `n = k = p = 2^20`, `Q = 2^96` is `130.242762` bits. Establishing the contract for `V2-PIN-4` still requires porting verifier acceptance refinement, prover refinement, the updated `215`-active-row Lean rank certificates and spend-extraction bridge, formalisation of `SaltFamilyCR_24` and `NullifierHashCR_24`, a multi-submission campaign soundness bound over shared hash logs, cross-call entropy freshness in production wallets, and correspondence across the Solana runtime and SBF compiler.

Throughout this document, quantities are labelled as **measured** (observed from compiled execution on `BUILD_HOST`), **estimated** (derived from operation counts or analytical CU allowances), or **proved** (established by exact finite-field calculation, exact rational arithmetic, or source inspection).

## 1. Design decisions applied to width 24

The six owner decisions of 10 December 2026 bind this specification, with output-salt derivation upgraded from `Q1 A` (`V2-PIN-3`) to Option D1 (`B1_packed`) so that neither output salt determines the other.

1. **Output-salt derivation (Option D1 / `B1_packed`, upgrading `Q1 A`).** In `V2-PIN-3`, `change_salt` equalled the raw capacity slice `S[14..24]` of the nullifier final state `S`, and `recipient_salt` equalled `(S[14..24] + d) mod p` for a fixed public offset `d`. As noted in [SALT-OPTIONS.md](SALT-OPTIONS.md), a transfer recipient who decrypted `recipient_salt` could recover `change_salt = (recipient_salt - d) mod p` offline. `V2-PIN-4` removes `RECIPIENT_SALT_OFFSET_24` and repurposes the two idle Poseidon2-24 trace blocks `29` and `32` as parallel domain-separated sponge squeezes from `S`, extracting the ten rate lanes `T[10..14] || T[0..6]` that match the existing note-absorption copy patterns `5` and `6`. Neither salt reveals the other, both remain deterministic functions of `(nk, s_in)` with zero prover freedom, and the 1,024-row trace layout stays intact.
2. **Named standard assumptions (`Q2`).** Collision resistance of the derived salt family (`SaltFamilyCR_24`) and collision resistance of `derive_nullifier_24` (`NullifierHashCR_24`) are adopted as named standard assumptions alongside the existing width-24 Poseidon2 collision assumptions (`ownerKey`, `noteCommitment`, `nodeCompress`). Under Option D1, all three salt branches are standard domain-separated rate-output Poseidon2-24 squeezes rather than raw capacity slices.
3. **Spent-side and output/deposit-side empty-slot rejection (`Q3 A`).** Both the spent input commitment and every created commitment (first output, second output, and deposit) must have final limb `cm[9] != 0`. This rules out the V2 empty-slot value `PAIR_EMPTY_ROOTS_24[0] = [0; 10]` on both the spend and creation paths, retiring the zero-preimage assumption (`NoteCommitmentZeroPreimageBound`) on width 24 while preserving liveness for created notes.
4. **Pool-derived deposit salt with depositor-chosen lane (`Q4 A` and `Q5`).** The Pool `AS2D` v2 handler drops caller-supplied deposit salts, accepts a depositor-chosen `lane_id` in `0..8` and an `expected_leaf_index` hint, aborts with `StaleDepositLeafIndex` (`0x4153_203A`) if the hint disagrees with `lane.tree.next_leaf_index`, and derives the deposit salt deterministically from `(lane_id, next_leaf_index)` using one width-24 Poseidon2 permutation under `DOMAIN_DEPOSIT_SALT`. The Pool program (`programs/aspis-pool/`) is byte-identical between `V2-PIN-3` and `V2-PIN-4`.
5. **Wallet duplicate-nullifier check retained (`Q6 A`).** Wallet-side duplicate-nullifier detection stays in place as a defensive check.

## 2. Width-24 Poseidon2 sponge and salt formulas

Aspis V2 uses Plonky3 `0.6.1` Poseidon2 over `M31` (`p = 2^31 - 1`) with state width `w = 24`, rate `r = 14` (lanes `0..14`), capacity `c = 10` (lanes `14..24`), digest length `d = 10` (lanes `0..10`), `R_F = 8` full rounds, and `R_P = 22` partial rounds (`crates/aspis-statement/src/poseidon24.rs`). A canonical digest `Digest24 = [M31; 10]` occupies 40 bytes in little-endian limb order with every limb strictly below `p`.

### 2.1 Full-state sponge and nullifier state

Define `hash_fields_state_24(domain: M31, input: &[M31]) -> [M31; 24]` by initialising `st = [0; 24]`, setting `st[14] = domain` and `st[15] = M31(input.len() as u32)`, absorbing consecutive chunks of up to 14 limbs by adding `input[offset + lane]` into `st[lane]` modulo `p`, applying `permute24(&mut st)` after each chunk (or once when `input` is empty), and returning the complete 24-lane final state `st`. The existing `hash_fields_24(domain, input)` returns `st[0..10]`.

The nullifier sponge evaluates `derive_nullifier_state_24(nk, s_in)` with `domain = DOMAIN_NULLIFIER = M31(0x4153_0002)` and `input = nk || s_in` of length 20 (`10 + 10` limbs):

1. Initial state: `st[0..14] = 0`, `st[14] = 0x4153_0002`, `st[15] = 20`, `st[16..24] = 0`.
2. Permutation 0 (trace block 25, rows `400..415`, absorb row `412`): absorbs `nk[0..10]` into lanes `0..10` and `s_in[0..4]` into lanes `10..14`, then applies `permute24`.
3. Permutation 1 (trace block 26, rows `416..431`, absorb row `428`): absorbs `s_in[4..10]` into lanes `0..6` (lanes `6..14` zero), then applies `permute24`.

Let `S = derive_nullifier_state_24(nk, s_in)` be the resulting 24-lane state, which sits in the trace at row `26 * 16 + 11 = 427`. The public nullifier is `nf = S[0..10]` (the first ten rate lanes, 40 bytes); the remaining fourteen lanes `S[10..24]` (`434` bits of state) are private and never published.

### 2.2 Parallel two-block domain-separated spend output salts (Option D1)

Define two domain constants distinct from all existing width-24 domain tags (`0x4153_0001..0x4153_0006` and the Merkle tweak `0x4153_1005` on lane 23):

```text
DOMAIN_CHANGE_SALT    = M31(0x4153_0007)
DOMAIN_RECIPIENT_SALT = M31(0x4153_0008)
```

For every spend with input secrets `(nk, s_in)` and final nullifier state `S = derive_nullifier_state_24(nk, s_in)`, define two parallel sponge squeezes from `S` by adding the respective domain constant into rate lane `0` modulo `p = 2^31 - 1` and applying `permute24`:

```text
T_chg = permute24(S + [DOMAIN_CHANGE_SALT,    0^23])   (Block 29, rows 464..479, Always)
T_rec = permute24(S + [DOMAIN_RECIPIENT_SALT, 0^23])   (Block 32, rows 512..527, PrivateTransfer only)
```

Both output salts are read from the ten rate lanes `10..14 || 0..6` of their respective permutation outputs (`RECIPIENT_SALT_OFFSET_24` is removed and no additive offset is applied):

```text
change_salt    = T_chg[10..14] || T_chg[0..6]    (4 limbs from lanes 10..14, 6 limbs from lanes 0..6)
recipient_salt = T_rec[10..14] || T_rec[0..6]    (PrivateTransfer only)
```

In a withdrawal there is no recipient note, so trace blocks `27`, `28`, and `32` remain dummy zero-input permutations (`pre = 0`, `absorb = 0`), while Block `29` stays active for `change_salt`. Owner keys and values remain free witness fields, so wallets keep using a fresh nullifier key per change note. In Rust (`crates/aspis-statement/src/poseidon24.rs`), `derive_salt_state_from_nullifier_state_24(nf_state, domain)` computes `T = permute24(nf_state + [domain, 0^23])`, `extract_packed_salt_24(&T)` returns `T[10..14] || T[0..6]`, `output_salts_from_state_24(state)` returns `(change_salt, recipient_salt)`, and `derive_output_salts_24(nk, s_in)` returns `output_salts_from_state_24(&derive_nullifier_state_24(nk, s_in))`. `OutputNoteWitness24` keeps `{ owner_key: Digest24, value: u32 }` with no free `salt` field.

### 2.3 Deposit salt formula

Deposits have no input nullifier. Define the deposit-salt domain constant `DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006)` (unchanged from `V2-PIN-3`). A deposit position `(lane_id, leaf_index)` is valid when `lane_id < 8` and `leaf_index < PAIR_CAPACITY_24 = 2^20 < p`. For every valid position:

```text
derive_deposit_salt_24(lane_id, leaf_index)
  = hash_fields_24(DOMAIN_DEPOSIT_SALT, &[M31(lane_id as u32), M31(leaf_index as u32)])
```

This runs one width-24 Poseidon2 permutation on initial state `[lane_id, leaf_index, 0^12, 0x4153_0006, 2, 0^8]` and returns `st[0..10]`. The deposit salt is public and reconstructible by the recipient from `(lane_id, leaf_index)`. Because all three salt branches are domain-separated Poseidon2-24 rate outputs (`DOMAIN_CHANGE_SALT`, `DOMAIN_RECIPIENT_SALT`, `DOMAIN_DEPOSIT_SALT`), within-spend, cross-spend, and deposit-versus-spend salt collisions all fall under `SaltFamilyCR_24`:

```text
SaltFamilyCR_24: no two distinct inputs to
  (0, nk, s_in)          |-> extract_packed_salt_24(&derive_salt_state_from_nullifier_state_24(&derive_nullifier_state_24(nk, s_in), DOMAIN_CHANGE_SALT))
  (1, nk, s_in)          |-> extract_packed_salt_24(&derive_salt_state_from_nullifier_state_24(&derive_nullifier_state_24(nk, s_in), DOMAIN_RECIPIENT_SALT))
  (2, lane_id, leaf_idx) |-> derive_deposit_salt_24(lane_id, leaf_idx)
collide, where distinct spends already have distinct (nk, s_in) because accepted
nullifiers are pairwise distinct via the Pool B1 marker account, and distinct
deposits have distinct (lane_id, leaf_idx) because each lane's tree index is
strictly increasing.
```

Within a single spend, `S + [DOMAIN_CHANGE_SALT, 0^23] != S + [DOMAIN_RECIPIENT_SALT, 0^23]` unconditionally and `permute24` is a bijection, so `T_chg != T_rec`; colliding the two ten-limb projections requires a 310-bit truncated output collision (birthday scale `p^5 ≈ 2^155.0`). Under `ownerKey` CR, `NullifierHashCR_24`, and `SaltFamilyCR_24`, any two distinct notes created in a fresh `V2-PIN-4` Pool for the same owner have distinct salts and therefore distinct nullifiers.

### 2.4 Privacy properties of Option D1 derived salts

A transfer recipient decrypts `recipient_salt = T_rec[10..14] || T_rec[0..6]` from the `ASNE` v2 envelope and observes `nf = S[0..10]` on-chain. Recovering `change_salt` requires inverting a full 30-round Poseidon2-24 permutation with fourteen unknown input lanes `S[10..24]` (`434` bits) and fourteen unknown output lanes `T_rec[6..10] || T_rec[14..24]`. Even if the recipient knows or guesses `pk_chg` and `v_chg`, the recipient cannot test guesses against `cm_chg` and cannot compute `nf_chg` if the sender's change spending key is later compromised. Symmetrically, leaking `change_salt` alone reveals nothing about `recipient_salt`. A passive observer sees `nf`, `cm_chg`, and `cm_rec` separated by a full 30-round Poseidon2-24 permutation rather than sharing raw capacity lanes of `S`. As before, anyone who compromises the sender's spent-note secrets `(nk, s_in)` can recompute `S` and both derived salts, so wallets should erase spent-note secrets after settlement. The zero-knowledge simulation theorems in [ZK128.md](ZK128.md) and [PIN3-RANK.md](PIN3-RANK.md) quantify over arbitrary valid witnesses and hold once the `215`-active-row layout passes the exact rank certificates in Section 4.

## 3. Empty-slot rejection and width-24 AIR changes

### 3.1 Empty-slot value and sentinel rule

In V2 width 24, `PAIR_EMPTY_ROOTS_24[0]` is the all-zero 10-limb digest `[M31::ZERO; 10]`. `V2-PIN-4` preserves the protocol-wide final-limb rule `cm[9] != M31::ZERO` on every commitment:

1. **Spent input commitment (soundness).** The spend AIR enforces `input_cm[9] * input_cm_inv - 1 = 0` on row `1019`.
2. **First output commitment (liveness).** The spend AIR enforces `first_out_cm[9] * first_out_cm_inv - 1 = 0` on row `1019` (`recipient_commitment` on private transfer, `change_commitment` on withdrawal).
3. **Second output commitment (liveness).** On private transfers, `OUTPUT_OCCUPANCY_ROW_24` (row `1018`) enforces `second_cm[9] * second_inv - 1 = 0` (`change_commitment`).
4. **Public statement codec defence in depth.** `PaymentPublic24::validate` rejects `recipient_commitment[9] == M31::ZERO` on private transfers and `change_commitment[9] == M31::ZERO` on both transfers and withdrawals.
5. **Deposit commitment (liveness).** The Pool `AS2D` v2 handler rejects any deposit whose computed commitment has `commitment[9] == M31::ZERO` with `PoolV1ProgramError::NonCanonicalLeaf` (`0x4153_2007`).

For a uniform commitment, `cm[9] == 0` occurs with probability `1 / (2^31 - 1) ≈ 2^(-31)` per note (`≈ 2^(-30)` per two-output transfer, `≈ 2^(-31)` per withdrawal or deposit). When a spend's derived output commitment hits `cm[9] == 0`, the wallet selects a different input note (or adjusts the amount or change owner key); for a deposit, the depositor retries with another lane or amount.

### 3.2 Committed columns, trace layout, and Block 29 / Block 32 terminal equations

`V2-PIN-4` preserves **all 30 committed columns** (`COLS = 30`: 27 base `M31` columns `state[0..24]` and `aux[0..3]`, 2 `F`-valued copy-helper columns `H1`/`H2` in `C2`, and 1 `F`-valued sumcheck mask column `D` in `C1`), the 1,024-row trace (64 blocks of 16 rows), the 57 Poseidon2 blocks, the 6 path-aux blocks, and the 1 value/occupancy/sentinel block (`63`).

Row `1019` (`SENTINEL_ROW_24 = 63 * 16 + 11`) retains the four sentinel cells from `V2-PIN-3`, with `B63_FREE[11] = 4` unchanged (`B63_FREE = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0]`):

| Row `1019` column | Witness value | Link source | Residual (degree 2 in trace) |
|---:|---|---|---|
| `state[0][1019]` | `input_cm[9]` | `(row 43, col 9)` (block 2 row 11) | `z[0] * z[1] - 1 = 0` |
| `state[1][1019]` | `input_cm[9]^(-1)` in `M31` | witness inverse | (same) |
| `state[2][1019]` | `first_out_cm[9]` | `(row 540, col 9)` (block 33 row 12) | `z[2] * z[3] - 1 = 0` |
| `state[3][1019]` | `first_out_cm[9]^(-1)` in `M31` | witness inverse | (same) |

In `f5w24_terminal.rs::add_schedule_lanes_24`, the dummy-block selector `fixed` changes from `sel.high[3] + sel.high[29] + sel.high[32]` to `sel.high[3]` on private transfers and `sel.high[3] + sel.high[32]` on withdrawals (defining `rec_salt_blk = is_tr * sel.high[32]`, so `fixed = sel.high[3] + (1 - is_tr) * sel.high[32]`):

1. **Initial row (`low[0]`).** Only `fixed` blocks (Block `3`, plus Blocks `27, 28, 32` on withdrawal) zero their initial state via `fixed`; Block `29` (always) and Block `32` (on private transfer) receive their 24-lane initial state `S` via copy links `133` and `134` from Block `26` row `427`.
2. **Absorb row (`low[12]`).** Setting `b0 = fixed + sel.high[29] + rec_salt_blk` zeroes all 24 absorb lanes on Block `29` and active Block `32`, then subtracting `p_low12.mul(sel.high[29] * DOMAIN_CHANGE_SALT + rec_salt_blk * DOMAIN_RECIPIENT_SALT)` from `packed[6]` slot `0` pins absorb lane `0` to `DOMAIN_CHANGE_SALT` on Block `29` and `DOMAIN_RECIPIENT_SALT` on active Block `32` (while leaving absorb lane `0` zero on withdrawal Block `32`).

This uses zero extra packed semantic lanes (`PACKED_SEMANTIC_LANES_W24 = 24`, `THETA_LANES_W24 = 33`), keeps the maximum individual sumcheck variable degree at `27`, and leaves `add_occupancy_lanes_24` (including the row-`1019` sentinel residuals in unpacked lanes `14` and `15`) identical to `V2-PIN-3`.

### 3.3 Copy-link schedule (141 links) and patterns (14 patterns)

Reusing existing Pattern `5` (`10..14`) and Pattern `6` (`0..6`) for both squeezed salt outputs eliminates `V2-PIN-3`'s two capacity patterns (`14..18` and `18..24`), leaving `COPY_PATTERNS_24_COUNT = 14` (patterns `0..12` from `V2-PIN-2` plus Pattern `13` = `[9]` for the two sentinel links). All `RECIPIENT_SALT_OFFSET_24` offset terms are removed from `evaluate_pair_with_selectors_24`, `evaluate_with_selectors_24`, `evaluate_literal_24`, and `build_copy_helper_f5w24`.

The schedule gains eight links beyond the 133 `V2-PIN-2` links (two more than `V2-PIN-3`), for `COPY_LINKS_24_COUNT = 141` (`tags 0x4400_0000..0x4400_008c`):

| Link index | Tag | Name | Producer row (slot, pat) | Consumer row (slot, pat) | Weight | Producer offset |
|---:|---|---|---|---|---|---|
| 133 | `0x4400_0085` | `ChangeSaltCarry` | `427` (blk 26 r11, p0, pat 0: `0..24`) | `464` (blk 29 r0, c0, pat 0: `0..24`) | `Always` (`wk=0`) | none |
| 134 | `0x4400_0086` | `RecipientSaltCarry` | `427` (blk 26 r11, p1, pat 0: `0..24`) | `512` (blk 32 r0, c0, pat 0: `0..24`) | `PrivateTransfer` (`wk=1`) | none |
| 135 | `0x4400_0087` | `ChangeSaltHead` | `475` (blk 29 r11, p0, pat 5: `10..14`) | `492` (blk 30 r12, c0, pat 5: `10..14`) | `Always` (`wk=0`) | none |
| 136 | `0x4400_0088` | `ChangeSaltTail` | `475` (blk 29 r11, p1, pat 6: `0..6`) | `508` (blk 31 r12, c0, pat 6: `0..6`) | `Always` (`wk=0`) | none |
| 137 | `0x4400_0089` | `RecipientSaltHead` | `523` (blk 32 r11, p0, pat 5: `10..14`) | `444` (blk 27 r12, c0, pat 5: `10..14`) | `PrivateTransfer` (`wk=1`) | none |
| 138 | `0x4400_008a` | `RecipientSaltTail` | `523` (blk 32 r11, p1, pat 6: `0..6`) | `460` (blk 28 r12, c0, pat 6: `0..6`) | `PrivateTransfer` (`wk=1`) | none |
| 139 | `0x4400_008b` | `InputCmSentinel` | `43` (blk 2 r11, p1, pat 13: `[9]`) | `1019` (blk 63 r11, c0, pat 7: `[0]`) | `Always` (`wk=0`) | none |
| 140 | `0x4400_008c` | `FirstOutputCmSentinel` | `540` (blk 33 r12, p0, pat 13: `[9]`) | `1019` (blk 63 r11, c1, pat 9: `[2]`) | `Always` (`wk=0`) | none |

Every row preserves `prod_cnt[r] <= 2` and `cons_cnt[r] <= 2` across all `1,024` rows (**proved** by script check in `pin4/faerie_v2_pin4.py` and `pin4/zk128_pin4.py`). `N_GL = 32` and `N_GPL = 51` stay unchanged from `V2-PIN-3`, `S2_INACTIVE_MASKS` shrinks from `14` to `13` unique masks, and `pattern_values_windowed_24` drops `w14_4` and `w18_6`, adding only `lz9 = lambda * z[9]` (Pattern `13`) over `V2-PIN-2`.

### 3.4 Soundness term verification

With `141` copy links (`<= 121` simultaneously enabled after the `20` mutually exclusive append-level pairs), the comparison degree is `121 * 24 = 2,904 <= 3,192` and the pole-plus-numerator degree is `(1 + 2 * 141) + (2 * 121 - 1) = 283 + 241 = 524 <= 532` (**proved** by direct substitution). Both stay inside the certified slack established in [BRIDGE.md](BRIDGE.md), so the squared copy-check error stays below `469 * (3,724 a)^2` (`a = ceil(2^256 / p^5) / 2^256 ≈ 2^(-155)`) and the `133.546341`-bit submission soundness sum in [PROOF128.md](PROOF128.md) changes by `0` bits.

## 4. Masking-rank certificates and privacy accounting

Relative to `V2-PIN-3`, four rows transition from copy-inactive to copy-active: `464` (blk 29 r0), `475` (blk 29 r11), `512` (blk 32 r0), and `523` (blk 32 r11). All `282` endpoints of the `141` links lie inside relation-constrained cells, none of the `215` copy-active rows intersects the `280` selected `D` mask positions, and row `1023` remains copy-inactive and relation-free in all `27` base columns (**proved** by `pin4/zk128_pin4.py`).

| Privacy layout metric | `V2-PIN-2` | `V2-PIN-3` | `V2-PIN-4` (D1) | Delta vs `V2-PIN-3` |
|---|---:|---:|---:|---:|
| Copy links (`COPY_LINKS_24_COUNT`) | `133` | `139` | `141` | `+2` |
| Copy patterns (`COPY_PATTERNS_24_COUNT`) | `13` | `16` | `14` | `-2` |
| Copy-active rows (`COPY_ACTIVE_ROWS_24_COUNT`) | `207` | `211` | `215` | `+4` |
| Copy-inactive rows (`|H|`) | `817` | `813` | `809` | `-4` |
| Relation-free base cells (`row < 1023`, `draws`) | `8,250` | `8,246` | `8,246` | `0` |
| Total relation-free base cells (incl. row `1023`) | `8,277` | `8,273` | `8,273` | `0` |
| Common free base rows (`|B|`, `row < 1023`) | `221` | `220` | `220` | `0` |
| Spare `D` columns (`|S|`) | `744` | `744` | `744` | `0` |
| `S2_INACTIVE_MASKS` unique count (`f5w24_weights.rs`) | `14` | `14` | `13` | `-1` |
| `ACTIVE_ROW_MASKS_24` blocks modified vs `V2-PIN-2` | none | `26, 27, 30, 63` | `26, 27, 29, 30, 32, 63` | `+2` blocks (`29, 32`: `2049`) |

Exact finite-field Gaussian elimination over `GF(2^31 - 1)` in [pin4/zk128_pin4.py](pin4/zk128_pin4.py) (`v2_pin4_rank_certificate.json`) and explicit right-inverse verification (`A * R = I mod (2^31 - 1)` across all `167,884` entries) in [pin4/rank_cert_pin4.py](pin4/rank_cert_pin4.py) ([v2_pin4_rank_right_inverse_certificate.json](v2-pin4-evidence/v2_pin4_rank_right_inverse_certificate.json)) certify full rank on all four `PIN3-RANK` minors (**proved**):

| Minor (`GF(2^31 - 1)`) | Matrix shape | Certified rank | Elimination pivot product / Matrix SHA-256 prefix | Right-inverse `A * R = I` entries / Matrix & Cert SHA-256 prefix |
|---|---|---:|---|---|
| `Mask` (front `S` rows) | `92 x 744` | `91` | — | `8,281` / `4a35bf2e` & `dd1a6c3a` |
| `D` (spare `S` cols) | `416 x 744` | `319` | `451374614` / `f374c8d76c4ddaca` | `101,761` / `2ab9393f` & `e3603db8` |
| `Helper` (`H` inactive cols) | `254 x 809` | `209` | `1251651800` / `8c9b696dae9cef65` | `43,681` / `fc2fbd6f` & `e18eeae5` |
| `Trace` (`B` cols, balanced at `1023`) | `119 x 220` | `119` | `991342565` / `baa7f6e6565b5dd7` | `14,161` / `d3773494` & `207e5b53` (unchanged from `V2-PIN-3`) |

Because `draws = 8,246` is unchanged, `live` drops from `2,647` to `2,639`, total prover hash calls stay `151,520,000`, the single-proof statistical distance bound at `Q = 2^96` remains **`130.999813` bits** (**proved**), and the exact rational campaign privacy bound (`n = k = p = 2^20`, `Q = 2^96`, `free = 8,246`) remains **`130.242761971634553` bits** (`620900 / 10^45 < D < 620901 / 10^45`, reduced fraction SHA-256 `9c08a45f5ad48fec...`, **proved**). In `f5w24_rank.rs`, the joint `(D, H1, H2)` partition updates from `(744, 280, 1626, 422)` to `(744, 280, 1618, 430)`.

## 5. Pool specification (`programs/aspis-pool`, unchanged from `V2-PIN-3`)

Option D1 does not alter `programs/aspis-pool/`, `pair_forest_accounts.rs`, or `f5w24_types.rs`; every Pool-imported function in `poseidon24.rs` lies above the Option D1 output-salt edits, so `aspis_pool.so` (`505,312` bytes, SHA-256 `f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f`) is **byte-identical** to `V2-PIN-3`.

### 5.1 `AS2D` v2 instruction wire format

`AS2D` uses version `2` with a `64`-byte header and `0..=512` opaque encrypted-note payload bytes:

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

In `load_deposit_inputs_24` and `compute_deposit_append_w24`:

1. Decode `AS2D` v2: reject wrong magic, version `!= 2`, nonzero reserved bytes (`[5]`, `[7]`, `[53]`), wrong digest version (`[6] != 24`), `payload_len > 512` (`InvalidEncryptedNotePayload`), `bytes.len() != 64 + payload_len` (`InvalidInstructionData`), non-canonical `owner_key` (`InvalidInstructionData`), `amount == 0 || amount >= VALUE_LIMIT` (`InvalidDepositAmount`), `lane_id >= 8` (`InvalidInstructionData`), or `expected_leaf_index >= PAIR_CAPACITY_24` (`InvalidInstructionData`).
2. Authenticate `master` PDA (`ASM8` version `3`, `InvalidPoolStateAddress` / `InvalidAccountType`) and confirm `master.initialized_lane_mask & (1 << lane_id) != 0` (`StateHistoryMismatch`).
3. Authenticate `lane` PDA (`ASPF24L1` version `2`) using `req.lane_id`, check `lane.master == master.key` and `lane.lane_id == req.lane_id` (`StateHistoryMismatch`), and check `lane.tree.next_leaf_index < PAIR_CAPACITY_24` (`TreeFull`).
4. Check `req.expected_leaf_index == lane.tree.next_leaf_index`; abort with `PoolV1ProgramError::StaleDepositLeafIndex` (`0x4153_203A`) on mismatch.
5. Derive `salt = derive_deposit_salt_24_pool(req.lane_id, lane.tree.next_leaf_index)` using one width-24 Poseidon2 permutation (`DOMAIN_DEPOSIT_SALT = 0x4153_0006`, input `[lane_id, leaf_index]`, length `2`).
6. Compute `commitment = note_commitment_24_pool(&req.owner_key, req.amount, master.identity.asset_id, &salt)`.
7. Check `digest24_canonical(&commitment)` and `commitment[9] != M31::ZERO`; abort with `PoolV1ProgramError::NonCanonicalLeaf` (`0x4153_2007`) if either fails.
8. Compute `leaf_digest = merkle_node_compress_24_pool(&commitment, &[M31::ZERO; 10])` and append via `append_one_24_pool`.

## 6. Verifier, prover, and wire-format changes

### 6.1 Domain separation and proof format

`V2-PIN-4` keeps `PROOF_BYTES == 65,372` bytes exact (`COLS = 30`, `21` binary SHA-256 opening queries, `3`-point OOD layout, `888`-byte `ASR24V01` return data, and `316`-byte `PaymentPublic24` statement layout). To prevent cross-version proof replay against `V2-PIN-3` and `V2-PIN-2`, `f5w24_format.rs` updates the proof magic and transcript domain tag, and `r1_pool_adapter_w24.rs` updates the verifier profile and release bindings:

```text
MAGIC           = b"ASPIS5F4"                       (was b"ASPIS5FG" in V2-PIN-3)
DOMAIN_TAG      = b"v2-f5h-a2t-gaff-b21-q21-fg4"    (27 bytes; was 26 bytes "...-fg")
PROFILE_BINDING = a76c58256431fa209afaf1d748f76935b4ad511eb6be68618e31d5b9d802ac54
RELEASE_BINDING = 24b80457b2130ec778fa249cd176b78b9fe32cb776c243f3041492a8973191e5
```

Because `42 + 27 + 1 + 4 + 8 = 82 <= 96`, the `96`-byte transcript header buffer in `f5w24_verify.rs` requires no widening. A `V2-PIN-4` Pool deployment registers the `V2-PIN-4` verifier ELF (`ac8ac849...`) and bindings, rejecting `V2-PIN-3` proofs and bindings at both the adapter and transcript layers.

### 6.2 Verifier and prover source overlay (`pin4/faerie_v2_pin4.py`)

[pin4/faerie_v2_pin4.py](pin4/faerie_v2_pin4.py) layers directly on top of `pin3/prepare_v2_pin3.sh` (verifier/Pool, modifying `8` files in [pin4/pin4-sources.sha256](pin4/pin4-sources.sha256)) and `pin3/prepare_v2_pin3_prover.sh` (prover, modifying `7` files in [pin4/pin4-prover-sources.sha256](pin4/pin4-prover-sources.sha256)):

1. `crates/aspis-statement/src/poseidon24.rs`: remove `RECIPIENT_SALT_OFFSET_24`; add `DOMAIN_CHANGE_SALT`, `DOMAIN_RECIPIENT_SALT`, `derive_salt_state_from_nullifier_state_24`, and `extract_packed_salt_24`; update `output_salts_from_state_24` and `derive_output_salts_24`.
2. `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`: populate Block `29` (always, absorb lane `0 = DOMAIN_CHANGE_SALT`) and Block `32` (`PrivateTransfer`, absorb lane `0 = DOMAIN_RECIPIENT_SALT`; zero dummy on withdrawal) from nullifier state `S` at row `427`.
3. `crates/aspis-statement/src/pool_v1/f5w24_copy.rs`: update to `141` links, `14` patterns, `215` active rows, regenerated `ACTIVE_ROW_MASKS_24` / `INACTIVE_ROW_GROUPS_24` / `GL_*` / `GPL_*` / `TAG_*`, simplified `pattern_values_windowed_24` (dropping `w14_4` and `w18_6`), and removal of all `RECIPIENT_SALT_OFFSET_24` offset terms.
4. `crates/aspis-statement/src/pool_v1/f5w24_terminal.rs`: update `add_schedule_lanes_24` for Block `29` (always) and Block `32` (`PrivateTransfer`) carry inputs and domain-tag absorb lane `0`.
5. `crates/aspis-r1-cost-probe/src/f5w24_format.rs`: update `MAGIC` (`ASPIS5F4`) and `DOMAIN_TAG` (`...-fg4`); retain `PROOF_BYTES == 65,372`.
6. `crates/aspis-r1-cost-probe/src/f5w24_weights.rs`: regenerate `S2_INACTIVE_GROUPS`, `S2_INACTIVE_MASKS` (`13` unique masks, down from `14`), and `inactive_tensor_f` for the `215`-active-row schedule.
7. `crates/aspis-r1-cost-probe/src/f5w24_rank.rs`: update the active-row assertion from `211` to `215` and joint partition counts to `(744, 280, 1618, 430)`.
8. `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` (verifier tree only): update `PROFILE_BINDING` and `RELEASE_BINDING` to `V2-PIN-4`.

## 7. Measured compute-unit, proof-size, and timing impact (`V2-PIN-4` vs `V2-PIN-3`)

All figures in this section are **measured** on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` cgroup scopes (`-j3`, release optimisation, zero swap, local LiteSVM with signature verification enabled); full tables appear in [V2-PIN-4.md](V2-PIN-4.md).

| Metric | `V2-PIN-3` (measured) | `V2-PIN-4` (measured) | Delta |
|---|---:|---:|---:|
| Proof size (`PROOF_BYTES`) | `65,372` bytes | `65,372` bytes | `0` bytes |
| Verifier SBF v3 ELF (`aspis_r1_cost_probe_program.so`) | `1,796,096` bytes | `1,777,096` bytes | `-19,000` bytes |
| Pool SBF v3 ELF (`aspis_pool.so`) | `505,312` bytes | `505,312` bytes | `0` bytes (byte-identical) |
| `AS2I` peak CU (SPL prefunded) | `135,031` CU | `135,031` CU | `0` CU |
| `AS2D` v2 peak CU (SPL rollover + 512 B payload) | `762,843` CU | `762,843` CU | `0` CU |
| `AS2C` peak CU (prefunded, max lanes) | `272,224` CU | `272,224` CU | `0` CU |
| `ASQ2` genesis peak CU (`SPL-withdrawal-fee37`) | `1,277,726` CU | `1,277,623` CU | `-103` CU |
| `ASQ2` worst-case search CU (`pool_rol127_wc_max_odd_prefunded`) | `1,289,359` CU | `1,285,958` CU | **`-3,401` CU** (`+14,041` headroom) |
| Analytical worst-case ceiling (**estimated**) | `1,295,420` CU | `1,291,981` CU | **`-3,439` CU** (`+8,018` headroom) |
| Host prover median wall (`withdrawal` / `transfer`, 3 interleaved trials) | `5,964.08` / `6,005.83` ms | `5,925.94` / `5,960.62` ms | `-0.64%` / `-0.75%` |
