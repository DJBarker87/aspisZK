# Output-salt derivation options for Aspis V2 (and V1)

This design study evaluates alternatives to the `Q1 A` Faerie Gold output-salt derivation frozen in `V2-PIN-3` ([FAERIE-V2.md](FAERIE-V2.md), [V2-PIN-3.md](V2-PIN-3.md)) and implemented on the V1 Faerie Gold branch (`codex/fg-integrate-20261211`). Under `Q1 A`, a spend sets the change salt to the ten capacity lanes `S[14..24]` of the nullifier-sponge final state `S`, and sets the recipient salt to `(S[14..24] + d) mod p` for a fixed public digest `d`. As recorded in [REFEREE-PRIV3.md](REFEREE-PRIV3.md) item 2, a transfer recipient who decrypts the recipient envelope recovers `s_chg = (s_rec - d) mod p`, tests candidate `(pk_chg, v_chg)` pairs offline against the published change commitment, learns the sender's change value whenever `pk_chg` is known or guessable, and links the next spend directly if the sender's change spending key is later compromised.

Target not yet established. The project objective remains more than `128` bits of classical attack-work security without grinding within `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. No frozen pin, Rust source file, ELF, or Lean module is modified by this study. All prototype builds ran in an isolated scratch overlay copy on `BUILD_HOST` and were removed after recording their measurements.

Throughout this document, quantities are labelled as **measured** (observed from compiled SBF v3 builds, host prover runs, or signed LiteSVM execution on `BUILD_HOST`), **estimated** (derived from operation counts or analytical CU allowances), or **proved** (established by exact `GF(2^31 - 1)` elimination, exact rational arithmetic, or direct inspection of the pinned source and Lean files).

## 1. Root cause and comparison with Zcash Sapling and Orchard

In Aspis, a single ten-limb field element vector `salt` performs two separate cryptographic jobs. Inside `derive_nullifier_24(nk, salt)`, the salt supplies note uniqueness so that two notes belonging to the same owner produce distinct nullifiers and cannot trigger a Faerie Gold collision. Inside `note_commitment_24(pk, salt, v, asset)`, the same salt supplies the sole blinding factor that hides the owner key `pk` and note value `v` from offline dictionary attacks against the published commitment.

Zcash Sapling and Orchard avoid the recipient-side change leak by separating note uniqueness from commitment blinding.

1. **Zcash Sapling (Zcash Protocol Specification §3.2, §4.7.2, §4.16, and ZIP-212).** Sapling binds each nullifier to the note's unique Merkle tree position `pos` through `rho* = MixingPedersenHash(cm, pos)` and `nf = PRF^nfSapling(nk*, rho*)` (§4.16). Because every created note sits at a distinct leaf position `pos`, two notes cannot share `(cm, pos)` without a hash collision. Commitment blinding comes from a separate 32-byte random seed `rseed` sampled independently per output note by the sender; under ZIP-212, the commitment trapdoor is derived as `rcm = PRF^expand_{rseed}([0x04])` (§4.7.2). Decrypting `rseed_rec` reveals nothing about `rseed_chg`.
2. **Zcash Orchard (Zcash Protocol Specification §3.2, §4.7.3, §4.16, §5.4.8.4, and ZIP-224).** Each Orchard Action pairs one spend with one output and sets the created note's uniqueness tag directly to the spent note's public nullifier, `rho_new = nf_old` (§4.7.3). Because a consensus-valid nullifier never repeats, `rho_new` is globally unique with no hash assumption. Because `rho_new` is public, Orchard never relies on `rho_new` to blind the commitment. Instead, the sender samples an independent 32-byte `rseed` for each output note and derives both the commitment trapdoor `rcm = ToScalar^Orchard(PRF^expand_{rseed}([0x05] || rho))` and the nullifier blinding scalar `psi = ToBase^Orchard(PRF^expand_{rseed}([0x09] || rho))` (§4.7.3), forming `cm = NoteCommit^Orchard_{rcm}(g_d, pk_d, v, rho, psi)` and `nf = DeriveNullifier_nk(rho, psi, cm)` (§4.16). A two-output payment executes two Actions (using a dummy spend when spending one real input), so each output has its own public `rho` and its own independent secret `rseed`.

Aspis V2 cannot adopt Sapling's position-in-nullifier rule without packing 24 path-direction bits into the nullifier sponge and rewriting the double-spend invariants, and Aspis V2 cannot add a fresh 8-to-10-limb blinding field `rseed` to `note_commitment_24` without expanding the note commitment from 22 to 30–32 limbs (adding a third permutation per note, changing `AS2D` on-chain deposits, and redesigning wallet note formats). Instead, Aspis V2 already holds a structural advantage inside its frozen 1,024-row trace that V1 lacks.

## 2. Structural opportunity inside the width-24 trace

The Aspis V2 spend trace has `64` blocks of `16` rows (`1,024` rows total), matching V1's block numbering: `57` Poseidon2 blocks (`0..56`), `6` path-auxiliary blocks (`57..62`), and `1` value, occupancy, and sentinel block (`63`). In V1 (width `16`, rate `8`), each 18-limb `note_commitment` consumes three Poseidon2 permutations, so all `57` Poseidon2 blocks are occupied (blocks `1..3` for the input note, `27..29` for the recipient note, and `30..32` for the change note).

In V2 (width `24`, rate `14`, capacity `10`, digest `10`), each 22-limb `note_commitment_24` fits in two permutations (`14 + 8 = 22` limbs). As a result, three Poseidon2-24 blocks inside the `57` Poseidon2 blocks are already evaluated by the Poseidon2 AIR on every proof and currently sit idle as dummy zero-input permutations (`f5w24_trace.rs` lines 1609, 1721, 1724; `f5w24_terminal.rs` `fixed = sel.high[3] + sel.high[29] + sel.high[32]`):

- **Block `3`** (rows `48..63`): unused third block of the input note commitment.
- **Block `29`** (rows `464..479`): unused third block of the recipient note commitment.
- **Block `32`** (rows `512..527`): unused third block of the change note commitment.

Repurposing Block `29` and Block `32` to compute domain-separated Poseidon2-24 permutations adds zero trace rows, zero committed columns, zero proof bytes, zero new Poseidon2 AIR constraints, and zero loss of relation-free base cells (`8,246` free cells unchanged). Because those blocks eliminate the constant-offset arithmetic (`RECIPIENT_SALT_OFFSET_24`) and reduce the stage-2 inactive-mask table from `14` to `13` unique masks, repurposing them **reduces** worst-case on-chain verifier CU relative to frozen `V2-PIN-3`.

## 3. Summary comparison of options

Every option below preserves the single-transaction verification-and-settlement contract, `COLS = 30`, `1,024` trace rows, sumcheck degree `27`, `THETA_LANES_W24 = 33`, `PROOF_BYTES = 65,372`, and the Pool `AS2D` v2 deposit-salt derivation (`AspisV2Pool` logic is unchanged across all options). All rank triples `(119, 209, 319)` are **proved** by exact `GF(2^31 - 1)` Gaussian elimination over the concrete schedules.

| Option | Construction (V2 width-24) | Recipient recovers `s_chg`? | `s_chg` leak reveals `s_rec`? | Unused blocks used | Links / Pats / Active | Free base cells (`<1023`) | `ASQ2` worst-case CU (`pool_rol127_wc_max_odd_prefunded`) | Delta vs `V2-PIN-3` (`1,289,359`) | Estimated analytical ceiling (`<1,299,999`) | Works in V1 (1,024 rows)? |
|---|---|---|---|---:|---|---:|---:|---:|---:|---|
| **A** (status quo, `V2-PIN-3`) | `s_chg = S[14..24]`; `s_rec = S[14..24] + d` | **Yes** (`s_rec - d`) | **Yes** (`s_chg + d`) | `0` | `139 / 16 / 211` | `8,246` | `1,289,359` (**measured**) | `0` | `1,295,420` (`+4,579`) | Yes (already in V1) |
| **B1** (`B1_std`, 2-block parallel squeeze, `0..10`) | `T_chg = perm24(S + [DOM_CHG, 0^23])`; `T_rec = perm24(S + [DOM_REC, 0^23])`; `s = T[0..10]` | **No** | **No** | `2` (Blk `29, 32`) | `141 / 16 / 215` | `8,246` | `1,287,195` (**measured**) | **`-2,164`** | `1,293,151` (`+6,848`) | No (needs `2,048` rows) |
| **D1** (`B1_packed`, **recommended**, 2-block parallel squeeze, `10..14 \|\| 0..6`) | Same `T_chg, T_rec` as B1; `s = T[10..14] \|\| T[0..6]` (reuses patterns `5, 6`) | **No** | **No** | `2` (Blk `29, 32`) | `141 / 14 / 215` | `8,246` | `1,285,755` (**measured**) | **`-3,604`** | `1,291,768` (`+8,231`) | No (needs `2,048` rows) |
| **B2** (`B2_oneway`, 1-block hash of `s_chg`) | `s_chg = S[14..24]`; `s_rec = perm24([s_chg[4..10], 0^4, s_chg[0..4], DOM_REC, 14, 0^8])[10..14 \|\| 0..6]` | **No** | **Yes** (`H(s_chg)`) | `1` (Blk `29`, transfer only) | `141 / 16 / 213` | `8,246` | `1,289,307` (**measured**) | **`-52`** | `1,295,216` (`+4,783`) | No (needs `2,048` rows) |
| **C1** (0-block `nk`-keyed `cap(B0)` mask) | `s_rec = S[14..24] + d`; `s_chg = S[14..24] + B0[14..24]` via helper rows `1021, 912` | **No** | **No** (caveat under `nk` reuse) | `0` | `142 / 19 / 213` | `8,216` (`-30`) | `~1,296,000–1,299,000` (**estimated**) | **`+7,000` to `+10,000`** | `>1,300,000` risk (**estimated**) | **Yes** (fits `1,024` rows, `55,815` B) |
| **C2** (1-block `nk`-mixed perm in Blk `29`) | `s_rec = S[14..24]`; `s_chg = perm24([nk, 0, 0, DOM_CHG, 20, S[14..24]])[10..14 \|\| 0..6]` | **No** | **No** | `1` (Blk `29`, always) | `141 / 17 / 214` | `8,246` | `~1,291,000–1,292,500` (**estimated**) | **`+1,600` to `+3,100`** | `~1,297,000–1,298,500` (**estimated**) | No (needs `2,048` rows) |

## 4. Detailed evaluation of each option

### Option A: Keep `Q1 A` and document the leak

**Exact construction.** As specified in [FAERIE-V2.md](FAERIE-V2.md) §2.1–2.2, `S = derive_nullifier_state_24(nk, s_in)` sits at Block `26` row `427`. The change salt is `s_chg = S[14..24]`, and on private transfers the recipient salt is `s_rec[j] = (S[14 + j] + d[j]) mod p`, where `d = RECIPIENT_SALT_OFFSET_24` is derived from SHA-256 of `"Aspis/FaerieGold/recipient-offset/v2/{0,1}"`.

**Faerie Gold uniqueness.** Both salts are deterministic functions of `(nk, s_in)` with zero prover freedom. Uniqueness across spends and deposits holds under `ownerKey` collision resistance, `NullifierHashCR_24`, and `SaltFamilyCR_24` (collision resistance across `cap(S)`, `cap(S) + d`, and `derive_deposit_salt_24`).

**What recipient and passive observer learn.** A passive observer sees `nf = S[0..10]`, `cm_rec`, and `cm_chg`; unlinkability across spends requires a capacity-hiding assumption on `S[14..24]` conditioned on `S[0..10]`. A transfer recipient decrypts `s_rec` from the `ASNE` v2 envelope and computes `s_chg = (s_rec - d) mod p` (`priv3/Checks.lean:recoverChange`, **proved**). The recipient can then evaluate `note_commitment_24(pk_chg, s_chg, v_chg, asset)` offline against the published `cm_chg`. When the sender uses a fresh random change key per spend (as `docs/v2-128/wallet/` currently does), `pk_chg` retains `310` bits of min-entropy and the recipient cannot test values unless `pk_chg` is leaked. When a sender reuses a known address, uses a third-party wallet with static change keys, or later suffers a leak of `pk_chg`, the recipient enumerates `v_chg < 2^30` offline and recovers the exact change value (and therefore the input note value `v_in = v_rec + v_chg + fee`). If the sender's change spending key `sk_chg` is later compromised, the recipient computes `nf_chg = derive_nullifier_24(sk_chg, s_chg)` without ever observing the change ciphertext and links the next spend on-chain.

**AIR, proof size, CU, and prover time.** Unchanged from frozen `V2-PIN-3`: `139` copy links, `16` patterns, `211` active rows (`813` inactive), `8,246` free base cells (`|B| = 220`, `|S| = 744`), `14` stage-2 inactive masks, `65,372`-byte proof, `1,289,359` CU worst case (**measured** on `pool_rol127_wc_max_odd_prefunded`, `+10,640` CU headroom below `1,299,999`, **estimated** analytical ceiling `1,295,420` CU), host prover median `4,775.52` ms withdrawal and `5,011.23` ms transfer on `BUILD_HOST` (**measured** in our three-trial baseline).

**Lean and V1 impact.** Zero Lean re-work in V2 and zero changes to V1. The leak must be documented prominently as a protocol-level privacy limitation on both V2 and V1, and every wallet specification must treat fresh single-use change keys as a security requirement rather than an optional hygiene measure.

---

### Option B: Separate domain-separated permutation outputs (neither salt determines the other)

We first rule out splitting the unused lanes of `S` without an extra permutation. In V2 width `24`, `nf = S[0..10]` exposes `10` rate lanes, leaving only `14` private lanes (`S[10..14]` and `S[14..24]`). Partitioning `14` private lanes into two disjoint salts gives at most `7` M31 limbs (`217` bits) per salt, whose generic birthday collision bound is `p^(7/2) ≈ 2^108.5`, strictly below the `128`-bit target. In V1 width `16`, only `8` capacity lanes remain, giving `4` limbs (`p^2 ≈ 2^62`), which is broken. Two mutually independent full-width salts therefore require at least one additional permutation call.

#### Option B1 (`B1_std`): Two repurposed unused blocks (Blocks `29` and `32`), standard `T[0..10]` slice

**Exact construction.** Keep `S = derive_nullifier_state_24(nk, s_in)` at Block `26` row `427` (`nf = S[0..10]`). Define two fresh domain tags `DOMAIN_CHANGE_SALT = M31(0x4153_0007)` and `DOMAIN_RECIPIENT_SALT = M31(0x4153_0008)`, distinct from all existing domain constants (`0x4153_0001..0x4153_0006` and `0x4153_1005`). Repurpose unused Poseidon2 blocks `29` and `32` as two parallel domain-separated sponge squeezes from `S`:

```text
T_chg = permute24(S + [DOMAIN_CHANGE_SALT, 0^23])      (Block 29, rows 464..479, Always)
T_rec = permute24(S + [DOMAIN_RECIPIENT_SALT, 0^23])   (Block 32, rows 512..527, PrivateTransfer only)
s_chg = T_chg[0..10]
s_rec = T_rec[0..10]
```

On withdrawals, Block `32` stays a dummy zero-input permutation (`pre = 0`, `absorb = 0`) and its three links carry weight `PrivateTransfer`, matching Blocks `27` and `28`. Six copy links replace the four `Q1 A` salt links (preserving `prod_cnt[r] <= 2` and `cons_cnt[r] <= 2` on all `1,024` rows, **proved**):

| Link | Producer | Consumer | Weight |
|---|---|---|---|
| `133` (`ChangeSaltCarry`) | `427` (blk `26` r`11`, pat `0`: `0..24`) | `464` (blk `29` r`0`, pat `0`: `0..24`) | `Always` |
| `134` (`RecipientSaltCarry`) | `427` (blk `26` r`11`, pat `0`: `0..24`) | `512` (blk `32` r`0`, pat `0`: `0..24`) | `PrivateTransfer` |
| `135` (`ChangeSaltHead`) | `475` (blk `29` r`11`, pat `13`: `0..4`) | `492` (blk `30` r`12`, pat `5`: `10..14`) | `Always` |
| `136` (`ChangeSaltTail`) | `475` (blk `29` r`11`, pat `14`: `4..10`) | `508` (blk `31` r`12`, pat `6`: `0..6`) | `Always` |
| `137` (`RecipientSaltHead`) | `523` (blk `32` r`11`, pat `13`: `0..4`) | `444` (blk `27` r`12`, pat `5`: `10..14`) | `PrivateTransfer` |
| `138` (`RecipientSaltTail`) | `523` (blk `32` r`11`, pat `14`: `4..10`) | `460` (blk `28` r`12`, pat `6`: `0..6`) | `PrivateTransfer` |

In `f5w24_terminal.rs::add_schedule_lanes_24`, Block `29` is removed from `fixed` in both variants and Block `32` is removed from `fixed` on `PrivateTransfer`. On absorb row `low[12]`, `b0 = fixed + sel.high[29] + rec_salt_blk` zeroes lanes `0..24`, and subtracting `p_low12.mul(sel.high[29] * DOMAIN_CHANGE_SALT + rec_salt_blk * DOMAIN_RECIPIENT_SALT)` from `packed[6]` slot `0` fixes lane `0` to the respective domain tag with one `Prepared::mul` and zero extra packed lanes. All `RECIPIENT_SALT_OFFSET_24` offset code in `f5w24_copy.rs` is deleted.

**Faerie Gold uniqueness.** Both `s_chg` and `s_rec` are deterministic functions of `(nk, s_in)` with zero prover freedom. Within one spend, `S + [DOM_CHG, 0^23] != S + [DOM_REC, 0^23]` unconditionally, and since `permute24` is a bijection, `T_chg != T_rec`; `s_chg == s_rec` requires a 10-limb output collision (`p^10 ≈ 2^310`, birthday `p^5 ≈ 2^155`). Across distinct spends, distinct accepted nullifiers imply `S_1 != S_2`; colliding `s_chg` or `s_rec` with another spend or with `derive_deposit_salt_24` falls under `SaltFamilyCR_24` for standard rate-output sponge squeezes (strictly more standard than raw capacity-lane collision resistance).

**What recipient and passive observer learn.** A transfer recipient decrypts `s_rec = T_rec[0..10]` and observes `nf = S[0..10]` on-chain. Recovering `s_chg = T_chg[0..10]` requires inverting a 30-round Poseidon2-24 permutation with `14` unknown state lanes (`434` bits of secret state `S[10..24]`) and `14` unknown output lanes `T_rec[10..24]`. Even if the recipient knows `pk_chg` and `v_chg` exactly, the recipient cannot verify a guess against `cm_chg` and cannot compute `nf_chg` if `sk_chg` is later compromised. Symmetrically, an attacker who leaks `s_chg` alone cannot compute `s_rec` or test guesses against `cm_rec`. A passive observer sees `nf`, `cm_chg`, and `cm_rec` separated by a full 30-round Poseidon2-24 permutation rather than sharing raw capacity lanes of the nullifier permutation, reducing passive unlinkability to standard sponge-squeeze PRF indistinguishability.

**AIR, proof size, masking ranks, soundness, CU, and prover time.**
- **AIR layout (**proved**):** `1,024` rows (`0` change), `30` columns (`0` change), `141` copy links (`+2`), `16` patterns (`0..4` and `4..10` replace `14..18` and `18..24`, factoring inside `w0`/`w2`), `215` active rows (`+4`: rows `464, 475, 512, 523`; `|H| = 809`), `8,246` free base cells (`0` change; `|B| = 220`, `|S| = 744`), `N_GL = 32` (`0` change), `N_GPL = 51` (`0` change), `S2_INACTIVE_MASKS = 13` (`-1`), `Selectors24::active` unique masks `6` (`+1`), `PROOF_BYTES = 65,372` (`0` change).
- **Exact `GF(2^31 - 1)` masking ranks (**proved**):** `trace` (`119 × 220`) rank `119`, `helper` (`254 × 809`) rank `209`, `D` (`416 × 744`) rank `319`; no active row intersects the `280` selected `D` positions; row `1023` remains inactive and free. Because `draws = 8,246` is unchanged, single-proof statistical distance at `Q = 2^96` remains `130.999813` bits and the campaign privacy bound at `n = 2^20, Q = 2^96` remains `130.242762` bits (**proved**).
- **Exact soundness degree check (**proved**):** With `141` links (`<= 121` enabled after the `20` mutually exclusive append pairs), comparison degree is `121 × 24 = 2,904 <= 3,192` and pole-plus-numerator degree is `(1 + 2 × 141) + (2 × 121 - 1) = 283 + 241 = 524 <= 532`. Both stay inside the slack proved in [BRIDGE.md](BRIDGE.md), so the certified `469(3,724a)^2` charge and `133.546341`-bit submission bound change by exactly `0` bits.
- **SBF v3 verifier ELF and signed LiteSVM `v2_worst_cu` (**measured** on `BUILD_HOST`):** Verifier ELF compiles to `1,779,960` bytes (`-16,136` bytes vs `V2-PIN-3`, `0` frame overflows, SHA-256 `a51ba5c4...`, `29.45` s, `537,584` KiB RSS, `0` swaps). Both native fixtures prove on attempt `0` (`65,372` bytes, `672/672` mutations rejected, full rank guards `[319, 320, 510, 510]` and `27 × 119`). Across all `11/11` `v2_worst_cu` cases (`1,500,000` trials/case, `82.64` s, `66,312` KiB RSS, `0` swaps), the heaviest path `pool_rol127_wc_max_odd_prefunded` (`1,061` parents, `551` odd siblings) measures **`1,287,195` CU** (**`-2,164` CU** vs `V2-PIN-3`, `+12,804` CU headroom below `1,299,999`). Adding the conservative analytical allowances (`448 × 9.5 = 4,256` CU for unreachable odd siblings, `400` CU Shell-sort, `1,300` CU SHA-256 scan) gives an **estimated** analytical ceiling of **`1,293,151` CU** (`+6,848` CU headroom below `1,299,999`, `+2,269` CU more headroom than `V2-PIN-3`).
- **Host prover time (**measured**):** Single-run `prove_ms` on `BUILD_HOST` was `5,068.79` ms (withdrawal) and `4,996.06` ms (transfer), within run-to-run noise of `V2-PIN-3` (`4,712–5,038` ms); the extra prover work is two width-24 Poseidon2 permutations (`~1.7` µs) and two LogUp link additions (`< 0.01` ms), below `0.001%` of proving time.

#### Option B2 (`B2_oneway`): One repurposed block (Block `29` only), one-way hash of `s_chg`

**Exact construction.** Keep `s_chg = S[14..24]` from Block `26` row `427`. On private transfers only, repurpose Block `29` to hash `s_chg` into `s_rec` without introducing new copy patterns by absorbing `s_chg[4..10]` into lanes `0..6` (pattern `6`) and `s_chg[0..4]` into lanes `10..14` (pattern `5`):

```text
T_rec = permute24([s_chg[4..10], 0^4, s_chg[0..4], DOMAIN_RECIPIENT_SALT, 14, 0^8])   (Block 29, PrivateTransfer)
s_rec = T_rec[10..14] || T_rec[0..6]
```

Links `133–134` stay identical to `V2-PIN-3` (`427 -> 492, 508`), links `135–136` chain `492[10..14] -> 476[10..14]` and `508[0..6] -> 476[0..6]` (`PrivateTransfer`), and links `137–138` copy `475[10..14] -> 444[10..14]` and `475[0..6] -> 460[0..6]` (`PrivateTransfer`), keeping `prod_cnt <= 2` and `cons_cnt <= 2` everywhere (**proved**).

**Faerie Gold uniqueness and privacy.** Both salts remain deterministic functions of `(nk, s_in)` with zero prover freedom. A transfer recipient decrypting `s_rec` cannot compute `s_chg` without inverting a 310-bit Poseidon2-24 permutation, which closes the recipient-side dictionary and spend-linkage attack in [REFEREE-PRIV3.md](REFEREE-PRIV3.md) item 2. However, unlike B1 and D1, `B2_oneway` is asymmetric: anyone who leaks `s_chg` alone (without `sk_0`) can immediately evaluate `T_rec` to compute `s_rec` and test `(pk_rec, v_rec)` against `cm_rec`, and `s_chg` remains a raw capacity slice of the nullifier state `S`.

**AIR, CU, and prover time (**proved** and **measured**).** `141` links, `16` patterns (retaining `w14_4` and `w18_6`), `213` active rows (`+2`: rows `475, 476`; `|H| = 811`), `8,246` free base cells, `N_GL = 32`, `N_GPL = 54` (`+3` over `V2-PIN-3` and `B1`), `S2_INACTIVE_MASKS = 14`, full ranks `(119, 209, 319)` (**proved**), `65,372`-byte proof. On `BUILD_HOST` (**measured**): SBF v3 verifier ELF `1,783,232` bytes (`0` frame overflows, SHA-256 `fa8c48d5...`), both fixtures pass attempt `0` (`672/672` mutations), three-trial interleaved prover median `4,774.90` ms withdrawal (`-0.01%` vs `V2-PIN-3`'s `4,775.52` ms) and `4,770.76` ms transfer (`-4.80%` vs `5,011.23` ms, within noise), and `pool_rol127_wc_max_odd_prefunded` measures **`1,289,307` CU** (`-52` CU vs `V2-PIN-3`; **estimated** analytical ceiling `1,295,216` CU, `+4,783` headroom). Because `B2_oneway` retains `w14_4`/`w18_6`, expands `N_GPL` to `54`, keeps `14` stage-2 masks, and delivers weaker symmetry than `B1` and `D1`, it is strictly dominated by both `B1` and `D1`.

---

### Option C: Derive `s_chg` with the sender's secret nullifier key `nk` mixed in

Before presenting viable Option C constructions, we record a critical trap in the simplest additive form. Setting `s_rec = S[14..24] + d` and `s_chg = (S[14..24] + nk) mod p` **breaks Faerie Gold at zero cost**: a malicious sender chooses their own spent note's nullifier key `nk := d` and sends both the recipient output and the change output to a victim's `pk_victim`. Because `s_chg = S[14..24] + d = s_rec`, both outputs receive identical salts and identical nullifiers in a single spend with zero hash collisions. Setting `s_rec = S[14..24]` and `s_chg = S[14..24] + nk` fails identically at `nk = 0`. Any additive `nk` mask must therefore pass `nk` through a one-way function first.

#### Option C1: Zero-block `cap(B0)` additive mask (works in both V2 and V1)

**Exact construction.** Block `0` row `11` already holds the final 24-lane state `B0 = hash_fields_state_24(DOMAIN_OWNER_KEY, nk)` whose rate `B0[0..10]` is `owner_key` and whose capacity `B0[14..24]` is a secret 310-bit hash of `nk` unknown to any observer or recipient. Set:

```text
s_rec = (S[14..24] + d) mod p
s_chg = (S[14..24] + B0[14..24]) mod p
```

Because a LogUp pattern is linear in the row's columns, a single spare row can enforce the lane-wise sum without adding any AIR residuals. Place `S[14..24]` in columns `0..10` and `B0[14..24]` in columns `10..20` of spare row `1021` (Block `63` row `13`, `B63_FREE[13]: 0 -> 20`), fed by one 10-limb link from row `427` (`prod_cnt[427] = 1`) and one 10-limb link from row `11` (`prod_cnt[11] = 2 <= 2`). Row `1021` then produces `s_chg[0..4]` and `s_chg[4..10]` via two linear-combination patterns `w0_4 + w10_4` and `w4_6 + w14_6`. Because row `427` has only one producer slot left, `427[14..24]` is copied to spare row `912` (Block `57` row `0`, columns `0..10`, `PrivateTransfer`), which produces `s_rec` head and tail with offset `d`.

**Faerie Gold uniqueness and privacy.** Both salts remain deterministic functions of `(nk, s_in)` with zero prover freedom. Making `s_chg == s_rec` in one spend now requires finding `nk` with `B0[14..24] == d` (310-bit preimage resistance in V2, 248-bit in V1). Cross-spend uniqueness requires a non-standard sum-of-capacities assumption (`SumCapSaltFamilyCR_24`: collision resistance of `cap(S(nk, s_in)) + cap(B0(nk))` jointly with `cap(S) + d` and `derive_deposit_salt_24`). A recipient who decrypts `s_rec` recovers `S[14..24]` but cannot compute `s_chg` without knowing `B0[14..24]`. One subtle multi-spend caveat remains: if a sender reuses the same `nk` across two spends `1` and `2` to colluding recipients, the recipients learn `s_chg_1 - s_chg_2 = s_rec_1 - s_rec_2`, so leaking one change salt later exposes the other.

**AIR, ranks, CU, and prover time.** `142` copy links (`+3`), `19` patterns (`+3`, including `14..24` and two sum patterns), `213` active rows (`+2`: rows `1021, 912`; `|H| = 811`), **`8,216` free base cells (`-30`)**, `|B| = 218` (`-2`), `N_GL = 36` (`+4`), `N_GPL = 57` (`+6`), `S2_INACTIVE_MASKS = 14`, `PROOF_BYTES = 65,372`. Exact `GF(2^31 - 1)` elimination certifies full ranks `(119, 209, 319)` (**proved**), soundness copy-check degrees `122 × 24 = 2,928 <= 3,192` and `285 + 243 = 528 <= 532` (**proved**), and single-proof statistical distance `130.999813` bits (**proved**). Because `C1` keeps all `Q1 A` offset evaluations and adds `+3` links, `+3` patterns, `+4` `GL` coordinates, and `+6` `GPL` coordinates (`+12` `F*F` multiplies per evaluation plus `+20` pattern terms), we **estimate** `+7,000` to `+10,000` CU over `V2-PIN-3` (`~1,296,000–1,299,000` CU worst case, pushing the analytical ceiling past `1,300,000` CU). For V2, `C1` is both slower and cryptographically weaker than `B1` and `D1`; `C1`'s sole advantage is fitting inside V1's full 1,024-row trace (Section 6).

#### Option C2: One repurposed block mixing `nk` and `cap(S)` in Block `29`

**Exact construction.** Keep `s_rec = S[14..24]` (no offset `d`) and repurpose Block `29` (`Always`) to mix `nk` (copied from Block `0` absorb row `12[0..10]` into Block `29` absorb row `476[0..10]`, `prod_cnt[12] = 2 <= 2`) with `S[14..24]` (copied from `427[14..24]` into Block `29` initial row `464[14..24]`, `prod_cnt[427] = 1`):

```text
T_chg = permute24([nk[0..10], 0, 0, DOMAIN_CHANGE_SALT, 20, S[14..24]])   (Block 29, Always)
s_chg = T_chg[10..14] || T_chg[0..6]
s_rec = S[14..24]                                                          (relayed from 464[14..24], PrivateTransfer)
```

Row `464` relays `s_rec` (`464[14..18] -> 444[10..14]`, `464[18..24] -> 460[0..6]`, `prod_cnt[464] = 2`), and row `475` outputs `s_chg` via existing patterns `5` and `6`.

**Security, AIR, and CU.** Both salts are deterministic in `(nk, s_in)` with zero prover freedom, and neither salt determines the other (`s_rec` cannot compute `s_chg` without secret `nk`, and `s_chg` cannot recover `s_rec` without inverting `permute24`). However, `s_rec = S[14..24]` remains a raw capacity slice of the nullifier state `S`. The layout uses `141` links, `17` patterns (`+1` for `14..24`), `214` active rows (`|H| = 810`), `8,246` free base cells, `N_GL = 33` (`+1`), `N_GPL = 55` (`+4`), `S2_INACTIVE_MASKS = 14`, and full ranks `(119, 209, 319)` (**proved**). Because `C2` retains patterns `13` and `14`, adds pattern `16` (`14..24`), and increases `N_GPL` from `51` to `55` (adding `+4` `GPL` contractions over `B1` while deleting offsets), we **estimate** `+1,600` to `+3,100` CU over `V2-PIN-3` (`~1,291,000–1,292,500` CU worst case; analytical ceiling `~1,297,000–1,298,500` CU). Compared with `B1` and `D1`, `C2` uses more CU (`+4,000` to `+6,500` CU worse than `D1`), keeps more patterns (`17` vs `14`), and still leaves `s_rec` on the raw capacity of `S`.

---

### Option D: Cheaper constructions and ruled-out zero-permutation shortcuts

#### Option D1 (`B1_packed`): Two repurposed blocks with pattern-reusing lane extraction (cheapest overall)

**Exact construction.** Option `D1` uses the exact same two repurposed Poseidon2-24 blocks (`29` and `32`), the exact same domain constants (`DOMAIN_CHANGE_SALT = M31(0x4153_0007)` and `DOMAIN_RECIPIENT_SALT = M31(0x4153_0008)`), and the exact same terminal equations as Option `B1`, with one lane-indexing change: instead of slicing `T[0..10]`, both salts read the ten rate lanes matching the two note-absorption patterns that already exist in `V2-PIN-2`:

```text
s_chg = T_chg[10..14] || T_chg[0..6]    (Pattern 5: 10..14 -> 492[10..14]; Pattern 6: 0..6 -> 508[0..6])
s_rec = T_rec[10..14] || T_rec[0..6]    (Pattern 5: 10..14 -> 444[10..14]; Pattern 6: 0..6 -> 460[0..6])
```

**Why this is cheaper than frozen `V2-PIN-3`.** Reusing existing Patterns `5` and `6` deletes Patterns `13` (`w14_4`) and `14` (`w18_6`) from `pattern_values_24` (reducing `COPY_PATTERNS_24_COUNT` from `16` to `14`), deletes all `RECIPIENT_SALT_OFFSET_24` arithmetic (`recipient_salt_offsets_from_powers` and the four offset-by-selector multiplies), keeps `N_GL = 32` and `N_GPL = 51` unchanged, and reduces `S2_INACTIVE_MASKS` from `14` to `13` unique masks.

**Security, ranks, CU, and prover time (**proved** and **measured**).** Cryptographic properties are identical to `B1_std`: zero prover freedom, mutual independence between `s_rec` and `s_chg`, full 30-round Poseidon2-24 separation from `nf`, standard sponge-squeeze `SaltFamilyCR_24`, unchanged `8,246` free base cells, unchanged `130.242762`-bit campaign privacy bound, unchanged `133.546341`-bit soundness bound, and full `GF(2^31 - 1)` ranks `(119, 209, 319)` (**proved**). On `BUILD_HOST` (**measured**):

- Verifier SBF v3 ELF: `1,776,592` bytes (`-19,504` bytes vs `V2-PIN-3`, `0` frame overflows, SHA-256 `8209b723...`, `24.75` s, `537,116` KiB RSS, `0` swaps).
- Native fixtures: both withdrawal (`4,777.76` ms) and transfer (`4,702.33` ms) pass on attempt `0` (`65,372` bytes, `672/672` mutations rejected, full rank guards `[319, 320, 510, 510]` and `27 × 119`).
- Signed LiteSVM `v2_worst_cu` (`11/11` cases, `1,500,000` trials/case, `72.22` s, `66,304` KiB RSS, `0` swaps):
  - `adapter_spl5_wc_max_odd`: `1,214,612` CU (`-3,229` CU vs `V2-PIN-3`'s `1,217,841`).
  - `pool_spl5_wc_max_odd_prefunded`: `1,284,671` CU (`-3,229` CU vs `V2-PIN-3`'s `1,287,900`).
  - `pool_gen0_wc_max_odd_prefunded`: `1,285,596` CU (`-3,369` CU vs `V2-PIN-3`'s `1,288,965`).
  - **`pool_rol127_wc_max_odd_prefunded` (heaviest path, `1,061` parents, `545` odd siblings): `1,285,755` CU (`-3,604` CU vs `V2-PIN-3`'s `1,289,359`, leaving `+14,244` CU headroom below `1,299,999`)**.
- **Estimated** analytical worst-case ceiling: `1,285,755 + 4,313 (454 × 9.5) + 400 + 1,300 =` **`1,291,768` CU** (`+8,231` CU headroom below `1,299,999`, nearly double `V2-PIN-3`'s `+4,579` CU analytical headroom).

#### Ruled-out zero-permutation lane-reuse shortcuts

Every attempt to extract a second independent salt from lanes of already-active Poseidon2 blocks without adding a permutation or helper row fails a concrete security requirement (**proved**):

1. **Splitting the `14` private lanes `S[10..24]` of Block `26`:** At most `7` limbs per salt (`p^(7/2) ≈ 2^108.5` birthday bound), violating the `128`-bit target.
2. **Reusing Block `25` row `411` (`S_mid`, the intermediate state after Permutation `0` of the nullifier sponge):** Under the current input order `nk || s_in`, Block `25` absorbs only `s_in[0..4]` (`4` limbs), so two notes under the same `nk` collide in `S_mid` at birthday cost `p^2 ≈ 2^62`. Reversing the input order to `s_in || nk` puts only `nk[0..4]` (`4` limbs) into Block `25`, leaving only `p^4 ≈ 2^124 < 2^128` secret entropy when `s_in` is a public deposit salt. In V1 (rate `8`), Block `25` absorbs only `nk` and does not depend on `s_in` at all.
3. **Reusing Block `2` row `43` (`cap(input_cm_state)`):** Whoever sent the input note knows `(pk_in, s_in, v_in, asset)` and can recompute the entire Block `2` state; for a deposited input note, all four inputs are public on-chain in `AS2D`, making `cap(input_cm_state)` public to every passive observer.
4. **Reusing Block `31` row `507` (`s_rec = cap(chg_cm_state)`):** First, `chg_cm_state` depends on prover-chosen `(pk_chg, v_chg)`, violating zero prover freedom. Second, and fatally, the recipient learns `s_rec = C[14..24]` (`10` lanes) and observes `cm_chg = C[0..10]` (`10` lanes) on-chain, exposing `20` of the `24` output lanes of `C`. Guessing the `4` remaining lanes `C[10..14]` (`p^4 ≈ 2^124 < 2^128`) lets the recipient run `permute24^-1(C)` and recover `v_chg`. In V1 (width `16`), `cm_chg = C[0..8]` and `s_rec = C[8..16]` expose all `16` of `16` lanes, allowing instant single-call inversion.
5. **Reusing Block `0` row `11` (`cap(B0)`) directly:** Depends only on `nk` and not on `s_in`, so two spends of the same `nk` get identical salts (immediate Faerie Gold).
6. **Reusing Merkle path or output-pair blocks (`4..24`, `33..56`):** All inputs are public tree nodes or commitments.

## 5. Lean invalidation and re-work assessment (`V2-PIN-3` status)

As of 21 December 2026, only three Lean packages target `V2-PIN-3`; the largest refinement campaigns (verifier acceptance refinement, prover refinement, and Pool funds-preservation refinement) still target `V2-PIN-2` and have not yet been ported to `V2-PIN-3`. Changing the salt derivation **now**, before those PIN-3 refinement campaigns begin, minimises total Lean cost.

| Lean package / artefact | Current pin | Impact of **B1** or **D1** (and **B2**, **C2**) | Additional impact of **C1** |
|---|---|---|---|
| **Pool (`AspisV2Pool/Funs.lean`, `d9243c1d`, `FUNDS4.md`)** | `V2-PIN-3` extracted; `FUNDS4` on `V2-PIN-2` | **Unchanged logic.** `AS2D` v2 deposit-salt derivation does not change. Optional D1-style version/binding bump only if isolating against a live `V2-PIN-3` state. | Same (unchanged Pool logic). |
| **Verifier & prover extractions (`AspisV2`, `AspisV2Prover`)** | `V2-PIN-3` (`fe9969cc`, `54792cd6`); refinements on `V2-PIN-2` | **Re-extract** `AspisV2` and `AspisV2Prover` (~`15` min on `BUILD_HOST`) and cut `V2-PIN-4`. No PIN-3 verifier or prover refinement proof exists to invalidate; `D1` makes the upcoming verifier refinement simpler (`14` patterns, zero offset logic). | Same re-extraction, plus more complex verifier refinement (`19` patterns, sum patterns, offsets retained). |
| **Masking rank certificates (`PIN3-RANK.md`, `lean436/Pin3/`, `205` modules)** | `V2-PIN-3` (refereed) | **Partial redo only.** Because `draws = 8,246`, `|B| = 220`, and `|S| = 744` are unchanged, the `trace` (`119 × 220`), `front` (`91`), and `spare D` (`416 × 744`) certificates, `Upper.lean`, and `Campaign.lean` stay valid unchanged. Regenerate only `Layout.lean` and the single `helper` certificate (`254 × 809` for B1/D1; ~`5–8` min). | **Full rank redo:** `draws` drops `8,246 -> 8,216` and `|B|` drops `220 -> 218`, invalidating `trace`, `helper`, `Campaign.lean`, and `rolling 8246 -> 8216`. |
| **Spend extraction bridge (`BRIDGE.md`, `model/Bridge/`, `30` targets)** | `V2-PIN-3` (refereed) | **Small redo (`~30` modules).** Update `SpendRelation.lean` (`changeSalt`, `recipientSalt`), `Air.lean` (`141` links, Blocks `29/32` domain absorb), `Terminal.lean`, `Copy.lean` (simpler: zero offsets), `Schedule.lean` (existing `3,192` and `532` limits still hold with zero bound change), `Capacity.lean` -> squeeze lemma, `Spend.lean`, `Pin3Witness.lean`, `Fixture.lean`, and `NonVacuity.lean`. | Same `~30` modules, plus linear-sum pattern semantics in `Copy.lean` and helper-row wiring. |
| **Campaign privacy conjunct (`PRIV3.md`, `priv3/`, `319` staged modules)** | `V2-PIN-3` (refereed) | **Relink only (`~28` min clean rebuild).** Because `draws = 8,246`, `rolling 8246`, and `pin3PrivacyBound` are unchanged, `Counter.lean`, `RunningPrivacy.lean`, `CampaignView.lean`, `Adaptivity.lean`, and `Bounds.lean` need zero mathematical edits. Update `priv3/Payment.lean` (215-row mask), `priv3/Links.lean`, and `priv3/Checks.lean` (remove `recoverChange`), then recompile. | **Formula and counter redo:** change `rolling 8246` to `rolling 8216`, recompute `pin3PrivacyBound` enclosures in `model/Bounds.lean`, and rebuild all `319` modules. |
| **Exact-field STARK soundness (`PROOF128.md`, `P4..P13`)** | `V2-PIN-2` / `V2-PIN-3` | **Preserved unchanged.** Degree (`27`), `THETA_LANES_W24` (`33`), `COLS` (`30`), `N` (`2^21`), `q` (`21`), and `133.546341` bits are unchanged. | Same (preserved unchanged). |
| **V2 wallet & relayer (`WALLET-PIN3.md`, `docs/v2-128/wallet/`)** | `V2-PIN-3` | **Small update.** Update `output_salts_from_state_24` in `poseidon24.rs` (inherited automatically by `note_format_v2.rs`), rebuild WASM and `relayer_v2`, and re-run the four wallet suites (~`6` min). No wire-format change to `ASNE` v2, `ASC8` v2, or `AS2D` v2. | Same small wallet update (`derive_output_salts_24` signature unchanged). |

## 6. Same change for V1 (width-16, 1,024-row trace)

V1 (`codex/fg-integrate-20261211`, width `16`, rate `8`, `55,815`-byte proof) has **zero** unused Poseidon2 blocks inside its `1,024`-row trace because every 18-limb `note_commitment` occupies three full blocks (`FAERIE-GOLD-FIX.md` §1.3). Consequently, the V2 and V1 option landscapes diverge sharply:

- **Options B1, D1, B2, and C2 in V1:** Each requires at least one new Poseidon2-16 permutation block, pushing the trace from `64` blocks (`1,024` rows) to `65–66` blocks (`2,048` rows). Doubling the trace to `2,048` rows forces a new FRI layer, larger proof size, roughly `2×` proving time, a new HVZK mask analysis, and invalidation of every row-indexed module in V1's ~`10,000`-module Lean cone (already rejected in `FAERIE-GOLD-FIX.md` §2.8).
- **Option C1 (`s_chg = cap(S) + cap(B0)`, `s_rec = cap(S) + d`) in V1:** Fits inside V1's existing `1,024`-row trace with zero new Poseidon2 blocks and unchanged `55,815`-byte proof size. Block `0` row `11` holds `cap(B0) = B0[8..16]` (`prod_cnt[11] = 1 -> 2 <= 2`), and Block `26` row `427` holds `cap(S) = S[8..16]`. Placing `cap(S)` in columns `0..8` and `cap(B0)` in columns `8..16` of free row `1021` (Block `63` row `13`, `16` columns exact) and relaying `cap(S)` through free row `912` (Block `57` row `0`, columns `0..8`, `PrivateTransfer`) adds `+3` copy links (`142 -> 145`), `+2` active rows (`218 -> 220`), `-24` free mask cells (`3,769 -> 3,745`, a `0.64%` reduction), and zero AIR residuals (using linear-sum patterns `pat(0..6) + pat(8..14)` and `pat(6..8) + pat(14..16)`). V1 has roughly `130,000` CU of margin, so the `+3`-link CU increase stays well inside budget. The main cost in V1 is re-running the V1 HVZK rank probe at `3,745` cells and re-proving the schedule-dependent V1 Lean cone.
- **Option A in V1:** Keep `Q1 A` and document the leak alongside V1's existing fresh-change-key wallet rule (`crates/aspis-wallet/src/notes.rs:134-145`).

## 7. Recommendation

**For Aspis V2: adopt Option D1 (`B1_packed`)**, using parallel two-block domain-separated sponge squeezes in unused Blocks `29` and `32` with pattern-reusing lane extraction `T[10..14] || T[0..6]`, and cut `V2-PIN-4` before starting the PIN-3 verifier, prover, and Pool Lean refinement campaigns.

Four measured and proved reasons support this choice:

1. **Closes the leak symmetrically and strengthens passive privacy.** Neither `s_rec` nor `s_chg` reveals the other, closing both recipient-side change-commitment dictionary attacks and forward spend linkage even when a sender reuses a change address or later leaks a change key. Both salts are separated from the public nullifier `nf` by a full 30-round Poseidon2-24 permutation under standard sponge-squeeze collision resistance, with zero prover freedom.
2. **Cheaper on-chain than frozen `V2-PIN-3`.** Measured worst-case `ASQ2` CU drops by **`3,604` CU** (`1,285,755` vs `1,289,359` CU), raising measured headroom below `1,299,999` CU to **`+14,244` CU** and raising estimated analytical worst-case headroom from `+4,579` CU to **`+8,231` CU**. The verifier SBF v3 ELF shrinks by `19,504` bytes (`0` frame overflows), and host prover time is unchanged within measurement noise.
3. **Minimal Lean re-work now, and simpler refinement ahead.** Free base cells (`8,246`), `|B|` (`220`), `|S|` (`744`), the `130.242762`-bit campaign privacy formula, the `133.546341`-bit soundness bound, and the entire `AspisV2Pool` program are unchanged. Only `Layout.lean`, one `helper` minor (`254 × 809`), `~30` `model/Bridge/` files, and a `Priv3` relink need updating, while dropping two copy patterns (`16 -> 14`) and all constant-offset code simplifies the not-yet-started `AspisV2/Funs.lean` verifier refinement.
4. **Clean fallback if standard digest slicing is preferred.** If the owner prefers standard `T[0..10]` digest indexing over `T[10..14] || T[0..6]`, **Option B1 (`B1_std`)** keeps identical security and Lean cost while still beating frozen `V2-PIN-3` by **`2,164` CU** (`1,287,195` CU measured, `+6,848` CU estimated analytical headroom).

**For Aspis V1:** if V1 is being retired in favour of V2, keep **Option A** and document the leak (requiring fresh single-use change keys). If V1 remains a maintained production target and must close the recipient-side leak without a 2,048-row rewrite, adopt **Option C1** (`cap(S) + cap(B0)`), subject to a V1 HVZK rank probe at `3,745` free cells.

## Where this comes from

Evaluated on branch `v2-128-saltopts` from frozen `V2-PIN-3` ([V2-PIN-3.md](V2-PIN-3.md), [FAERIE-V2.md](FAERIE-V2.md), [REFEREE-PRIV3.md](REFEREE-PRIV3.md), [PIN3-RANK.md](PIN3-RANK.md), [BRIDGE.md](BRIDGE.md), [PRIV3.md](PRIV3.md), [WALLET-PIN3.md](WALLET-PIN3.md), base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`) and V1 Faerie Gold (`codex/faerie-design-20261209:docs/design/FAERIE-GOLD-FIX.md`, `codex/fg-integrate-20261211:crates/aspis-statement/src/pool_v1/pair_forest_hiding.rs`). Exact `GF(2^31 - 1)` masking ranks and layout invariants were checked in Python and compiled Rust; SBF v3 verifier ELFs, 672-mutation native fixtures, host prover timings, and 1,500,000-trial signed LiteSVM `v2_worst_cu` runs for `B1_std`, `B1_packed` (`D1`), and `B2_oneway` were measured on `BUILD_HOST` inside `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scopes (`-j3`, release builds, zero swaps) in an isolated scratch overlay copy that was removed after recording results.
