# Merkle tree arity and sumcheck coefficient trim for Aspis V2

Switching the three 2²⁴-leaf SHA-256 commitment trees of the hardened quintic verifier ([HARDEN.md](HARDEN.md)) from 8-ary to 4-ary and trimming one redundant coefficient from each semantic and opening-fold sumcheck round cuts the staged proof from **98,146 bytes** to **73,458 bytes** (−24,688 bytes, or −25.15%) at a peak signed cost of **1,164,782 CU** (measured on the fee-37 SPL withdrawal), leaving **135,218 CU** below the 1,300,000-CU single-transaction budget. Switching further to binary trees with the same coefficient trim cuts the proof to **57,842 bytes** (−40,304 bytes, or −41.07%) at a peak signed cost of **1,241,977 CU** (measured), leaving **58,023 CU** below 1,300,000 CU. Every variant retains all hardened security parameters (`COLS = 30`, native quintic field F = M[X]/(X⁵ − X − 6) with p = 2³¹ − 1, width-24 Plonky3 Poseidon2, dual independent copy checks, three out-of-domain draws in F \ M, 17 distinct queries, 32-byte SHA-256 digests, 32-byte leaf salts, and full release-parity adapter and pool checks), compiles with **34** SBF v3 verifier frame diagnostics (zero in the width-24 verifier or Merkle routines), passes all **8/8** strict signed LiteSVM payments under 1,299,999 CU in one transaction, passes all **48/48** signed LiteSVM negative and root-history rollover tests, and rejects **544/544** native mutations on both fee-37 fixtures.

Target not yet established. Reducing proof length preserves every existing local soundness and hiding screen while overall classical security above 128 bits without grinding still requires closing adaptive pre-OOD list binding, a V2 joint candidate-list theorem for `C1`, an effective V2 extractor with concrete running time and abort budget, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive zero-knowledge simulation beyond fixed-challenge rank guards, and an assessment of SHA-256 tree collision resistance above 2¹²⁸.

Every figure below is labelled as measured, proved, or estimated.

## 1. Summary of measured variants

All five rows share the same pool program (`aspis_pool.so`, 28 frame diagnostics, SHA-256 `a0f5175f7b1b...`), the same 17-query hardened quintic statement, and the same strict 1,299,999-CU signed LiteSVM harness with signature verification enabled ([arity.csv](arity.csv), measured). SHA-256 call counts and total hashed bytes were measured directly by wrapping the host verifier in `CountingDigest` on the fee-37 withdrawal fixture; the bracketed worst-case SHA-256 call counts are proved exact maxima over all 17-query sets.

| Variant | Tree arity (levels) | Sumcheck rounds | Proof bytes (measured) | Delta vs `F5H`, bytes | Peak CU (measured, SPL w/d fee 37) | Headroom below 1,300,000 CU (measured) | SHA-256 calls: fixture (measured) / worst case (proved) | Total hashed bytes on fixture (measured) | Strict 8/8 / Neg 48/48 / Frames |
|---|---|---|---:|---:|---:|---:|---:|---:|---|
| `F5H` (baseline) | 8-ary (8) | untrimmed (28 / 7) | 98,146 | 0 | 1,148,676 | 151,324 | 505 / 512 | 115,399 | 8/8 / 48/48 / 34 |
| `F5H-A4` | 4-ary (12) | untrimmed (28 / 7) | 73,698 | −24,448 | 1,166,858 | 133,142 | 677 / 692 | 96,930 | 8/8 / 48/48 / 34 |
| `F5H-A4T` | 4-ary (12) | trimmed (27 / 6) | **73,458** | **−24,688** | **1,164,782** | **135,218** | **674 / 692** | **96,305** | **8/8 / 48/48 / 34** |
| `F5H-A2` | 2-ary (24) | untrimmed (28 / 7) | 58,082 | −40,064 | 1,242,169 | 57,831 | 1,195 / 1,216 | 99,694 | 8/8 / 48/48 / 34 |
| `F5H-A2T` | 2-ary (24) | trimmed (27 / 6) | **57,842** | **−40,304** | **1,241,977** | **58,023** | **1,192 / 1,216** | **99,261** | **8/8 / 48/48 / 34** |

In every variant, transcript hashing takes exactly 135 SHA-256 calls and leaf hashing across the three trees takes exactly 51 SHA-256 calls (measured). The remaining SHA-256 calls are internal Merkle parent evaluations, which rise from 319 in `F5H` (worst case 326) to 488–491 in 4-ary (worst case 506) and 1,006–1,009 in binary (worst case 1,030). Moving from 8-ary to 4-ary raises the parent call count by a factor of 1.54 while halving the parent payload from 258 bytes to 130 bytes, which cuts total hashed bytes from 115,399 to 96,930 and adds only +18,182 CU on the peak withdrawal (+16,106 CU once combined with sumcheck trimming). Moving from 4-ary to binary doubles the parent call count again while halving the parent payload from 130 bytes to 66 bytes, adding +77,195 CU above `F5H-A4T` (+93,301 CU above `F5H`).

## 2. Merkle tree arity, slot capacities, and domain separation

Each of the three committed trees (`C1`, `C2`, and the padded `folded` tree) spans 2²⁴ leaves. For a uniform tree of arity a = 2ᵇ and height L = 24 / b with q occupied leaves lying inside an active subtree of size 2ᵈ (where d = 24 for `C1` and `C2`, and d = 22 for `folded` because folded query indices satisfy ⌊u / 4⌋ < 2²²), write nₖ for the number of occupied nodes at level k from the leaves. At level k, the verifier hashes nₖ₊₁ occupied parents and reads a · nₖ₊₁ − nₖ missing sibling digests. Summing from k = 0 to L − 1 with n₀ = q and n_L = 1 gives the exact sibling count

    S = a − q + (a − 1) · Σ_{k=1}^{L−1} nₖ.

At level k, all occupied indices lie in [0, 2^{max(0, d − bk)}), so nₖ ≤ min(q, 2^{max(0, d − bk)}) (proved). Placing q = 17 leaves in bit-reversed positions 0, …, 16 inside [0, 2ᵈ) attains this upper bound at every level simultaneously, and for every a ≥ 2 the resulting maximum is strictly increasing in q for 1 ≤ q ≤ 17, so folded-index collisions (q < 17) always require fewer siblings than q = 17 (proved). Evaluating this formula gives exact fixed-slot capacities `SLOT_NODES` (proved and checked programmatically in `arity_fixture.rs`):

- **8-ary (`F5H`, a = 8, L = 8):** `C1` and `C2` have Σ nₖ = 6·17 + 8 = 110, giving 8 − 17 + 7·110 = **761** siblings (111 parents at worst); `folded` has Σ nₖ = 5·17 + 16 + 2 = 103, giving **712** siblings (104 parents at worst). Total across three trees: 2,234 siblings = **71,488 bytes** (326 parents at worst).
- **4-ary (`F5H-A4` / `F5H-A4T`, a = 4, L = 12):** `C1` and `C2` have Σ nₖ = 9·17 + 16 + 4 = 173, giving 4 − 17 + 3·173 = **506** siblings (174 parents at worst); `folded` has Σ nₖ = 8·17 + 16 + 4 + 1 = 157, giving **458** siblings (158 parents at worst). Total across three trees: 1,470 siblings = **47,040 bytes** (−24,448 bytes vs 8-ary; 506 parents at worst).
- **Binary (`F5H-A2` / `F5H-A2T`, a = 2, L = 24):** `C1` and `C2` have Σ nₖ = 19·17 + 16 + 8 + 4 + 2 = 353, giving 2 − 17 + 353 = **338** siblings (354 parents at worst); `folded` has Σ nₖ = 17·17 + 16 + 8 + 4 + 2 + 1 + 1 = 321, giving **306** siblings (322 parents at worst). Total across three trees: 982 siblings = **31,424 bytes** (−40,064 bytes vs 8-ary; 1,030 parents at worst).

### Domain separation and strict multiproof validation

All three arities follow the same prefix domain separation discipline as the 8-ary `F5H` implementation:

- **Leaves:** `SHA256([0x10, tree_tag] || leaf_value || salt32)` (`C1_TAG` for `C1`, `C2_TAG` for `C2`, `0x72` for `folded`), starting with byte `0x10` and spanning 546, 194, and 114 bytes.
- **Internal parents:** `SHA256([0x52, arity] || child_0 || ... || child_{arity-1})`, starting with byte `0x52` followed by the arity byte (`8`, `4`, or `2`). A 4-ary parent hashes 130 bytes (2-byte prefix plus 128 bytes of children) in one SHA-256 call, and a binary parent hashes 66 bytes (2-byte prefix plus 64 bytes of children) in one SHA-256 call. Keeping `[0x52, 2]` rather than a raw 64-byte concatenation keeps every parent hash explicitly prefix-disjoint from leaf hashes and from all transcript records while remaining inside two 64-byte SHA-256 compression blocks (both 64-byte and 66-byte inputs require two SHA-256 blocks after standard 9-byte padding).

In `f5w24_one_tx.rs`, `verify_parents_f5` implements zero-copy multi-slice `sol_sha256` via `hash.digest_into` (as in [rest_opt3_merkle.py](rest_opt3_merkle.py)), eliminating any stack copy buffer per parent. For 4-ary parents with a single occupied child at slot 0, 1, 2, or 3, the verifier passes 3 or 4 slice descriptors referencing the contiguous 96-byte sibling window and the occupied child; for multi-child parents, it collects at most 5 slice descriptors into `[&[u8]; 6]`. For binary parents, both the two-child path (`[&prefix2, &val[i], &val[i+1]]`) and the one-child path (`[&prefix2, &val[i], sib]` or `[&prefix2, sib, &val[i]]`) pass 3 slice descriptors directly.

Every structural check from the 8-ary verifier is preserved and tightened: `merged_tree_f5` sorts query indices ascending and rejects unequal leaf digests for duplicate folded indices; `verify_parents_f5` checks `1 ≤ n ≤ 17`, strict ascending order `ix[k−1] < ix[k]`, domain bound `ix[n−1] < 2²⁴`, exact slot consumption in canonical ascending level-by-level order, final root equality `n == 1 && ix[0] == 0 && val[0] == *root`, and rejects any nonzero trailing byte in the unused suffix `nodes[at..]` of every fixed-size slot.

## 3. Sumcheck coefficient trim and exact soundness preservation

We audited every round message in `F5H` to identify every coefficient uniquely determined by an already-verified running claim:

1. **Ten semantic sumcheck rounds (rows 17 to 26, degree 27):** Each round previously transmitted all 28 coefficients (c₀, c₁, …, c₂₇) ∈ F²⁸ (560 bytes per round) and checked 2c₀ + c₁ + Σ_{j=2}^{27} cⱼ = S_r against the running claim S_r. In [arity_trim.py](arity_trim.py), the prover omits the linear coefficient c₁ and transmits the 27 coefficients (c₀, c₂, …, c₂₇) ∈ F²⁷ (540 bytes per round, saving **200 bytes** across ten rounds). In `wide_round_f5`, the verifier checks canonicality `< p` on all 135 M31 limbs, reconstructs c₁ = S_r − 2c₀ − Σ_{j=2}^{27} cⱼ in F (with no division by 2), and evaluates the resulting degree-27 polynomial at α_r by Horner's rule.
2. **Two opening fold relation rounds (`round0` and `round1`, degree 6):** Each fold round previously transmitted all 7 coefficients (c₀, …, c₆) ∈ F⁷ (140 bytes per round) and checked c₀ + c₄ = (1/4) · S against the fold claim S (since summing a degree-6 polynomial over the four fourth roots of unity cancels every monomial except k = 0 and k = 4, leaving 4(c₀ + c₄) = S). In [arity_trim.py](arity_trim.py), the prover omits c₄ and transmits (c₀, c₁, c₂, c₃, c₅, c₆) ∈ F⁶ (120 bytes per round, saving **40 bytes** across the two fold rounds). In `finish_relation_round_f5`, the verifier reconstructs c₄ = S · 4⁻¹ − c₀ from the already-validated canonical limbs and evaluates the degree-6 polynomial at α₀ or α₁ by Horner's rule.
3. **Final six quadratic sumcheck rounds (`certificate`):** `final_rounds_f5` already omits c₁ and sends only (c₀, c₂) per round (240 bytes total), reconstructing c₁ = S − 2c₀ − c₂; no further coefficient can be removed from a degree-2 polynomial with one linear constraint.

Together, the semantic and opening-fold trims save **240 bytes** per proof and slightly reduce verification cost (−2,076 CU on the 4-ary peak withdrawal, from 1,166,858 to 1,164,782 CU, measured) because the verifier decodes 12 fewer F elements and hashes 240 fewer bytes.

**Proof of exact soundness and hiding preservation (proved).** Let T_{<r} denote the transcript prefix prior to round r (for semantic round r = 0, `mask_sum` was absorbed in row 16; for semantic round r ≥ 1, S_r = g_{r−1}(α_{r−1}) is determined by T_{<r}; for `round0`, the batched claim S is determined by `state3`, `y2`, and `inactive` absorbed through row 31 before row 32; for `round1`, the fold claim S₀ = P₀(α₀) is determined by `round0` absorbed in row 32 before row 33). Because S_r is a deterministic function of T_{<r}, the reconstruction map

    Φ_{S_r}(c₀, c₂, …, c₂₇) = (c₀, S_r − 2c₀ − Σ_{j=2}^{27} cⱼ, c₂, …, c₂₇)

is a bijection from F²⁷ onto the exact set of accepting untrimmed semantic round messages {(c₀, …, c₂₇) ∈ F²⁸ : g(0) + g(1) = S_r}. For each opening fold round with prior claim S, the map

    Ψ_S(c₀, c₁, c₂, c₃, c₅, c₆) = (c₀, c₁, c₂, c₃, S · 4⁻¹ − c₀, c₅, c₆)

is a bijection from F⁶ onto the exact set of accepting untrimmed fold round messages {(c₀, …, c₆) ∈ F⁷ : c₀ + c₄ = S · 4⁻¹}. Under the random-oracle model, the verifier hashes the state committing to T_{<r} together with the trimmed message, so every accepting trimmed transcript corresponds bijectively to an accepting untrimmed transcript with the same polynomial g_r (or P₀, P₁), the same running claims, and the same fresh random-oracle challenge distribution conditioned on the polynomial. Neither the polynomial degree, nor the Schwartz–Zippel root probability (at most 27 / p⁵ per semantic round and 6 / p⁵ per fold round), nor the extractor's transcript-rewinding structure changes by any factor. For zero-knowledge, the omitted coefficient is a deterministic F-linear function of the prior claim and the remaining transmitted coefficients, so the linear observation map on the mask and copy columns has identical rank (`round_ranks = [271, 1, 271]`, joint `(H1, H2, D)` F-ranks `[336, 337, 337]`, and 27 × 103 M31 `trace_guard_w24` ranks, verified on every fixture).

## 4. Leaf-salt length audit

Every committed leaf in `C1`, `C2`, and `folded` currently hashes a **32-byte (256-bit) salt** (`STATE_ONLY_PRIVATE_LEAF_SALT_BYTES = 32` in `crates/aspis-core/src/state_only_private_merkle.rs`), derived per attempt from `StateOnlyAttemptSecrets` via `salt_seed = reserved.derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7d, 0)` and `salt[u] = SHA256(SHA256("UNPROVED:V2:F5W24:LEAF-SALTS" || salt_seed || ctx_bytes || [tag]) || u_le32)`. Across 17 queries and three trees, disclosed salts occupy 3 × 17 × 32 = **1,632 bytes** per proof (2.22% of `F5H-A4T` and 2.82% of `F5H-A2T`). Their purpose is to hide the 2²⁴ − 17 unopened leaves per tree behind fresh high-entropy random-oracle inputs so that an adversary cannot test candidate unopened codeword fibres against the published Merkle roots or sibling digests.

We leave the leaf salt length **unchanged at 32 bytes**. Neither [HARDEN.md](HARDEN.md) nor any of the masking notes (`MASKS.md`, `WIDE-MASK.md`, `MASK-FIVE.md`) establishes that 16-byte salts retain a 128-bit hiding bound. Each single V2 proof commits M = 3 · 2²⁴ ≈ 2^{25.58} salted leaves, so shortening salts to 16 bytes (128 bits) would reduce the multi-target salt-guessing work over a single proof to roughly 2¹²⁸ / M ≈ 2^{102.42} random-oracle queries (below 128 bits even before summing across multiple proofs, and with birthday salt collisions around 2⁶⁴ leaves) while saving only 816 bytes. Keeping 32-byte salts holds the single-proof multi-target salt-guessing advantage below M · Q / 2²⁵⁶ ≈ Q / 2^{230.42} and keeps birthday collisions at 2¹²⁸ leaves.

## 5. Native verification, SBF v3 builds, eight-payment matrices, and negative tests

All host and SBF jobs ran in release mode on `BUILD_USER@BUILD_HOST` in sibling workspace `arity-20261213` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j1`, `CARGO_TARGET_SBPFV3_SOLANA_SOLANA_RUSTFLAGS="-C link-arg=--threads=1"`, zero swap, and one heavy process at a time ([host-receipt.txt](arity-evidence/host-receipt.txt)).

1. **Native verification, capacity tests, and 544-mutation suite (`arity_fixture`, measured).** On all four new variants (`F5H-A4`, `F5H-A4T`, `F5H-A2`, `F5H-A2T`), `check_merkle_structure_and_capacity` verified exact capacity attainment on bit-reversed 17-query sets (`[506, 506, 458]` for 4-ary; `[338, 338, 306]` for binary) and rejected swapped leaf order, duplicate indices, out-of-domain indices (`≥ 2²⁴`), empty index sets, truncated sibling slots, swapped adjacent siblings, and nonzero trailing bytes on clustered multi-child trees. Both fee-37 proofs (withdrawal and transfer) verified on attempt 0 with round ranks `[271, 1, 271]`, joint `(H1, H2, D)` F-ranks `[336, 337, 337]`, 27 × 103 M31 `trace_guard_w24` ranks, nonzero higher F-coordinates on all `(30, 30, 30)/30` OOD endpoints, and **544/544 mutations rejected** per proof (extending `f5h_fixture.rs` with 60 semantic-round mutations covering `c₀`, the next transmitted coefficient, and `c₂₇`; 24 `round0`/`round1` mutations testing omitted `c₄` reconstruction; 12 final-certificate mutations; first/last used sibling flips, adjacent sibling swaps, and nonzero trailing-byte injections across all three Merkle trees; and non-canonical `≥ p` injections in semantic and fold rounds). Peak RSS was 3.78 GiB for 4-ary and 4.78 GiB for binary, with zero swaps.
2. **SBF v3 verifier builds (`--tools-version v1.57 --arch v3 -j 1 -- --locked`, measured).** Every verifier ELF compiled cleanly with **34** frame diagnostics (zero in `f5w24_*`, `poseidon24`, `r1_pool_adapter_w24`, or `verify_parents_f5`):
   - `F5H-A4`: 1,555,464 bytes, SHA-256 `42f2f741c6e859d2d72188b74e6052da1460f4f2bec788ab87d8d743236b4df7`.
   - `F5H-A4T`: 1,569,256 bytes, SHA-256 `19d067cda87d09368298e09a4b716c734c0ef0c2b85f98e449849c769d987981`.
   - `F5H-A2`: 1,554,032 bytes, SHA-256 `dfdd01a3d1db7bd27eff23fd3e11d5299b3fdd949d872f307d541bd7588470c3`.
   - `F5H-A2T`: 1,567,824 bytes, SHA-256 `eeffc17d4b48d5e884416bf96f0d81d3e54019bb7ab585f82aacf59be23b7b0b`.
3. **Strict signed eight-payment LiteSVM matrices (1,299,999-CU limit, sigverify enabled, [arity.csv](arity.csv), measured).** Every payment across all four new variants verified and settled in one signed transaction, returned the exact 888-byte `ASR24V01` token, updated vault/payout/destination balances, advanced the lane root and root-history page, and rejected replay with state unchanged.

| Asset | Operation | Fee | `F5H` (98,146 B) CU | `F5H-A4` (73,698 B) CU | `F5H-A4T` (73,458 B) CU | `F5H-A2` (58,082 B) CU | `F5H-A2T` (57,842 B) CU |
|---|---|---:|---:|---:|---:|---:|---:|
| SPL | Transfer | 0 | 1,124,851 | 1,144,711 | 1,141,836 | 1,217,828 | 1,218,282 |
| SPL | Transfer | 37 | 1,138,097 | 1,158,973 | 1,156,386 | 1,237,771 | 1,229,580 |
| SPL | Withdrawal | 0 | 1,136,723 | 1,156,836 | 1,153,966 | 1,234,792 | 1,230,302 |
| SPL | Withdrawal | 37 | **1,148,676** | **1,166,858** | **1,164,782** | **1,242,169** | **1,241,977** |
| SOL | Transfer | 0 | 1,125,384 | 1,144,329 | 1,142,279 | 1,225,040 | 1,221,693 |
| SOL | Transfer | 37 | 1,128,097 | 1,147,803 | 1,145,935 | 1,222,697 | 1,223,086 |
| SOL | Withdrawal | 0 | 1,127,106 | 1,145,886 | 1,141,998 | 1,221,148 | 1,223,494 |
| SOL | Withdrawal | 37 | 1,129,703 | 1,149,299 | 1,147,310 | 1,226,930 | 1,224,979 |

4. **48-test signed LiteSVM negative and root-history rollover suite (`f5h_negative`, measured).** All four variants passed **48/48** tests (`42` negative adapter and pool mutations rejected with all protected accounts unchanged, plus `6` positive controls including V1 flag-clear, prefunded marker, genesis page, and page `0 -> 1` rollover at `next_pair_index = 127 -> 128`). On the rollover boundary positive control, `F5H-A4` consumed 1,168,927 CU, `F5H-A4T` consumed **1,165,342 CU** (134,658 CU headroom), `F5H-A2` consumed 1,243,877 CU, and `F5H-A2T` consumed **1,247,956 CU** (52,044 CU headroom).

## 6. Recommendation

We adopt **`F5H-A4T` (4-ary trees with sumcheck coefficient trim: 73,458 bytes, 1,164,782 CU peak, 135,218 CU headroom)** as the new default Aspis V2 baseline, and retain **`F5H-A2T` (binary trees with sumcheck coefficient trim: 57,842 bytes, 1,241,977 CU peak, 58,023 CU headroom)** as the validated minimum-size configuration. Moving from 8-ary `F5H` to `F5H-A4T` removes **24,688 bytes** (25.15%) for only **+16,106 CU** (0.65 CU per byte saved) and keeps over 130,000 CU of margin even under worst-case maximally separated query sets and root-history rollover, preserving budget headroom in case the open tree-collision obligation above 2¹²⁸ later requires wider internal digests. Moving further from `F5H-A4T` to `F5H-A2T` removes another **15,616 bytes** (bringing the total reduction to 41.07%, smaller than V1 proofs) at a steeper marginal cost of **+77,195 CU** (4.94 CU per byte saved), leaving 58,023 CU headroom on the peak matrix payment and 52,044 CU on root-history rollover (an estimated ~47,000 CU under worst-case 1,030-parent separation). If 256-bit SHA-256 tree authentication is retained in the final V2 security contract and staging cost is the primary constraint, switching to `F5H-A2T` is a one-argument overlay change (`prepare_arity.sh <dir> a2t`).

## 7. Reproduction and manifests

To reconstruct any of the four variants (`a4`, `a4t` default, `a2`, or `a2t`) from pinned base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and run the native structure, capacity, rank, and 544-mutation suite:

```sh
bash docs/v2-128/prepare_arity.sh /unused/path/arity-a4t a4t
bash /unused/path/arity-a4t/source/review_arity.sh
```

We verified locally that `prepare_arity.sh` reproduces all five tracked source files bit for bit from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` for all four variants (`a4`, `a4t`, `a2`, `a2t`) and matches the `BUILD_HOST` workspace `arity-20261213` on every file.

- Overlays, runners, and source manifests: [arity_merkle.py](arity_merkle.py), [arity_trim.py](arity_trim.py), [arity_fixture.rs](arity_fixture.rs), [prepare_arity.sh](prepare_arity.sh), [review_arity.sh](review_arity.sh), [arity-a4-sources.sha256](arity-a4-sources.sha256), [arity-a4t-sources.sha256](arity-a4t-sources.sha256), [arity-a2-sources.sha256](arity-a2-sources.sha256), [arity-a2t-sources.sha256](arity-a2t-sources.sha256).
- Measurements and negative suites: [arity.csv](arity.csv), [arity-evidence/a4-matrix-strict.json](arity-evidence/a4-matrix-strict.json), [arity-evidence/a4-negative.json](arity-evidence/a4-negative.json), [arity-evidence/a4t-matrix-strict.json](arity-evidence/a4t-matrix-strict.json), [arity-evidence/a4t-negative.json](arity-evidence/a4t-negative.json), [arity-evidence/a2-matrix-strict.json](arity-evidence/a2-matrix-strict.json), [arity-evidence/a2-negative.json](arity-evidence/a2-negative.json), [arity-evidence/a2t-matrix-strict.json](arity-evidence/a2t-matrix-strict.json), [arity-evidence/a2t-negative.json](arity-evidence/a2t-negative.json), [arity-evidence/host-receipt.txt](arity-evidence/host-receipt.txt).
- Artifact manifest: [arity.sha256](arity.sha256) (verify from `docs/v2-128/` with `shasum -a 256 -c arity.sha256`).
