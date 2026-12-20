# Repaired extraction cost accounting for Aspis V2

## Scope and status

Target not yet established. This document and the Lean 4.36 development under `docs/v2-128/lean436/Cost2/` repair the extraction cost model and security accounting after the rejection recorded in `docs/v2-128/REFEREE-XCOST.md`, while leaving `docs/v2-128/lean436/Cost/` untouched. All work targets `V2-PIN-1` (`docs/v2-128/V2-PIN.md`), whose verifier of record is the rewritten Solana SBF binary `86bd5702` (`AspisV2/Funs.lean`, `d43f8547`). No Rust source, overlay, or toolchain has been modified.

Establishing the overall classical security goal above 128 bits without grinding within the single-transaction 1,300,000 CU budget remains open because three obligations sit outside the extraction-cost development: (1) proving or replacing the algebraic list-decoding assumption `BCH25_Theorem_4_6 G`, which remains an explicit parameter of the soundness theorems; (2) reconciling the pinned verifier's unscaled wire-leaf convention with `V2.Sound.Geom.v2Geometry` in the separate `GeomDec` decoding bridge (not yet pushed on this branch, and isolated locally here); and (3) closing the on-chain single-transaction verification-plus-settlement CU and negative-test audit for the pinned verifier path.

Every claim below separates proved quantities (machine-checked in Lean 4.36 with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only), exact rational calculations over `ℚ`, and measured Lean compilation receipts from the dedicated Linux build host.

## Summary of repairs

Five defects led to the revision requirement in `docs/v2-128/REFEREE-XCOST.md`. Each has been repaired in `docs/v2-128/lean436/Cost2/`:

1. **Reconciling `RealizesGeometry` with `Codes` at `v2Geometry`.** In `Cost/Fibre.lean`, `RealizesGeometry` required `inv₀` to match the unscaled 4-point circle butterfly, whereas `V2.Sound.Geom.v2Geometry.inv₀` divides each lane by the stereographic clearing factor `d_s(u) = (1 + tNode (u, s)^2)^512` so that `V2.Sound.Geom.v2Codes : Codes v2Geometry` holds. Consequently, no geometry could satisfy both `RealizesGeometry` and `Codes` simultaneously. In `Cost2/Fibre.lean`, we compute `d_s(u)⁻¹` without a field inversion using `1 + tNode (u, s)^2 = 2 / (1 ± x_u)` and `2⁻⁵¹² ≡ 32768 (mod p)`, which costs 9 base-field squarings (`mPow512`) and 1 multiplication per sign (`20` `M`-muls and `2` `M`-adds in `fibreGeomM2`), and apply `invD01` / `invD23` inside `circleInv4M2` and `circleInvG10M2`. We prove `v2Geometry_realizes : RealizesGeometry2 V2.Sound.Geom.v2Geometry v2TableA v2TableB` directly on `v2Geometry` itself, and instantiate both headline soundness theorems on `v2Geometry` with both `v2Codes` and `v2Geometry_realizes` discharged.
2. **Explicit wire-leaf convention and local scaled decoder.** The pinned verifier (`f5w24_one_tx.rs:84-130`, `AspisV2/Funs.lean:24256`) reads raw unscaled wire evaluations from C1 and C2 leaves and applies unscaled `fold::phi`, whereas `v2Geometry` evaluates cleared circle polynomials `d_s(u) * f(tNode (u, s))`. Because the separate `lean436/GeomDec/` branch had not pushed onto this worktree at the time of writing, we define the fibre-indexed forward scaling `stereoScaleM` and scaled leaf decoder `decodeLeavesV2ScaledM` locally in `Cost2/Decode.lean`, prove its exact cost (`decodeLeavesV2ScaledCost`), and prove exact cancellation (`v2Geometry_inv0_scaled_eq_unscaled_phi`): applying `v2Geometry.inv₀` to wire values scaled by `stereoScaleM v2TableA v2TableB u` equals unscaled `fold::phi` identically. Once `GeomDec` lands, `Cost2/Decode.lean` can import its shared layout definition without altering the extractor structure.
3. **Genuinely shared-trie multi-submission extractor and theorem-linked security bounds.** In `Cost/Extractor.lean`, only a single-submission extractor `extractCostM` was built, re-indexing the full log `l` on every call, while `Cost/Security.lean` charged `513 * S + C_acc * k` as if the trie were shared and stated standalone rational inequalities disconnected from the extractor. In `Cost2/Extractor.lean`, we build `extractCampaignV2M`, which calls `buildLogTrieM l` once and extracts all `k` submissions against that single shared trie `t`, proving both exact output equality with `RO.Metered.recover v2Geometry v2Layout scan (u i)` for every `i : Fin k` (`extractCampaignV2M_eq_metered_recover`) and the closed-form cost bound `513 * l.length + 98,595,259,726 * k` (`extractCampaignV2M_total_bound`). For comparison, we also meter `extractUnsharedCampaignV2M`, which rebuilds the trie per submission at cost `k * (513 * l.length + 98,595,259,726)`. In `Cost2/Security.lean`, we clamp `poseidonBound` to `[0, 1]` with an explicit domain guard `t < p^10`, prove monotonicity (`poseidonBound_mono`), and link `extractCampaignV2M` by theorem to `V2.Sound.campaign` (`campaign_security_with_extractor`) and `v2_costed_campaign_byteOracle` (`byteOracle_security_with_extractor`).
4. **Metering every previously uncounted stage and eliminating `G10.fromG`.** In `Cost2/Trie.lean`, we replace the `O(q)` list walk `r.pre.length` inside each of the `4,718,592` leaf lookups with three `O(1)` trie lookups (`rootCutoffM`, proving exact equality with `r.pre.length` on every clean log) and meter the 21-bit MSB-first path generation (`pathBitsM`). In `Cost2/Elim.lean`, we invoke `fibreGeomM2` directly inside `assembleRowM2` with zero discarded `.val` calls. In `Cost2/Decode.lean`, we meter all `514`-byte C1 (`[0x10, 0x71]`), `162`-byte C2 (`[0x10, 0xf1]`), and `162`-byte folded (`[0x10, 0x72]`) byte decoders (`decodeLeavesV2M`), replace `Classical.choice` (`Fintype.equivFin`, `Fintype.equivOfCardEq`, and `G10.fromG`) with explicit computable base-`p` challenge decoders (`v2EquivF_comp`, `v2Packing_comp`, `sampleF5M`, `sampleG10M`, `sampleAffineBatchM`, `decodeFinalM`), and meter verifier transcript replay (`replayTranscriptM`: format checks, `67,489` byte reads, `4,368` opening M31 canonicality checks, `1,369` shared-trie oracle lookups, final-polynomial decoding, and `62` squeeze digest reductions). In `Cost2/Extractor.lean`, we wrap `Cost.checkWitnessM` in `checkWitnessFullM`, explicitly charging the `455` statement reads, `20` `carryB` bit tests, and `129,862` Boolean fold comparisons omitted in `Cost/Check.lean`.
5. **Non-vacuity on real V2 data and corrected Table 1.** In `Cost2/NonVacuity.lean`, we replace the toy geometry, empty log, and identity matrix of `Cost/NonVacuity.lean` with real V2 witnesses: `V2.Sound.Geom.v2Geometry` with both `v2Codes` and `v2Geometry_realizes`; a clean 69-entry 21-level Merkle log `realV2Log` with tagged `514`/`162`/`162`-byte leaves and three `.ask` root absorptions; a genuine valid withdrawal witness (`input = 110`, `amount = 100`, `fee = 10`, `change = 0`, `appendIndex = 0`) satisfying all 57 Poseidon2 blocks, 24 Merkle path rows, amount and conservation equations, occupancy rows, 133 copy links, `Payment.validate`, `Valid (Payment.relation ...)`, `(checkWitnessFullM ...).val = true`, and `SpendHolds`; and a non-identity `256 × 364` `assembleM2 v2TableA v2TableB` matrix on 256 distinct V2 fibres proved invertible under `Cost.solveM` with `Cost.readWitnessM` recovering `validWitness` identically. Table 1 below corrects the swapped add/mul entries for `F5.mulM` (`24` adds / `29` muls) and `G10.mulM` (`106` adds / `116` muls), and notes `10` circle doublings in `fibreGeomM2`.

## Corrected primitive operation counts (Table 1)

Every count in Table 1 is proved as an exact equality on `OpCost` in `Cost/Field.lean`, `Cost/Trie.lean`, `Cost2/Fibre.lean`, `Cost2/Trie.lean`, or `Cost2/Decode.lean`. The earlier `XCOST.md` swapped the `fieldAdd` and `fieldMul` columns for `F5.mulM` and `G10.mulM` and described `fibreGeomM` as performing 9 circle doublings instead of 10 (`lu`, `l0`, `l3`, `z`, and `f0..f5`). Both errors are corrected below.

| Primitive | `fieldAdd` | `fieldMul` | `fieldInv` | `cmp` | `memRead` | `trieStep` | `fieldOps` | `total` | Lean theorem |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `mDouble` (`2*x^2 - 1`) | 2 | 1 | 0 | 0 | 0 | 0 | 3 | 3 | `Cost.mDouble_cost` |
| `mPow5` (`x^5`) | 0 | 3 | 0 | 0 | 0 | 0 | 3 | 3 | `Cost.mPow5_cost` |
| `mPow512` (`x^512`, 9 squarings) | 0 | 9 | 0 | 0 | 0 | 0 | 9 | 9 | `Cost2.mPow512_cost` |
| `F5.addM` / `F5.subM` | 5 | 0 | 0 | 0 | 0 | 0 | 5 | 5 | `Cost.F5.addM_cost` |
| `F5.mulMM` (`M × F5`) | 0 | 5 | 0 | 0 | 0 | 0 | 5 | 5 | `Cost.F5.mulMM_cost` |
| `F5.mulM` (`F5 × F5`, corrected) | **24** | **29** | 0 | 0 | 0 | 0 | 53 | 53 | `Cost.F5.mulM_cost` |
| `G10.addM` / `G10.subM` | 10 | 0 | 0 | 0 | 0 | 0 | 10 | 10 | `Cost.G10.addM_cost` |
| `G10.mulMM` (`M × G10`) | 0 | 10 | 0 | 0 | 0 | 0 | 10 | 10 | `Cost.G10.mulMM_cost` |
| `G10.mulM` (`G10 × G10`, corrected) | **106** | **116** | 0 | 0 | 0 | 0 | 222 | 222 | `Cost.G10.mulM_cost` |
| `fibreGeomM2` (3 pts, **10** doublings, 2 `mPow512`, 6 invs) | 28 | 46 | 6 | 0 | 6 | 0 | 80 | 86 | `Cost2.fibreGeomM2_cost` |
| `circleInv4M2` (with `invD01`/`invD23` rescaling) | 8 | 8 | 0 | 0 | 8 | 0 | 16 | 24 | `Cost2.circleInv4M2_cost` |
| `circleInvG10M2` (with `invD01`/`invD23` rescaling) | 80 | 80 | 0 | 0 | 8 | 0 | 160 | 168 | `Cost2.circleInvG10M2_cost` |
| `testFibreM2` (1 fibre consistency check) | 3,270 | 3,248 | 6 | 20 | 396 | 0 | 6,524 | 6,940 | `Cost2.testFibreM2_cost_le` |
| `Trie.insertM` (per log entry, +1 read) | 0 | 0 | 0 | 256 | 1 | 256 | 0 | 513 | `Cost2.indexEntryCost_exact` |
| `lookupBeforeM` (per trie lookup) | 0 | 0 | 0 | 257 | 257 | 256 | 0 | 770 | `Cost.lookupBeforeM_cost_le` |
| `decodeM31M` (4-byte LE word) | 3 | 3 | 0 | 0 | 4 | 0 | 6 | 10 | `Cost2.decodeM31M_cost` |
| `sampleG10M` (2 digests, base-`p` digits) | 10 | 12 | 0 | 2 | 2 | 0 | 22 | 26 | `Cost2.sampleG10M_cost` |

## Complete stage-by-stage extraction cost (Table 2)

For a campaign with oracle log length `q = l.length` and `k` extracted submissions, the shared-trie campaign extractor `extractCampaignV2M` indexes `l` once at cost `513 * q` and executes the nine stages of Table 2 once per submission. Every number in Table 2 is kernel-checked by `rfl` in `Cost2/Trie.lean`, `Cost2/Fibre.lean`, `Cost2/Elim.lean`, `Cost2/Decode.lean`, and `Cost2/Extractor.lean`.

| Stage | `fieldAdd` | `fieldMul` | `fieldInv` | `cmp` | `memRead` | `trieStep` | `fieldOps` | `total` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Per log entry (shared once):** `buildLogTrieM` | 0 | 0 | 0 | 256 | 1 | 256 | 0 | **513** |
| **Per acceptance:** | | | | | | | | |
| 1. `replayTranscriptM` (format, 4,368 M31, 1,369 lookups, final + coins) | 15,334 | 15,396 | 0 | 356,281 | 439,416 | 350,464 | 30,730 | 1,176,891 |
| 2. `recoverLeavesV2M` (3 `rootCutoffM` + 4,718,592 paths & descents) | 0 | 0 | 0 | 26,778,010,368 | 26,678,919,939 | 26,575,110,912 | 0 | 80,032,041,219 |
| 3. `decodeLeavesV2M` (2^21 C1 + 2^21 C2 + 2^19 folded byte leaves) | 1,119,879,168 | 1,119,879,168 | 0 | 0 | 1,653,604,352 | 0 | 2,239,758,336 | 3,893,362,688 |
| 4. `filterFibresM2` (2^21 fibres with `d_s(u)⁻¹` scaling) | 6,857,687,040 | 6,811,549,696 | 12,582,912 | 44,040,193 | 830,472,192 | 0 | 13,681,819,648 | 14,556,332,033 |
| 5. Support length check (`picked.length = 256`) | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| 6. `assembleM2` (`256 × 364` over `M`, metering `fibreGeomM2`) | 66,048 | 134,144 | 1,536 | 0 | 124,416 | 0 | 201,728 | 326,144 |
| 7. `Cost.solveM` (`256 × 364` dense Gauss-Jordan over `M`) | 23,761,920 | 23,855,104 | 256 | 98,432 | 47,901,824 | 0 | 47,617,280 | 95,617,536 |
| 8. `Cost.readWitnessM` (`27 × 1,024` unpermutation) | 0 | 0 | 0 | 0 | 27,648 | 0 | 0 | 27,648 |
| 9. `checkWitnessFullM` (57 Poseidon2 + payment + 133 links + overhead) | 3,368,960 | 3,244,032 | 0 | 259,159 | 9,503,415 | 0 | 6,612,992 | 16,375,566 |
| **Total per acceptance (`perAcceptanceCost2`)** | **8,004,778,470** | **7,958,677,540** | **12,584,704** | **26,822,764,434** | **29,220,993,202** | **26,575,461,376** | **15,976,040,714** | **98,595,259,726** |

The total per-acceptance extraction cost is `98,595,259,726` elementary operations (`2^36.5208 < 2^37`), of which `15,976,040,714` (`2^33.895`) are base-field operations in `M`. Relative to the uncounted `94,471,424,239` figure in `XCOST.md`, metering leaf decoding (`3.89 × 10^9`), MSB-first path generation (`9.91 × 10^7`), transcript replay (`1.18 × 10^6`), stereographic scaling in `fibreGeomM2` and `circleInvG10M2` (`1.26 × 10^8`), `fibreGeomM2` inside `assembleM2` (`2.20 × 10^4` plus `2.76 × 10^4` rescaling muls), and the statement-read/fold overhead in `checkWitnessFullM` (`1.30 × 10^5`) increases the per-acceptance bound by `+4.37%` and keeps it well below `2^37`.

If the local scaled wire decoder `decodeLeavesV2ScaledM` is substituted for `decodeLeavesV2M` to bridge raw unscaled pinned-verifier leaves into `v2Geometry`'s cleared coordinates, each of the `N = 2^21` fibres adds `4` adds, `192` muls, `2` invs, and `2` reads (`200 * 2^21 = 419,430,400` operations, `+0.43%`), raising `perAcceptanceCost2.total` to `99,014,690,126` (`2^36.527 < 2^37`), which leaves every security bound in Table 3 unchanged.

## Concrete security bounds linked to `extractCampaignV2M` (Table 3)

In `Cost2/Security.lean`, `campaign_security_with_extractor` composes `V2.Sound.campaign` with a Poseidon2-24 fixed-permutation failure event bounded at the actual work `U + (extractCampaignV2M ...).cost.total`, and `byteOracle_security_with_extractor` composes `v2_costed_campaign_byteOracle` (including `RO.factor`) with the same actual extractor cost. For a campaign with `Q` prover reads, `A = 0` auxiliary reads, `k` extracted submissions, `S = Q + 1369 * k`, adversary work `U = 3840 * S` (`proof128.py:309`), and `h = 1`:

- **Shared-trie campaign extractor (`extractCampaignV2M`, proved):** `t_sh = U + 513 * S + 98,595,259,726 * k`.
- **Unshared per-call trie rebuild (`extractUnsharedCampaignV2M`, comparison):** `t_un = U + k * (513 * S + 98,595,259,726)`.

The table below gives exact rational evaluations (`-log2` of exact `Fraction`) alongside the machine-checked Lean theorems in `Cost2/Security.lean`. The Lean campaign bound uses `readLimit = 0.659 * 2^-133` and `submitLimit = 0.700 * 2^-133` (`Sound/Charges.lean`), which sit `0.023` to `0.032` bits below the tighter `proof128.py` constants (`133.546` bits at `Q = 0, k = 1`).

| Budget (`A = 0, h = 1`) | `log2(t_sh)` | `P(t_sh, 1)` (bits) | Shared-trie combined (bits, exact `ℚ`) | `log2(t_un)` | Unshared combined (bits, exact `ℚ`) | Proved Lean theorem (`Cost2/Security.lean`) |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `Q = 0, k = 1` | 36.521 | 234.788 | **133.514573** | 36.521 | 133.514573 | `fresh_submission_133_bits` (`< 0.701 * 2^-133`) |
| `Q = 2^64, k = 1` | 76.088 | 155.654 | **69.601650** | 76.088 | 69.601650 | `adaptive_Q64_bound` (`< 0.66 * 2^-69`) |
| `Q = 2^80, k = 1` | 92.088 | 123.654 | **53.601650** | 92.088 | 53.601650 | `adaptive_Q80_bound` (`< 0.66 * 2^-53`) |
| `Q = 2^96, k = 1` | 108.088 | 91.654 | **37.601650** | 108.088 | 37.601650 | `adaptive_Q96_bound` (`< 0.66 * 2^-37`) |
| `Q = 2^120, k = 1` | 132.088 | 43.654 | **13.240418** | 132.088 | 13.240418 | `adaptive_Q120_bound` (`< 2^-13`) |
| `Q = 2^96, k = 2^20` | 108.088 | 91.654 | **37.601650** | 125.003 | 37.601648 | `adaptive_Q96_k20_shared_bound` (`< 0.66 * 2^-37`) |
| `Q = 2^96, k = 2^40` | 108.088 | 91.654 | **37.601650** | 145.003 | **17.824443** | `adaptive_Q96_k40_shared_bound` & `unshared_Q96_k40_collapse` |

The last two rows illustrate why genuinely sharing the trie across a `k`-submission campaign matters. At `Q = 2^96, k = 2^20`, both models stay at `37.60` bits (`P_un = 2^-57.82` is still below `Q * readLimit = 2^-37.60`). At `Q = 2^96, k = 2^40`, however, an unshared extractor that rebuilds the trie on each of the `2^40` submissions incurs `t_un > 513 * 2^136`, driving `P(t_un, 1)` into `(2^-18, 2^-17)` (exact `17.824443` bits, proved by `unshared_Q96_k40_collapse`) and losing `19.78` bits of security. Building the trie once inside `extractCampaignV2M` keeps `t_sh ≤ 4354 * 2^96`, preserving the full `37.601650`-bit bound (`adaptive_Q96_k40_shared_bound`).

For pure multi-extraction with `Q = 0, U = 0, h = 1`, `P(extractorWorkShared 0 0 k, 1)` crosses `1/2` at `k = 2^116.894228` (`2^116.894151` with `U = 3840 * 1369 * k`). At `k = 2^116`, `multi_extraction_safe_below_crossing` proves `poseidonBound (extractorWorkShared 0 0 (2^116)) 1 < 1 / 2` (exact value `0.144741`).

## Non-vacuity on real V2 data

In `Cost2/NonVacuity.lean`, we discharge non-vacuity on real Aspis V2 objects rather than synthetic shortcuts:

- **Geometry (`nonvac_v2Geometry`, `nonvac_scaled_cancellation`):** we witness `V2.Sound.Geom.v2Geometry` with both `v2Codes` and `v2Geometry_realizes`, non-zero line node `yNode (0, 0) = lineX 0 ≠ 0`, and exact stereographic cancellation on `(1, 2, 3, 4)` at fibre `(0, 0)`.
- **Merkle trie and tagged byte leaves (`nonvac_merkle_and_decode`):** we construct the 69-entry clean log `realV2Log` containing three 21-level binary Merkle chains, three `.ask` root absorptions, and real `514`-byte C1 (`[0x10, 0x71]`), `162`-byte C2 (`[0x10, 0xf1]`), and `162`-byte folded (`[0x10, 0x72]`) leaves; we prove `rootCutoffM` recovers exact cutoffs `22`, `45`, `68`, `trieLeafIdxM` recovers all three leaves at index `0`, and `decodeC1LeafM` decodes the planted M31 word `7`.
- **Valid payment witness (`nonvac_valid_payment_witness`):** we construct a genuine withdrawal (`transfer = false`, `asset = 1`, `amount = 100`, `fee = 10`, `input = 110`, `change = 0`, `appendIndex = 0`) across all 57 Poseidon2-24 blocks in DAG order, proving `Payment.validate`, `Valid (Payment.relation ...)`, `(checkWitnessFullM ...).val = true`, and `SpendHolds`.
- **Non-identity `256 × 364` matrix solve (`nonvac_real_v2_matrix_solve`):** we assemble `assembleM2 v2TableA v2TableB` on 256 distinct V2 fibres `realFibres` for the honest circle encoding of `validWitness`, prove `aug (0, 0) (.inl (0, 1)) ≠ 0` (excluding the identity matrix), and prove `Cost.solveM` succeeds and `Cost.readWitnessM` recovers `validWitness` identically.
- **Headline theorems (`nonvac_headline_grouped_ro`, `nonvac_headline_byte_oracle`, `nonvac_byteOracle_security_composition`, `nonvac_security_rows`):** we instantiate both grouped-RO and byte-string-RO campaign theorems and the security composition theorem directly on `v2Geometry`, `v2Layout`, `v2Paths`, `v2Codes`, `v2Scan`, `v2EquivF_comp`, `v2Packing_comp`, `realV2Log`, and `validPub`.

## Where this comes from

All seven `Cost2` modules were compiled sequentially on `BUILD_HOST` under `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lake env lean -j1 -M7000 -DElab.async=false` using Lean `v4.36.0-rc2` via `docs/v2-128/lean436/Cost2/check_cost2.sh` against base revision `63bfdb181d2f30868236e053423f929ac75bb0d6`. Full redacted run and axiom receipts (93 audited declarations, zero `sorryAx`, zero `Lean.ofReduceBool`, standard axioms `[propext, Classical.choice, Quot.sound]` only) are stored in `docs/v2-128/lean436/Cost2/runs.tsv` and `docs/v2-128/lean436/Cost2/axioms.tsv`.

| Module | Exit | Wall time (s) | Peak RSS (KiB) | Swap | SHA-256 (prefix) | Axioms |
| :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| `docs/v2-128/lean436/Cost2/Trie.lean` | 0 | 2.36 | 3,637,096 | 0 | `1100ac38` | standard only |
| `docs/v2-128/lean436/Cost2/Fibre.lean` | 0 | 15.72 | 3,827,748 | 0 | `0f29c855` | standard only |
| `docs/v2-128/lean436/Cost2/Elim.lean` | 0 | 1.55 | 3,627,812 | 0 | `efff20b2` | standard only |
| `docs/v2-128/lean436/Cost2/Decode.lean` | 0 | 4.60 | 3,679,716 | 0 | `680ff8d3` | standard only |
| `docs/v2-128/lean436/Cost2/Extractor.lean` | 0 | 4.23 | 3,671,164 | 0 | `9d9bacfd` | standard only |
| `docs/v2-128/lean436/Cost2/Security.lean` | 0 | 13.01 | 3,785,412 | 0 | `ac756aea` | standard only |
| `docs/v2-128/lean436/Cost2/NonVacuity.lean` | 0 | 17.07 | 3,914,656 | 0 | `d4ae19f5` | standard only |
