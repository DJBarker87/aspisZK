# Independent Referee Audit of Lean Pass 11

## Executive summary

I audited all 28 new Lean 4.32.0 modules in Pass 11 (`docs/v2-128/lean/P11/*.lean`), confirmed zero edits to Passes 1 through 10 in merge commit `a69f72fbc1e`, and verified all 43 file digests in [P11.sha256](lean/P11.sha256). I reconstructed the pinned `prepare_v2_zkfix.sh` Rust source tree from commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, applied [v2_private_rank.py](v2_private_rank.py), inspected the exact diff against `f5w24_rank.rs` and `f5w24_prover.rs`, and verified all recorded digests, prover timings, and arithmetic independently without relying on the classifications in [LEAN-P11.md](LEAN-P11.md). I then recompiled all 276 targets in the Pass 11 dependency closure (248 imported files and all 28 Pass 11 modules), plus `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, and six new joint-satisfiability and boundary probes in [Referee/P11Probe.lean](lean/Referee/P11Probe.lean), sequentially one file at a time (`lake env lean -j1 -M6144`) into a clean object cache. Every target exited with status `0`, zero swaps, zero `sorry`, and `#print axioms` output restricted to subsets of `[propext, Classical.choice, Quot.sound]`, matching [P11-statements.txt](lean/P11-statements.txt) byte for byte across all 360 audited declarations.

Pass 11 implements the prover-only four-group rank guard recommended in [REFEREE-LEAN-P10.md](REFEREE-LEAN-P10.md), lifts the idealised independent-challenge campaign privacy bound to `132.356144` bits at `n = k = p = 2^20` and `q = 2^96` (exact crossing `n ≤ 21,474,836`), adds a `100,665,232`-slot online public-oracle cache layer with consistent disclosure, proves the `D`-only rank ceiling `320` and four-group publication sufficiency, and verifies four nonzero packed-integer determinants of orders `319`, `119`, `209`, and `91` in the Lean kernel using `decide +kernel` without `native_decide`.

Target not yet established. Classical security above 128 bits without grinding for Aspis V2 verification and pool settlement in one Solana transaction within 1,300,000 CU remains open across the remaining obligations listed in Section 7.2: proving witness-independent simulation of the online public interaction (`Online.fresh` in `P11/Online.lean`) including commitment and transcript programming, proving entry-level symbolic correspondence between the four packed determinant matrices and Lean's symbolic matrices (`P11/Minors.lean`), proving a uniform publication-probability lower bound for the strengthened four-group guard (including the fourth minor's polynomial degree and Schwartz-Zippel bound), closing F5 executable verifier correspondence and soundness (standalone deterministic verifier, inverse public-bytes parser, concrete `Geometry`/`Codes D`, Lean 4.32/4.36 BCH+25 unification, Poseidon2 spend semantics, SHA-256 collision margin), closing F6 extraction cost metering, and proving Rust/SBF source-to-model refinement.

---

## 1. Audit of the Prover Change and Evidence (`v2_private_rank.py`)

### 1.1 Exact Rust diff and match with the Lean model

Reconstructing the pinned `zkfix` tree via `prepare_v2_zkfix.sh` and applying `v2_private_rank.py` modifies only two files under `crates/aspis-r1-cost-probe/src`: `f5w24_rank.rs` (SHA-256 `d023e64c62032ddda684066859d9cd3927b6932069f841c5b15b12a52b1b5c7d`) and `f5w24_prover.rs` (SHA-256 `afa747a25e71a7fe9096bc0b21f5a23403bbfd5a6882eacea116587f6db1ca9c`), matching [p11-sources.sha256](p11-sources.sha256) bit for bit. In `crates/aspis-r1-cost-probe/src/lib.rs:73-76`, both `f5w24_rank` and `f5w24_prover` sit behind `#[cfg(feature = "prover")]`, so the on-chain verifier crate (`programs/r1-cost-probe`, built with `--features aspis`) compiles neither file.

In `f5w24_rank.rs:34-36, 178-325`, `ranks_joint_g` partitions the `3,072` columns of the `600 × 3,072` `F`-linear observation matrix into four elimination groups (`classes` `0, 1, 2, 3`): group `0` holds the `744` spare `D` entries (`j >= 2048` and `!selected(j - 2048)`), group `1` holds the `280` selected `D` mask entries (`j >= 2048` and `selected(j - 2048)`), group `2` holds the `1,634` inactive `H1` and `H2` entries (`j < 2048` and `!active(j % 1024)`), and group `3` holds the `414` active `H1` and `H2` entries (`j < 2048` and `active(j % 1024)`). `eliminate_groups_flat_f5` returns cumulative ranks `[r[0], r[1], r[2], r[3]]`, and `hiding_rank_f5(r, a, b)` checks

```text
a.lo.mul(b.hi) != a.hi.mul(b.lo) && r[1] == r[0] + 1 && r[3] == r[2].
```

In `f5w24_prover.rs:1856-1860`, `prove_f5w24_attempt` invokes `ranks_joint_g(&w, &weights, [gp[27], gp[28], gp[29]], [alpha0, alpha1], &queries)` followed by `hiding_rank_f5(ranks, gp[27], gp[28])`, returning `Err(Error::Rejected)` on failure (which triggers a retry in `prove_f5w24_with_master_seed` at lines `1941-1953`), and then runs `trace_guard_w24(&w, &queries, 3)?`.

This predicate matches the Lean guard in `P11/Rank.lean:10-18` and `P11/Guard.lean:15-28` exactly:
- `StrictRank.helpers` (`Rank.lean:10-11`) projects the first `1,634` spare coordinates (`H1` and `H2`), so `spareD O = range (O.spare.domRestrict (ker helpers))` is the column space of group `0` (`r[0]`), `allD O = spareD O ⊔ range O.selected` is the cumulative column space of groups `0` and `1` (`r[1]`), `range O.random` is groups `0, 1, 2` (`r[2]`), and `range O.whole` is groups `0, 1, 2, 3` (`r[3]`). Thus `StrictRank.four O` (`finrank K (allD O) = finrank K (spareD O) + 1 ∧ finrank K (range O.whole) = finrank K (range O.random)`) equals `r[1] == r[0] + 1 && r[3] == r[2]`.
- `StrictRank.determinantTest` (`Guard.lean:17-19`) together with `Trial.helperPair` (`P7/Points.lean:81-86`) identifies `StrictRank.basis e i` with `g[27].lo * g[28].hi ≠ g[27].hi * g[28].lo`.
- `StrictRank.check` (`Guard.lean:21-28`) checks `circle = none` (retry), `scan = none` (abort without retry, matching `t.queries` returning `Err(Error::Query)` in `f5w24_prover.rs:1852`), `basis ∧ four` (retry), and `finrank M (range t.pub.trace) = finrank M (range t.full)` (retry, equivalent to `trace_guard_w24` checking per-column full rank across all 27 base columns in `f5w24_rank.rs:484-496` because the base columns form a direct product and `phi_inverse` is invertible on every fibre).

### 1.2 Witness-independence of the publish/retry decision

Two distinct levels must be kept separate:
1. **Syntactic predicate on a fixed challenge tuple (verified in source):** Every input to `ranks_joint_g`, `hiding_rank_f5`, and `trace_guard_w24` (`w` from `(alpha, z0, z1, z2)`, `weights` from `(w, kappa)`, `gp[27..30]`, `alpha0`, `alpha1`, `queries`) is a public Fiat-Shamir challenge or fixed protocol table. Neither `hiding_rank_f5` nor `trace_guard_w24` reads `trace`, `noised`, `base_coeffs`, `h1_coeffs`, `h2_coeffs`, `d_coeffs`, or any witness-dependent matrix `V`. Likewise, `sample_ood_f_simul` and `t.queries` depend only on the transcript state, and `derive_balanced_d` / `derive_balanced_h_padding` depend only on `private_col_seed`, `ctx_bytes`, and `ACTIVE_ROW_MASKS_24`. For any fixed challenge sequence, the publish/retry decision is identical for every witness.
2. **Real online-hash execution (open):** In `prove_f5w24_attempt` (`f5w24_prover.rs:1588-1853`), the Fiat-Shamir challenges `(alpha, z0, z1, z2, gp, kappa, alpha0, alpha1, queries)` are computed by hashing commitments (`c1_root`, `c2_root`, `folded_root`) and transcript payloads (`sem_bytes`, `ood_bytes`, `c0_bytes`, `c1_bytes`, `final_bytes`) that depend on both the witness and fresh randomness. Therefore, witness-independence of the *real* prover's retry/publish distribution is not established by inspecting the guard predicate alone; it requires proving that the online interaction with the random oracle is simulatable without the witness (the open `online` hypothesis in `P11/Online.lean:59-70`). `LEAN-P11.md:26` states this distinction accurately.

### 1.3 Verification of recorded prover and verifier evidence

I checked the committed evidence files [p11-evidence/old.jsonl](p11-evidence/old.jsonl), [p11-evidence/new.jsonl](p11-evidence/new.jsonl), and [v2-record-evidence/v2_record_matrix_strict.json](v2-record-evidence/v2_record_matrix_strict.json) directly (all figures below are **measured** from the committed host receipts, and I confirmed structural consistency locally against the reconstructed source tree):
- **Proof length and native verification:** Every one of the 16 baseline proofs in `old.jsonl` and all 64 patched proofs in `new.jsonl` has length `65,372` bytes, `"verified": true`, `threads = 3`, distinct SHA-256 digests, and `attempt = 0` (`64/64` first-attempt publications on the patched prover, all recording ranks `[319, 320, 510, 510]`, versus `[509, 510, 510]` on all `16/16` baseline runs).
- **Prover timing:** On the 16 interleaved runs (`new[:16]` vs `old`), the median wall time increases from `2,765.733 ms` to `2,861.702 ms`, a delta of `+95.969 ms` (`+3.4699%`; paired median difference `+99.5 ms`, with `14/16` pairs positive, consistent with slightly higher fill-in when eliminating the `744`-column `S_D` group before the `1,634`-column `S_H` group). Across all 64 patched runs, the median is `3,317.378 ms` (`3,423.771 ms` on the un-interleaved final 48 runs, reflecting concurrent host load in that later window as noted in `LEAN-P11.md:104`).
- **Verifier ELF and CU:** Because `f5w24_rank` and `f5w24_prover` are excluded from the verifier build (`#[cfg(feature = "prover")]`), the SBF v3 verifier ELF digest `26413556643c199929b383d1a0d656436561caf43807e9408f90cc9322bf82f5` (`1,749,208` bytes) and `v2_record_matrix_strict.json` (`d6c747201d8d046f6aa4fb6f31e30b21f9a2a3bf9580e8a74786572771ace445`) match the frozen V2 record byte for byte, giving `0` CU change across all eight fixed record payments (peak `1,268,450` CU on fee-37 SPL withdrawal, leaving `31,550` CU below `1,300,000`). Note that the signed LiteSVM matrix ran on the eight cached record proofs, while the 64 newly generated proofs were checked natively (`"verified": true`); variable parent-hash counts on fresh openings can still vary CU as recorded in `LEAN-P11.md:115`.

---

## 2. Audit of `2176 a` Elimination, Exact Arithmetic, and Publication Lower Bound

### 2.1 Scope of the `2176 a` elimination

At the linear-algebraic level (`P11/Rank.lean:38-68`, `P11/Payment.lean:15-72`), the elimination of `2176 a` genuinely matches the strengthened guard. Under `StrictRank.four O`, `sectionD` builds a linear section `D : V F 270 →ₗ[F] O.balanced B` supported purely on `(S_D, D')` with zero helper coordinates (`keep O B (D u) = 0`), forcing `Trial.variationAt p (D u) = 0` (`noPadding`) and `Trial.slope p s a ∘ D = 0` (`fullResponse`). Consequently `maskPart + η • slope` composed with `D` equals `id` and has rank `270` for **every** `η ∈ F`, eliminating the `270a` root-counting loss completely, while `StrictRank.basis` enforces `(g[27], g[28])` independence on every passing draw, eliminating `2a`. `StrictRank.zeroLoss` proves `publicationLoss = 0` pointwise (including aborts).

At the campaign level, however, **`2176 a` is eliminated only in the idealised independent-challenge model** (`StrictRank.stopped` in `P11/Stopped.lean:27-51` and `Campaign.Seeded.Strict.many` in `P11/Campaign.lean:97-102`), not yet in a model matching the real online-hash prover. In `Campaign.Seeded.Strict.many`:
1. Each attempt draws `Trial.Pool` independently of the witness, commitments, and background oracle.
2. `Schedule.batch` uses `Schedule.privatePart` (`P10/Groups.lean:76-78`), which sets `input i w = none` on all `100,665,232` leaf, parent, and transcript calls (`savedSlot`), confirmed formally in `p11_strict_campaign_and_exact_crossing_probe`.
3. Each `Request Z` still supplies fixed pre-computed `Forest.Payload`, `Frames`, and `Trial.Family` inputs rather than computing commitments and transcript payloads online from the shared oracle.

Eliminating `2176 a` for the real prover requires discharging the online public simulation obligation (`online` in `P11/Online.lean:59-70`), which must also account for any random-oracle programming failures on published roots and transcript states.

### 2.2 Independent exact rational recomputation

Setting `p = 2^31 - 1`, `f = p^5`, `U = 2^256`, `r_mod = U mod f = 381,116,250,383,543,610,507,298,442,165,971,595,567,872`, `B = 151,520,064`, `R(n, q, k, p_0) = q + 1369 k + 2^28 (p_0 + n)`, `C = (B^2 + 200(1 + R)) / U`, and `L = 8(3/U + 29595/2^496) + 24576(r_mod/U)^2`, I independently recomputed every fraction in exact Python rational arithmetic (`fractions.Fraction`) at the owner's campaign parameters `n = k = p_0 = 2^20`, `q = 2^96`:

| Quantity | Exact value / scientific notation | Rounded `-log₂` (bits) | Status (`P11/Numerics.lean`) |
|---|---:|---:|---|
| `R(2^20, 2^96, 2^20, 2^20)` | `79,228,162,514,264,900,544,932,872,192` | n/a | Exact match (`Proved`) |
| Private oracle term `n C` | `1.434929627469 × 10^-40` | `132.356143810` | Exact (`Proved`) |
| Sampling floor `n L` | `2.791696911107 × 10^-61` | `201.156471469` | Exact (`< dy 201`, probed) |
| Combined `Strict.total(2^20, 2^96, 2^20, 2^20)` | `1.434929627469 × 10^-40` | `132.356143810` | Exact numerator/denominator match (`Proved`) |
| Crossing `Strict.total(21,474,836, 2^96, 2^20, 2^20)` | `2.938735811370 × 10^-39` | `128.000000032` | Exact (`< dy 128`, `Proved`) |
| Crossing `Strict.total(21,474,837, 2^96, 2^20, 2^20)` | `2.938735948216 × 10^-39` | `127.999999965` | Exact (`> dy 128`, `Proved`) |
| Crossing at `k = p_0 = 0`, `q = 2^96` | `< 2^-128` at `21,474,836`; `> 2^-128` at `21,474,837` | `128.000000032` / `127.999999965` | Identical integer crossing |
| Pass 10 combined (`+ 2176 a`) | `5.010200298901 × 10^-38` | `123.908399325` | Exact (`Strict.reduction`) |

Both the 103-digit numerator and 143-digit denominator in `Strict.evaluation` (`P11/Numerics.lean:32-37`), the dyadic enclosure `dy 133 < total < dy 132` (`Strict.owner`), and the exact equivalence `total n (2^96) (2^20) (2^20) ≤ dy 128 ↔ n ≤ 21,474,836` (`Strict.largest`) match my independent computation identically.

### 2.3 Status of the publication-probability lower bound

No uniform lower bound on the publication probability of the strengthened four-group guard is proved in Lean (nor is one assumed by `StrictRank.stopped` or `Seeded.Strict.many`, because `zeroLoss` makes privacy loss zero even on aborts). What Pass 11 proves in `P11/Projection.lean` through `P11/Publication.lean` is a **pointwise** algebraic implication:
- `DOnly.upper` (`Dimension.lean:85-105`) proves `(allMask p).rank ≤ 320` whenever `209 ≤ (helperMatrix p).rank` and `91 ≤ (maskW p).rank`, by constructing `observe p : ambient p →ₗ[F] V F 92 × V F 6`, proving surjectivity (`surj`), proving `space p` embeds into `ker (observe p)` (`inject`, `real`), and subtracting `98` from `2 × 209 = 418`.
- `DOnly.dimensions` and `DOnly.enough` (`Publication.lean:15-64`) deduce `(maskMatrix p).rank = 319`, `(allMask p).rank = 320`, and `StrictRank.four (blocks p)` from `209 ≤ rank(helperMatrix)`, `91 ≤ rank(maskW)`, `basisPair` surjectivity, and `Minor (maskMatrix p) 319`.
- `DOnly.publication` (`Publication.lean:69-78`) proves `StrictRank.check e node i = .inr (some i)` at any draw `i` where `circle ≠ none`, `scan ≠ none`, `basis e i`, and all four minors (`119`, `209`, `91`, `319`) are nonzero.

Turning `DOnly.publication` into a uniform lower bound on `Pr[StrictRank.check e node i = .inr (some i)]` remains **open**: it requires both (i) proving the symbolic entry equalities in `P11/Minors.lean` and (ii) constructing the polynomial witness, degree bound, and Schwartz-Zippel probability bound for the fourth (`319 × 319`) `D`-minor over the challenge distribution (Pass 10's `9,387,089 / 10,000,000` per-attempt bound applied only to the earlier three-group guard). The empirical `64/64` first-attempt rate (`0.95427` one-sided 95% lower confidence limit on the two fixtures' equal mixture) is a fixture measurement, not a uniform proof.

---

## 3. Audit of the Four Determinant Certificates (`319`, `119`, `209`, `91`)

### 3.1 Kernel-light verification without `native_decide`

All four determinant certificates (`P11/D.lean`, `P11/Trace.lean`, `P11/Helper.lean`, `P11/Mask.lean`) are verified inside Lean's kernel without `native_decide`, `Lean.ofReduceBool`, or `Lean.trustCompiler`:
- `P11/Digit.lean:8-100` packs each `n`-entry row of `A` (`n ≤ 319`, digits `< L = 2^31`) into a single natural number in base `B = 2^72`, and packs each column of `A⁻¹` in reverse order in base `B = 2^72`. Because `319 · L^2 = 319 · 2^62 < 2^72 = B`, `Digit.central` proves that carries neither enter nor leave digit `n - 1` of the integer product, so `cell n x y = ((x * y / B^(n-1)) % B) % p` equals the exact inner product in `M = ZMod (2^31 - 1)`.
- `P11/Certificate.lean:33-50` (`certified`) proves `valid n a b = true → (matrix n a).det ≠ 0` by checking `matrix n a * C = 1` over `M`.
- `P11/Chunk.lean:6-26` partitions the three larger matrices (`319`, `209`, `119`) into bands of at most 8 rows (`slice0`, `slice8`, ...), proving each band via `decide +kernel` and chaining them with `plus` and `endBand`.
- Independently inspecting `#print axioms` confirms that every `slice*` theorem uses `[propext]` only, and all four `nonzero` theorems (`D.nonzero`, `Trace.nonzero`, `Helper.nonzero`, `Mask.nonzero`) depend strictly on `[propext, Classical.choice, Quot.sound]`. Peak local RSS on the largest file (`P11/D.lean`) was `4.55 GiB` (`81.86 s`, `0` swaps), complying with `AGENTS.md` resource discipline.

### 3.2 Open symbolic correspondence to Lean's matrices and to the Rust prover

The formal link between these four packed integer matrices and the matrices actually used by the prover remains **open at two distinct layers**:
1. **Packed tables → Lean symbolic matrices (open in `P11/Minors.lean:33-54`):** `Packed.dMinor` takes the `319^2 = 101,761` entry equalities `maskMatrix (artificial dTest) (select D.rows i) (select D.columns j) = algebraMap M F (matrix 319 D.lhs i j)` as an explicit hypothesis. Likewise, `Packed.three` takes all `119^2 = 14,161` trace entries, `209^2 = 43,681` helper entries, and `91^2 = 8,281` mask entries as three unproved hypotheses. I ran [p11_entries.py](p11_entries.py) independently against `docs/v2-128/lean/P11` and verified all `167,884` entries match the Python formulas, and I inspected `P10/Tests.lean`, `P10/Base.lean`, `P10/Transform.lean`, and `P11/Minors.lean` to confirm that `p11_entries.py` mirrors Lean's `test`, `dTest`, `vector`, and `cleared` definitions. That script is an external numerical cross-check (`p11_entries.py:3-4` states this explicitly), not a Lean proof.
2. **Lean symbolic matrices → Real Rust prover (open):** No source-to-model refinement theorem connects `ranks_joint_g` and `trace_guard_w24` in `f5w24_rank.rs` to Lean's `Concrete.jointMatrix`, `Concrete.maskMatrix`, `Concrete.helperMatrix`, `Concrete.maskW`, and `Concrete.traceMatrix`.

---

## 4. Audit of the Online Oracle Cache (`P11/Slots` through `P11/Online`)

### 4.1 Coverage of all `100,665,232` reserved public calls with online payloads

Yes, inside `Campaign.Seeded.Online` (`P11/Slots.lean` through `P11/Online.lean`), all `100,665,232` reserved public calls appear in the shared campaign cache with payloads built online from the running log:
- `Online.order : Event ≃ Fin (8 * widthAttempt)` (`Slots.lean:53-61`) bijectively enumerates all `8 × (3(2 · 2^21 - 1) + 245) = 100,665,232` public events in execution order (`C1` leaves-to-root, transcript `0..12`, `C2` leaves-to-root, transcript `13..199`, folded tree leaves-to-root, transcript `200..244`), matching `exactSlots` (`savedSlot i ↔ ∃ j, slot j = i`) and `1 + 100,665,232 + 151,520,064 = 252,185,297 ≤ 2^28`.
- `Online.draw` (`Draw.lean:39-46`) uses `Schedule.batch` with empty placeholders, and `unused` proves `(draw ...).input (slot j) x = none` for every `j : Event`.
- `Online.compile` (`Online.lean:23-33`) issues each payment as `.ask` on `publicInput.bytes`, followed by `.pay` on `draw` (yielding private `Coins`), followed by `Online.issue` (`Paths.lean:63-64`) which drives all `100,665,232` events in `order.symm` order via `Cache.drive` (`Cache.lean:56-61`).
- Active events (`next e c w l j = some b`, `PublicReads.lean:43-88`) build salted leaf inputs (`Leaves.lean:45-56`, with zero-padded inactive folded leaves), parent branch keys from the two child digests already recorded in `l` (`parent`), and transcript headers/roots/body words/stopping counters from `replies l i` (including the pinned Rust `8*k + 7` scan exit rule in `stops.scan`, matching `f5w24_verify.rs:147-151`, and running row 35 before the rank guard at `t = 224`, matching `f5w24_prover.rs:1853-1857`). Skipped events issue a dummy repeat read of `c.publicInput.bytes` (`askKey`) to keep the static query budget fixed.
- `Cache.recorded` (`Cache.lean:84-98`) and `Paths.retained` (`Paths.lean:66-72`) prove that every active public call is recorded in the post-call cache `h'` (`Kept h' k v`), all prior `Kept` pairs survive subsequent reads (`laterRead`) and subsequent payments (`laterPayment`), and for a published outcome every disclosed pair on the winning attempt's transcript and 21 opening paths (`disclose i s`, with folded location `u.1.val` matching `f_idx = u / 4`) agrees with `h'` while all non-disclosed positions are `none`.

### 4.2 Exact guarantee of `Online.many`, `Online.compose`, and `Online.owner` (not a zero-knowledge statement)

`Online.many` (`Online.lean:43-55`) is **not** a zero-knowledge theorem. It is a **private-derivation oracle-erasure (PRF-replacement) theorem**:
- In `Online.actual`, each payment hashes the 200 private derivation groups through the shared oracle `h` to produce `w : Coins`, and then executes `issue e w c` on the shared oracle using `c.arithmetic`.
- In `Online.fresh` (`Secret.ideal`), each payment replaces only `draw` with an independent uniform private tape `w ~ freshCoins e` (without mutating `base`), and then runs the **exact same `issue e w c`** with the **exact same `c.arithmetic`** against the **exact same background oracle `base x`**.
- `Online.many` proves `Close actual fresh (n * Secret.cost internal 200 (Strict.limit n q k p) radix)` (`≈ 2^(-132.356144)` at `n = k = p = 2^20, q = 2^96`), with no `B · h / U` prior-history blowup because the public calls are issued as `.ask` steps rather than programmed via `Retained.programmed`.

In particular, `Online.many` holds even if `c.arithmetic.body` outputs the witness in plaintext, because both `actual` and `fresh` leak the witness identically. Likewise, `Online.compose` and `Online.owner` (`Online.lean:59-70`) are triangle-inequality wrappers that assume `(sim : PMF View) (online : Close (fresh e μ t base) sim (n * Strict.loss))` as an unproved hypothesis without requiring `sim` to be witness-independent. My probe `p11_online_non_zk_witness_leak_probe` in [Referee/P11Probe.lean](lean/Referee/P11Probe.lean) instantiates both `Online.many` and `Online.owner` at the exact owner parameters `n = 2^20, q = 2^96, k = p = 2^20` with a concrete `Arithmetic` that writes a secret bit `b` directly into every `body` word and sets `sim := Online.fresh ...`, confirming that zero-knowledge for the online prover remains open until:
1. `Arithmetic` is instantiated with the real V2 payment computation (rather than arbitrary abstract functions);
2. `Outcome` is connected to the complete `65,372`-byte serialised proof including multiproof sibling packing and geometry inverse hints; and
3. a genuinely witness-independent simulator `sim` is constructed and proved within `n * Strict.loss` (plus any online RO-programming collision terms) of `Online.fresh` over a random oracle `base`.

---

## 5. Before-and-After Comparison and Joint Satisfiability Probes

### 5.1 Before-and-after comparison of Pass 11 claimed discharges

| Area | Before (Pass 10) | After (Pass 11) | Independent referee assessment |
|---|---|---|---|
| **Prover rank guard & `2176 a` elimination** (`v2_private_rank.py`, `P11/Rank`..`Campaign`) | 3-group `ranks_joint_g` (`[S_H ∪ S_D, D', K_H]`), no `det(g[27], g[28]) ≠ 0` check; `Seeded.many` bound `123.908399` bits (`n ≤ 61,504`). | 4-group `ranks_joint_g` (`[S_D, D', S_H, K_H]`) + `det(g[27], g[28]) ≠ 0`; `StrictRank.zeroLoss` proves `publicationLoss = 0` pointwise; `Seeded.Strict.many` proves `132.356144` bits (`n ≤ 21,474,836`); `0` proof-byte, verifier-ELF, or CU change; `+3.47%` interleaved prover median (`64/64` attempt 0). | **Genuine algebraic discharge of `2176 a` matching the new prover guard, proved at campaign scale only in the idealised independent-challenge model.** Real online-prover witness-independence and uniform publication probability for the 4-group guard remain open. |
| **Online `100,665,232`-slot public oracle cache** (`P11/Slots`..`Online`) | `Campaign.Seeded.many` dropped all `100,665,232` `savedSlot` calls via `privatePart`; `Retained.groupedAfter` covered 1 call only with factor `B · h / U`. | `Online.order` enumerates all `100,665,232` calls online; `Cache.recorded` / `Paths.retained` retain all active calls and published paths in the shared cache; `Online.many` proves `Close actual fresh (n C)` (`132.356144` bits, no `B · h / U` blowup); `Online.compose`/`owner` isolate `online`. | **Genuine discharge of online public-call cache retention and private-derivation replacement without prior-history blowup.** Not a zero-knowledge statement: `fresh` retains arbitrary witness-dependent `Arithmetic` and witness-independent simulation (`online`) remains open. |
| **`D`-only rank ceiling `320` & 4-group publication sufficiency** (`P11/Projection`..`Publication`) | `P9`/`P10` bounded `jointMatrix` rank (`509..510`) and proved 3-group publication (`> 0.9387089`) conditional on 3 minors (`119`, `209`, `91`). | `DOnly.upper` proves `rank(allMask) ≤ 320`; `DOnly.dimensions`/`enough`/`publication` prove `StrictRank.check = .inr (some i)` from 4 minors (`119`, `209`, `91`, `319`). | **Genuine pointwise algebraic reduction for the 4-group guard.** No polynomial degree bound or Schwartz-Zippel probability lower bound for the 4th (`319`) minor exists yet, so 4-group publication liveness remains unproved. |
| **Determinant certificates `319, 119, 209, 91`** (`P11/Digit`..`Minors`) | All three F9 minors (`119`, `209`, `91`) and the `319` `D`-minor unproved in Lean. | Kernel-checked base-`2^72` packed inverse certificates (`decide +kernel`, zero `native_decide`) prove nonzero determinants of all four packed numerical matrices (`4.55 GiB` max RSS, `0` swaps). | **Genuine kernel-light verification of four packed numerical determinants.** Symbolic entry correspondence to Lean's matrices (`P11/Minors.lean`, `167,884` entries) and source refinement to Rust remain open. |
| **F5, F6, ArkLib BCH+25** | Executable verifier, inverse public parser, concrete `Geometry`/`Codes D`, Lean 4.36 BCH+25 unification, spend semantics, SHA-256 collision margin, F6 metering, Rust/SBF refinement open. | Unchanged in Pass 11. | **Unchanged; all F5, F6, BCH+25, and refinement obligations remain open.** |

### 5.2 Joint satisfiability and boundary probes (`Referee/P11Probe.lean`)

I wrote and compiled six probes in [docs/v2-128/lean/Referee/P11Probe.lean](lean/Referee/P11Probe.lean):
- `p11_strict_rank_section_and_zeroLoss_probe` (`L125-L162`): jointly instantiates `StrictRank.determinantTest`, `StrictRank.joint`, `StrictRank.fullResponse` (arbitrary `η : F`), `StrictRank.zeroLoss`, and `StrictRank.stopped`.
- `p11_strict_campaign_and_exact_crossing_probe` (`L169-L216`): runs a 2-payment, 3-query adaptive `Calls` tree over a 2-element mixture in `Campaign.Seeded.Strict.many`, verifies `Strict.reduction`, `Strict.owner`, `Strict.largest` (`21,474,836` vs `21,474,837`), `2^20 * Strict.loss < dy 201`, and confirms `Schedule.privatePart` still drops a concrete leaf slot (`= none`).
- `p11_online_slots_cache_and_disclose_probe` (`L225-L261`): verifies `Online.count` (`100,665,232`, `≤ 2^28`), `Online.unused`, `Online.inactive`, `Online.parent`, and `Online.retained` (`Consistent` + prior `Kept` preservation).
- `p11_online_non_zk_witness_leak_probe` (`L267-L291`): constructs a concrete witness-leaking `Online.Arithmetic` embedding a secret bit `b` verbatim in `body`, instantiates `Online.many` and `Online.owner` at `n = 2^20, q = 2^96, k = p = 2^20` with `sim := Online.fresh ...`, proving directly in Lean that `Online.many` and `Online.owner` do not enforce witness-independence on their own.
- `p11_donly_dimension_and_publication_probe` (`L299-L327`): jointly instantiates `DOnly.upper` (`≤ 320`), `DOnly.dimensions` (`319`/`320`), `DOnly.enough` (`StrictRank.four`), and `DOnly.publication`.
- `p11_packed_determinants_and_open_correspondence_probe` (`L333-L357`): invokes `Packed.D.nonzero`, `Packed.Trace.nonzero`, `Packed.Helper.nonzero`, and `Packed.Mask.nonzero`, checks `319 * Packed.L^2 < Packed.B`, and witnesses a concrete `2 × 2` packed matrix over `M` with both its determinant and entry equalities proved directly in Lean.

All six probes compiled with exit `0`, zero warnings, zero swaps, and strictly `[propext, Classical.choice, Quot.sound]`.

---

## 6. Independent Compile Receipts

I compiled all 276 targets listed in [P11-receipts.tsv](lean/P11-receipts.tsv) sequentially in topological order into a clean `.olean` cache, followed by `Sound/FreshCampaign.lean`, `Referee/SoundGeometry.lean`, and `Referee/P11Probe.lean`, one file at a time under Lean 4.32.0 from `AspisFormal` using `/usr/bin/time -l lake env lean -j1 -M6144 --root=<lean-dir> -o <cache>/<mod>.olean <abs-file>` at base commit `a69f72fbc1e` (`v2-128-lean-ref9`). Every target exited `0` with `0` swaps and standard axioms only. Diffing my independent stdout of `P11/Audit.lean` against [P11-statements.txt](lean/P11-statements.txt) returned zero differences across all `360` declarations (`140` with `[Classical.choice, Quot.sound, propext]`, `119` with `[propext]`, `87` with `[Quot.sound, propext]`, `14` with no axioms, and `0` nonstandard axioms).

- **All 276 Pass 11 dependency + module targets (measured):** `276/276` exit `0`, `0` swaps, sum of wall times `885.19 s`, highest peak RSS `4,884,529,152` bytes (`4.55 GiB` on `P11/D.lean`).
- **All 28 new `P11/*.lean` targets (measured):** `28/28` exit `0`, `0` swaps, sum of wall times `190.36 s`, highest peak RSS `4,884,529,152` bytes (`4.55 GiB` on `P11/D.lean`).
- **Referee probe (`Referee/P11Probe.lean`, measured):** exit `0`, wall `2.69 s`, peak RSS `3,091,120,128` bytes (`2.88 GiB`), `0` swaps, axioms `[propext, Classical.choice, Quot.sound]` on all `6/6` probes.

| Target | Exit | Wall (s) | Peak RSS (bytes) | Swaps | `#print axioms` (union) |
|---|---:|---:|---:|---:|---|
| `docs/v2-128/lean/P11/Audit.lean` | `0` | `2.75` | `3,013,132,288` | `0` | `Classical.choice, Quot.sound, propext` (`360/360`) |
| `docs/v2-128/lean/P11/Cache.lean` | `0` | `2.47` | `3,061,923,840` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Campaign.lean` | `0` | `3.24` | `3,083,829,248` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Certificate.lean` | `0` | `2.35` | `2,936,389,632` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Chunk.lean` | `0` | `2.32` | `2,935,095,296` | `0` | `Quot.sound, propext` |
| `docs/v2-128/lean/P11/D.lean` | `0` | `81.86` | `4,884,529,152` | `0` | `Classical.choice, Quot.sound, propext` (`slice*`: `propext`) |
| `docs/v2-128/lean/P11/Digit.lean` | `0` | `2.60` | `2,956,984,320` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Dimension.lean` | `0` | `3.45` | `3,054,551,040` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Draw.lean` | `0` | `2.38` | `3,053,191,168` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Guard.lean` | `0` | `5.31` | `3,028,287,488` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Helper.lean` | `0` | `26.18` | `4,215,865,344` | `0` | `Classical.choice, Quot.sound, propext` (`slice*`: `propext`) |
| `docs/v2-128/lean/P11/Imaginary.lean` | `0` | `3.36` | `3,064,954,880` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Leaves.lean` | `0` | `2.46` | `3,061,645,312` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Mask.lean` | `0` | `4.45` | `3,397,550,080` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Minors.lean` | `0` | `2.38` | `3,046,293,504` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Numerics.lean` | `0` | `2.60` | `3,038,248,960` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Observation.lean` | `0` | `3.60` | `3,084,959,744` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Online.lean` | `0` | `2.53` | `3,073,441,792` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Paths.lean` | `0` | `2.46` | `3,062,644,736` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Payment.lean` | `0` | `3.02` | `3,087,253,504` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Projection.lean` | `0` | `3.49` | `3,058,139,136` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/PublicReads.lean` | `0` | `2.47` | `3,063,578,624` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Publication.lean` | `0` | `2.88` | `3,047,620,608` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Rank.lean` | `0` | `2.77` | `2,680,291,328` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Slots.lean` | `0` | `3.46` | `3,104,768,000` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Stopped.lean` | `0` | `2.82` | `3,052,388,352` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/P11/Trace.lean` | `0` | `7.71` | `3,587,211,264` | `0` | `Classical.choice, Quot.sound, propext` (`slice*`: `propext`) |
| `docs/v2-128/lean/P11/Transfer.lean` | `0` | `2.99` | `3,045,736,448` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Sound/FreshCampaign.lean` | `0` | `1.96` | `1,804,910,592` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/SoundGeometry.lean` | `0` | `5.24` | `2,860,580,864` | `0` | `Classical.choice, Quot.sound, propext` |
| `docs/v2-128/lean/Referee/P11Probe.lean` | `0` | `2.69` | `3,091,120,128` | `0` | `Classical.choice, Quot.sound, propext` (`6/6`) |

---

## 7. Classified Findings and Verdict

### 7.1 Findings summary

| ID | Classification | Scope | Citation | Finding |
|---|---|---|---|---|
| P11-PROVERa | **NOT AN ISSUE** | Prover 4-group rank guard, Lean match, ELF/CU/proof-size/timing evidence | `v2_private_rank.py:7-45`, `f5w24_rank.rs:34-36, 178-325`, `f5w24_prover.rs:1856-1860`, `lib.rs:73-76`, `P11/Rank.lean:10-18`, `P11/Guard.lean:15-28`, `p11-evidence/old.jsonl`, `p11-evidence/new.jsonl`, `v2-record-evidence/v2_record_matrix_strict.json` | The overlay modifies only prover-gated files (`#[cfg(feature = "prover")]`), matches `StrictRank.four ∧ StrictRank.basis` exactly, and is witness-independent on any fixed challenge tuple. Confirmed `65,372`-byte proofs, byte-identical SBF v3 verifier ELF (`26413556643c...`, `0` CU change on the 8 fixed record payments, peak `1,268,450` CU), `64/64` attempt-0 publications with `[319, 320, 510, 510]`, and `+3.47%` interleaved median prover time (`2,861.702` vs `2,765.733 ms`). |
| P11-2176a | **CONFIRMED** | Scope of `2176 a` elimination (independent-challenge model vs real prover) | `P11/Rank.lean:38-68`, `P11/Payment.lean:15-72`, `P11/Stopped.lean:27-51`, `P11/Campaign.lean:46-102`, `P11/Numerics.lean:10-61`, `P10/Groups.lean:76-78` | Exact recomputation confirms `132.356144` bits at `n = k = p = 2^20, q = 2^96` and exact crossing `n ≤ 21,474,836`. Pointwise `publicationLoss = 0` matches the new guard algebraically, but campaign-level elimination of `2176 a` (`Seeded.Strict.many`) holds only in the independent-challenge model where `Trial.Pool` is decoupled from commitments and all `100,665,232` `savedSlot` calls are omitted. |
| P11-PUBb | **CONFIRMED** | Publication-probability lower bound for the strengthened 4-group guard | `P11/Projection.lean:11-74`, `P11/Imaginary.lean:44-95`, `P11/Dimension.lean:85-105`, `P11/Publication.lean:15-78`, `LEAN-P11.md:85, 104` | `DOnly.upper` (`rank ≤ 320`) and `DOnly.publication` prove pointwise sufficiency of the four minors, but no uniform probability lower bound over the challenge distribution is proved for the 4-group guard (the 4th minor lacks a polynomial degree bound and Schwartz-Zippel bound; the `64/64` / `0.95427` figure is empirical on two fixtures). |
| P11-CERTa | **NOT AN ISSUE** | Kernel-light verification of packed determinants (`319`, `119`, `209`, `91`) | `P11/Digit.lean:8-100`, `P11/Certificate.lean:24-50`, `P11/Chunk.lean:6-26`, `P11/D.lean`, `P11/Trace.lean`, `P11/Helper.lean`, `P11/Mask.lean` | All four packed inverse certificates verify in the Lean kernel using `decide +kernel` over base-`2^72` integers (`319 · 2^62 < 2^72`), with zero `native_decide`, zero nonstandard axioms (`slice*`: `[propext]`; `nonzero`: `[propext, Classical.choice, Quot.sound]`), peak `4.55 GiB` RSS, and `0` swaps. |
| P11-CERTb | **CONFIRMED** | Open symbolic correspondence of the four determinant certificates | `P11/Minors.lean:33-54`, `p11_entries.py:1-5, 187-213`, `f5w24_rank.rs:178-325` | `Packed.dMinor` and `Packed.three` take all `167,884` entry equalities (`101,761 + 14,161 + 43,681 + 8,281`) to Lean's symbolic matrices as unproved hypotheses (checked only externally by `p11_entries.py`), and source-to-model correspondence between Lean's matrices and `f5w24_rank.rs` remains open. |
| P11-ONLINEa | **NOT AN ISSUE** | Online `100,665,232`-slot public cache and retention consistency | `P11/Slots.lean:10-61`, `P11/Draw.lean:39-54`, `P11/Leaves.lean:14-56`, `P11/PublicReads.lean:12-96`, `P11/Cache.lean:14-98`, `P11/Paths.lean:11-72` | All `100,665,232` reserved public calls appear in `Online`'s shared cache with online-computed leaf, parent, and transcript payloads (including the `8*k + 7` scan rule and row 35 before the rank guard), zero overlap with `Online.draw`, and proved retention of prior and published pairs. |
| P11-ONLINEb | **CONFIRMED** | `Online.many`/`compose`/`owner` is not a zero-knowledge statement | `P11/Online.lean:38-70`, `P11/Leaves.lean:39-43`, `Referee/P11Probe.lean:267-291` | `Online.many` proves private-derivation replacement (`Close actual fresh (n C)`) while keeping arbitrary witness-dependent `Arithmetic` in both experiments; `Online.compose`/`owner` assume `Close fresh sim (n L)` without even constraining `sim` to be witness-independent (demonstrated by `p11_online_non_zk_witness_leak_probe`). Witness-independent simulation of the online public interaction, instantiation of `Arithmetic` with the real payment computation, and correspondence to the `65,372`-byte serialised proof remain open. |

### 7.2 Verdict

**Now proved (kernel-checked in Lean 4.32.0 under `[propext, Classical.choice, Quot.sound]`):**
1. **Four-group rank guard and independent-challenge campaign bound (`P11/Rank`..`Campaign`):** `StrictRank.sectionD`, `fullResponse`, and `zeroLoss` prove pointwise zero publication loss (`publicationLoss = 0`, zero exceptional `η` roots) under `StrictRank.four ∧ StrictRank.basis`, matching `v2_private_rank.py` on fixed challenges; `Campaign.Seeded.Strict.many` and `Strict.Numerics` prove `132.356144` bits at `n = k = p = 2^20, q = 2^96` with exact crossing `n ≤ 21,474,836` in the independent-challenge model.
2. **Online `100,665,232`-slot cache retention and private-derivation erasure (`P11/Slots`..`Online`):** `Online.order`, `Cache.recorded`, `Paths.retained`, and `Online.many` place all `100,665,232` public leaf, parent, and transcript calls on the shared campaign oracle with online payloads and replace the 200 private derivation groups by fresh tapes within `n C` (`132.356144` bits) without a `B · h / U` prior-history blowup.
3. **`D`-only rank ceiling `320`, 4-group publication sufficiency, and four packed determinants (`P11/Projection`..`Minors`):** `DOnly.upper` proves `rank(allMask) ≤ 320`, `DOnly.publication` proves sufficiency of the four minors for `StrictRank.check`, and `Packed.{D,Trace,Helper,Mask}.nonzero` verify four packed numerical determinants (`319`, `119`, `209`, `91`) inside the Lean kernel without `native_decide`.

**Still remaining before >128-bit classical security for Aspis V2 is established:**
1. **Online zero-knowledge simulation (privacy):** Instantiate `Online.Arithmetic` with the real V2 payment computation, connect `Outcome` to the complete `65,372`-byte proof (including multiproof siblings and geometry hints), and construct a witness-independent simulator discharging `Close (Online.fresh ...) sim (n * Strict.loss + ε_RO)` over a random oracle `base`.
2. **Symbolic minor correspondence and 4-group publication liveness:** Prove the `167,884` entry equalities in `P11/Minors.lean` connecting the four packed tables to Lean's symbolic matrices, and construct the polynomial degree bound and Schwartz-Zippel probability lower bound for the `319 × 319` `D`-minor (establishing a uniform publication-probability lower bound for the strengthened 4-group guard).
3. **F5 soundness, F6 extraction cost, and source-to-model refinement:** Define a standalone executable verifier deriving `(Recorded, readCoins, Nodes, claims, stops)` from `(z, p, env, x)`, add inverse public-bytes parsing, construct concrete `Geometry` and `Codes D`, unify Lean 4.36 ArkLib BCH+25 with Lean 4.32, prove Poseidon2 spend semantics, address the SHA-256 collision margin (`J(2^128) > 1`), close F6 extraction cost metering, and prove source-to-model refinement to the compiled Rust prover and SBF v3 verifier and pool ELFs.
