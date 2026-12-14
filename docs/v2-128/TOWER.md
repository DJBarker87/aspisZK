# Arithmetic fields for the V2 verifier

The smaller fields reduce the cost of multiplication, but neither contains the four-coordinate field used by the committed masks, copy helpers and OOD sampler. In the SBF diagnostic, multiplication cost 217 CU in a sparse quintic, 381 CU in the sextic and 491 CU in the current eight-coordinate field. A cost model calibrated on COPY predicts about 1.34 million CU for the quintic and 1.60 million CU for the sextic, with a 113,000-CU error when tested against the existing eight-coordinate withdrawal. Those estimates neither establish the 1,270,000-CU headroom objective nor describe a complete replacement protocol.

I recommend retaining the current tower for the present parameter set. A smaller field would require redesigning the K-valued commitments and paired checks before an integrated CU comparison would be meaningful. The quintic has the lower measured arithmetic cost, while the sextic preserves CM31 and gives more room in the conditional OOD calculation. Both require more than an arithmetic substitution.

## Fields in the current calculation

Write p = 2³¹ − 1, M = Fₚ, C = M[i]/(i² + 1), K = C[u]/(u² − (2+i)) and E = K[v]/(v² − u). Their degrees over M are 1, 2, 4 and 8. All source locations below refer to the reconstructed experimental tree authenticated by [opening2-sources.sha256](opening2-sources.sha256); they are not claims about a different release tree.

| Object | Current field and reason | Source location |
|---|---|---|
| First 26 committed columns | M; the encoder stores base-field words | `crates/aspis-r1-cost-probe/src/host_commitment.rs:342–372` |
| Three other committed columns | K; the encoder stores four limbs and rejects nonzero higher coordinates | `host_commitment.rs:351–388` |
| Encoding domain and fold geometry | Circle points with coordinates in M; the larger challenge field does not define the committed domain | `host_commitment.rs:6–7,192–198` |
| Mask randomness | D, G and helper padding are K-valued. The two halves D + vG provide E-valued sumcheck masking; witness-column noise remains in the base columns | `crates/aspis-r1-cost-probe/src/prover.rs:2011–2042`; `crates/aspis-statement/src/pool_v1/point_terminal.rs:1393` |
| Copy helpers and payment batching | Two K challenge pairs are extracted from E. The verifier evaluates both checks and combines their results using 1 and v | `point_terminal.rs:1249–1309,1387–1389` |
| Sumcheck round values and terminal claims | E; the round point has five restricted M coordinates, and the resulting values occupy all eight coordinates | `crates/aspis-r1-cost-probe/src/point_verify.rs:24–49` |
| Opening polynomials, folded values and final message | E; opening aggregation also retains specialised K and M products | `crates/aspis-r1-cost-probe/src/one_tx.rs:3530–3688`; `crates/aspis-r1-cost-probe/src/compact.rs:35–47` |
| OOD points | Circle coordinates in K, from a K parameter. The circle helper explicitly distinguishes the CM31 subfield | `crates/aspis-r1-cost-probe/src/sampler.rs:58–64,194–202`; `crates/aspis-core/src/circle.rs:9–13,55–64` |
| Semantic hash | Poseidon2 over M, width 16, with eight M digest limbs. Changing the extension leaves this digest range unchanged | `crates/aspis-statement/src/poseidon2.rs:56–63` |
| Prepared arithmetic and split residuals | Explicit K components, the relation v² = u, and the decomposition of E into two K coordinates | `crates/aspis-statement/src/pool_v1/point_field.rs:3–21`; `one_tx.rs:3530–3543,3654` |

The field K is an implementation choice for randomness, helpers and OOD challenges, rather than a necessary degree for every Circle STARK. Replacing K would nevertheless change the present commitments, masking argument, samplers, paired tests and specialised opening kernels. In particular, the fact that the encoding domain lies in M does not permit discarding K-valued committed coefficients.

A finite field Fₚᵈ contains Fₚᵃ exactly when a divides d. Consequently, preserving K and exceeding 150 field bits requires at least eight limbs. The compositum of K and Fₚ⁵ has degree 20; the compositum of K and Fₚ⁶ has degree 12. Keeping K in a separate Rust type does not define multiplication between K and an incompatible candidate field.

Every polynomial X⁵ − c over M is reducible: exponentiation by five permutes M× because gcd(5,p−1) = 1, so c has a fifth root, including c = 0 separately. I instead measured M[X]/(X⁵ − X − 6). Exact polynomial arithmetic verified the Rabin irreducibility criterion for this quintic and for X²ⁿ − 4Xⁿ + 5 at n = 2, 3, 4 and 6. The latter polynomials arise by eliminating i from tⁿ = 2+i. The sextic is C[t]/(t³−(2+i)); the twelve-limb comparison is C[t]/(t⁶−(2+i)), containing K through u = t³. The current E is C[v]/(v⁴−(2+i)), with its stored pairs in a different order. [The receipt](tower-evidence/irreducibility.json) records the polynomials and exact tests.

## Measured arithmetic

These are median CU per operation across three deterministic inputs, each with 128 iterations, after subtracting the measured 210-CU empty bracket. Loop and operand barriers remain included. Reduction means reducing one whole vector of arbitrary integers below p² to canonical limbs. A dot term includes product accumulation and amortised final reduction; E uses the retained partial-product accumulator, while the other rows accumulate canonical products. The dot rows therefore compare the actual diagnostic implementations, with their different reduction schedules.

| Field | Multiply | Square | Add | Canonical reduction | Dot term |
|---|---:|---:|---:|---:|---:|
| M | 23.05 | 19.04 | 18.05 | 8.14 | 33.13 |
| C | 79.11 | 47.23 | 27.08 | 10.27 | 91.25 |
| K | 130.13 | 98.06 | 45.12 | 14.41 | 168.38 |
| Quintic | 217.14 | 162.09 | 54.16 | 17.49 | 263.48 |
| Sextic | 381.15 | 315.09 | 63.19 | 21.57 | 429.56 |
| E | 491.20 | 345.13 | 94.26 | 30.89 | 606.73 |
| Twelve limbs | 1,366.18 | 1,157.19 | 131.65 | 46.51 | 1,582.16 |

[The CSV](tower-evidence/microbench.csv) retains every observation, the scalar-product measurements and the separate barrier controls. Multiplication and squaring in M, C, K and E use the existing library kernels, including the retained OPENING2 arithmetic. Vector addition emits the canonical M31 addition formula in each limb. The candidate kernels use sparse polynomial reduction and delayed reduction of groups of at most four base products. For the quintic, retaining partially reduced convolution coefficients until the final five outputs reduced multiplication from approximately 323 to 217 CU. All such groups fit in u64 because 4(p−1)² < 2⁶⁴; the remaining small-coefficient combinations are reduced before multiplication resumes.

The independent signed polynomial convolution passed 10,000 products, squares, additions and reductions per candidate, including zero and maximal limbs. A separate check of the actual core types passed 10,000 products, squares and additions each for M, C, K and E. These are arithmetic tests, not security proofs. SBF code generation also depends on surrounding code: adding the twelve-limb diagnostic changed the measured E addition from about 87 to 94 CU. The published table uses the final combined ELF throughout.

## Withdrawal cost model

[The native census](tower-evidence/counts.csv) records top-level field operations inside the same component brackets used in OPENING2. Nested operations are excluded, so an E multiplication is not also charged as its internal K products. Both complete native withdrawals accepted. [The source-loop counts](tower-evidence/source-loop-counts.csv) also record the raw Horner and opening contractions. The census includes, for the E verification, 755 ordinary E multiplications, 213 E squares and 348 prepared products, alongside scalar products and dots. These whole-verification counts include operations outside the six sections modelled below.

I model the selector, Poseidon terminal, packed payment, two copy checks, constraint combination and final opening weights. For each section the script multiplies its own operation counts by the measured primitive costs after subtracting its field's barrier control. Prepared and mixed extension products use a dense-product proxy; addition is also the proxy for subtraction and doubling. COPY's measured sum for these sections is 356,843 CU. Dividing by its primitive score gives a single fitted factor of 1.341277. The remaining 907,025 CU is held fixed, including settlement, parsing, hashes, opening folds, batching and Horner decoding. Those sections contain specialised raw-limb kernels that the public-method census does not fully count.

The resulting prediction for E is 1,824,963 CU, against the measured uninstrumented 1,712,102 CU, an excess of 112,861 CU or 6.59%. COPY predicts 1,263,868 CU by construction; its zero error is a fitted baseline, not an independent validation. [The component CSV](tower-evidence/model-components.csv) exposes the mismatch, particularly in copy checks and final weights. Horner has 270 specialised multiply-add steps in each build, implemented as two K halves in COPY and five-coordinate products in E; its measured increase of 13,340 CU remains outside the modelled sections. Opening folds differ by only 222 CU in the final matched profiles and remain fixed in the estimate.

The candidate estimates reprice E operations in those six sections while retaining K operations and all other costs. They are conditional arithmetic comparisons: neither smaller field permits those retained K operations in a complete verifier. The observed 112,861-CU calibration error is a minimum sensitivity scale, not a confidence interval or an integration allowance. It is large enough to prevent deciding whether the quintic could meet the headroom objective after a redesign. The common twelve-limb extension is substantially more expensive in these kernels.

## Security and wire size

The new `--field p5`, `--field p6`, `--field e` and `--field p12` modes in [security128.py](security128.py) write separate exact-rational reports. Running without `--field` produces all five original output files byte for byte. The hypothetical full-field round cap is 270⌈2²⁵⁶/pᵈ⌉/2²⁵⁶. The OOD screen retains the existing two-draw, 29-column, 1,336-candidate factor and degree 2,046. Opening γ, κ, the two folds and final batching retain their existing degree caps. The 256-bit input limits the largest-atom exponent to at most 256, including in the twelve-limb field.

| Hypothetical full-field draw | Ten round tests, bits | OOD union screen, bits | Opening γ, bits | Two-support query term, bits |
|---|---:|---:|---:|---:|
| Quintic | 146.923 | 127.760 | 150.193 | 132.665 |
| Sextic | 177.923 | 158.760 | 181.193 | 132.665 |
| Eight limbs | 239.918 | 220.754 | 243.187 | 132.665 |
| Twelve limbs | 247.923 | 228.760 | 251.193 | 132.665 |

These calculations assume the stated polynomials and candidate lists are fixed before sampling. They do not transport the present protocol to a different field. In particular, the quintic's conservative OOD screen remains below 128 bits. The current restricted five-coordinate round draw remains at 141.918 bits. With the actual K-valued OOD sampler unchanged, the ordinary OOD union screen remains 96.760 bits and fallback exposure remains 61 bits in every comparison. The separately running sampler and masking repairs are outside this snapshot. Existing paired-K payment/copy calculations and the split-residual argument are marked incompatible for degrees five and six, rather than assigning those arguments a larger field automatically.

The stored proof contains 556 E elements: one mask sum, 280 sumcheck coefficients, 116 terminal claims, one inactive claim, fourteen opening coefficients, 64 final values, 68 folded query values and twelve certificate values. The other bytes comprise 262 K values, 1,768 M values, 340 bytes of geometry, 1,632 bytes of salts, 71,488 bytes of sibling slots, 96 root bytes and 151 header/framing bytes. The sum is exactly 102,763 bytes. The count follows `r1_wire.rs:39–46`, `compact.rs:35–51` and `one_tx.rs:607–608,3477–3496`. [wire.csv](tower-evidence/wire.csv) gives the element-width calculation. Replacing K-valued commitments or widening OOD endpoint encodings would add further format changes.

## Decision

“Contains” in this table concerns the lower fields M, C and K required by the current commitments and helpers. The twelve-limb field contains those lower fields, but has degree three over K and does not preserve the old quadratic E decomposition.

| Candidate | Contains needed lower fields? | Estimated withdrawal CU | Calibration error | Width-only proof bytes | Weakest field-dependent screen, bits | Implementation scope |
|---|---|---:|---:|---:|---:|---|
| Current E | Yes | 1,824,963; measured 1,712,102 | +112,861 CU | 102,763 | 61 with actual OOD sampler | Retain current source |
| M[X]/(X⁵−c) | No; reducible for every c | Undefined | Undefined | Undefined | Undefined | Reject defining polynomial |
| M[X]/(X⁵−X−6) | M only | 1,335,279, conditional | E check +112,861 CU | 96,091 | 127.760 | Replace K commitments/helpers, samplers, masks and paired checks as well as E arithmetic |
| C[t]/(t³−(2+i)) | M and C; lacks K | 1,596,147, conditional | E check +112,861 CU | 98,315 | 158.760 | Replace K commitments/helpers and their two-component batching; retain base circle domain |
| C[t]/(t⁶−(2+i)) | Yes; new cubic extension of K | 3,202,536, conditional | E check +112,861 CU | 111,659 | 228.760 | Replace E arithmetic, quadratic split kernels, wide wire format and residual argument |

A future tower change would touch `aspis-core` field arithmetic, circle/OOD APIs and transcript sampling; `aspis-statement` masking, copy helpers, selectors and terminal evaluation; and `aspis-r1-cost-probe` prover, host commitment encoding, weights, fast pairing, samplers, compact format and one-transaction verifier. The program's format assertions and transport size calculations would also change. No candidate protocol or parameter change was implemented here.

Target not yet established. Besides the measured CU gap, the remaining obligations include adaptive candidate/list binding, campaign composition and effective extraction, OOD binding and sampler correctness, adaptive masking and retry privacy, semantic hash and commitment collision assumptions, and accepted-run source refinement. Changing the extension does not enlarge the eight-M31-limb semantic digest or the SHA-256 authentication range.

## Evidence and reproduction

The arithmetic and census milestone is commit `d1af293bd15` on `v2-128-tower`, over pinned Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The new host sibling is `tower-20261213` under the supplied build-host parent. The prepared tree and simulator keys were retained. All builds and heavy runs used release optimisation, at most three Cargo jobs, MemoryHigh=6G, MemoryMax=8G and MemorySwapMax=0. The host had 54 GiB available at preflight; the concurrent Lean scope was left alone. Compilation was the expected heavy step; the native census reused cached proofs and generated none.

The final diagnostic ELF SHA-256 is `c24e1ab3559cd837d817bd4800c2db4a33bb533fd5f285fd991118393b86aac4`; the LiteSVM runner hash is `3ee8ea7792d6660b892ac3be1a580dc99e5f7d29b9c2da0449d1d637de8fe0df`. Exact program and driver sources, raw logs, source hashes, exit statuses, wall times, peak process RSS and swap counts are retained in [tower-evidence](tower-evidence/host-receipt.txt), authenticated by [tower.sha256](tower.sha256). The final SBF build took 1.07 seconds from cache, peaked at 177,284 KiB process RSS and exited zero; the initial changed dependency build peaked at 629,136 KiB and failed on a conversion helper before correction. Frame diagnostics in unused linked verifier code are retained on the host; the arithmetic entry completed all three LiteSVM inputs. These measurements establish no stack-safety claim for a payment verifier.

To reproduce, reconstruct the OPENING2 source using `prepare_opening2.sh` in a new host sibling, retain the cached fixtures and copy the prepared simulator's stage manifests and target caches into that sibling. Copy `tower.py`, `tower_bench.py`, `tower_counts.py` and `tower_core_check.py` there. `tower_bench.py ROOT EVIDENCE_DIRECTORY` writes the diagnostic entry and driver; `tower_counts.py ROOT` instruments only the disposable host source, and `tower_core_check.py ROOT` writes the core differential example. Build the diagnostic with the `opening_sbf.sh` Cargo command, using tools v1.57 and `--arch v3`. Build the stage `tower_bench` binary with `--release --locked --offline -j3 --features r1p-check,aspis-r1-cost-probe/aspis`, then pass the diagnostic ELF to that binary. The driver uses LiteSVM with fixed addresses and no network connection.

For COPY, use another disposable source copy of the retained COPY tree, provide `fixtures-copy/withdrawal.bin`, copy `opening_profile.py` and `opening2_copy_profile.py`, and run `tower_counts.py ROOT copy`. Build `tower_copy` with the native `r1p-check,aspis` features. For E, build `opening_fixture` with the same features and run it on the cached withdrawal after instrumentation. All commands must run in the capped scopes above. Locally, `python3 tower_results.py` regenerates the CSVs, and the four `security128.py --field … --out tower-evidence` commands regenerate the security reports. From this directory, `shasum -a 256 -c tower.sha256` checks the retained evidence. No Lean campaign, deployment, network transaction, wallet creation or key cleanup ran.
