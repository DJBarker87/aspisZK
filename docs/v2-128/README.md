# 128-bit V2 feasibility experiments and design of record

The frozen [Aspis V2 design of record](V2-RECORD.md) uses binary SHA-256 Merkle trees over **`2²¹` leaf fibres per tree**, **`21` opening queries**, the hybrid decic challenge field `G = F[Y]/(Y² + 1)` with independent affine column batching (`G-aff`), simultaneous three-point out-of-domain sampling in `C(F) \ C(M)`, width-24 Plonky3 Poseidon2 commitments, and the protocol-preserving `opt8` SBF v3 verifier (`prepare_v2_record.sh`). Verification and pool settlement run in one Solana transaction after staging a **65,372-byte proof** (exact), peaking at **1,268,450 CU** on the strict signed eight-payment LiteSVM fixture matrix (**31,549 CU** headroom below `1,299,999` CU, measured) and **1,277,025 CU** (**22,974 CU** headroom, measured; estimated analytical ceiling `1,282,896` CU) when a worst-case `[347, 347, 307]`-sibling, `1,061`-parent query set runs on the heaviest settlement path combining a fee-37 SPL withdrawal, a root-history page rollover, and a prefunded nullifier marker account. Single-threaded Apple M3 Chrome proving finishes in **6.48 seconds** (**2.28 seconds** at 8 threads, `78.63` to `88.25` MiB linear memory, measured). All `8/8` strict signed payments, all `61/61` signed LiteSVM negative and rollover tests (closing every coverage item in [REVIEW-BINCU.md](REVIEW-BINCU.md) §5), `f5h_diff`, and all `672/672` native mutations on withdrawal and transfer pass with `34` SBF v3 frame diagnostics (zero in V2 or modified modules).

In the [exact-field model](PROOF128.md) the sum of the STARK/IOP error bounds per submission gives 133.546341 bits without grinding. The [owner’s 128-bit class target](V2-RECORD.md) counts SHA-256 binding at the generic birthday scale. The campaign upper bound reaches 1/2 at about 2^127.2 units counting all reads and 2^116.8 counting each submission once. Historical note identification depends on the [Poseidon2 assumptions](PROOF128.md#poseidon2-assumptions-and-generic-bounds) and an authenticated history. Applying the result to compiled verification and settlement still requires correspondence with the model and accounting for the shared hash log.

## Earlier feasibility stages (13 December 2026)

With the [byte-identical prover speed optimisations](SPEED.md) (`speed_opt.py` applied on top of Stage 5, adding 4-column SIMD128 M31/quintic LDE with half-multiplication butterflies, 4-way SIMD128 SHA-256 with fused leaf salts and inactive folded midstate precomputation, deeper 256-leaf pruned subtrees, native `std::thread::scope`, and cross-origin-isolated `SharedArrayBuffer` Web Workers), `F5H-A2T` finishes in **7.76 s** withdrawal (**7.82 s** transfer) in headless Chrome 149 on `BUILD_HOST` at 8 threads (down from 136.96 s, 17.7× faster; **12.39 s** at 4 threads) and **8.51 s** withdrawal (**8.63 s** transfer) in headless Chrome 158 on Apple M3 at 8 threads (**11.45 s** at 4 threads) at **87.56 MiB** peak linear memory, while `F5H-A4T` finishes in **8.64 s** on `BUILD_HOST` and **7.72 s** on Apple M3 at 8 threads (**84.50 MiB** linear, measured). Native x86_64 wall time drops to **4.75 s** (`F5H-A2T`, 44.34 MiB RSS) and **5.04 s** (`F5H-A4T`, 40.85 MiB RSS) at 8 threads, with all four proofs matching the baseline SHA-256 digests bit for bit and rejecting 544/544 mutations (measured). Target not yet established: overall classical security above 128 bits without grinding remains subject to the open obligations listed below.

With the [byte-identical prover memory reductions](RAM.md) (`ram_reduce.py --stage 5`, applied to `F5H-A4T` and `F5H-A2T` without altering the verifier, protocol, masking, or proof bytes), single-threaded native peak RSS on the fee-37 withdrawal drops from 3,871.76 MiB to **27.90 MiB** for `F5H-A4T` and from 4,895.69 MiB to **28.59 MiB** for `F5H-A2T` (measured), while single-threaded native wall time drops from 82.52 s to **40.48 s** (`F5H-A4T`) and from 83.98 s to **42.37 s** (`F5H-A2T`, measured). Under `wasm32-unknown-unknown` with the default 1 MiB stack, both unmodified provers trap on stack overflow at 257.06 MiB and unmodified `F5H-A2T` exhausts the 4 GiB address space at 3,846.69 MiB even with a 4 MiB stack; after Stage 5, both `F5H-A4T` and `F5H-A2T` run on the default 1 MiB stack at **27.00 MiB** (28,311,552 bytes) of peak linear memory in Node v26.13.1 (96.63 s and 100.03 s on withdrawal) and in headless Chromium 149 (136.96 s for `F5H-A2T`), producing SHA-256 digests identical to the baseline withdrawal and transfer proofs and passing 544/544 native mutations (measured). Target not yet established: overall classical security above 128 bits without grinding still requires closing the open obligations listed below.

With the [4-ary Merkle and sumcheck-trimmed hardened quintic implementation](ARITY.md) (`F5H-A4T`, adopting 12-level 4-ary SHA-256 trees and omitting one algebraically redundant coefficient from each semantic and opening-fold sumcheck round on top of `F5H`), all [eight signed LiteSVM payments](arity.csv) passed verification and pool settlement in one transaction under the strict 1,299,999-CU limit after staging a **73,458-byte proof** (−24,688 bytes, or −25.15% vs 8-ary `F5H`). The peak payment, the fee-37 SPL withdrawal, consumed **1,164,782 CU**, leaving **135,218 CU** below the 1,300,000-CU budget (+16,106 CU over `F5H`), with 34 verifier frame diagnostics, 48/48 signed negative and rollover tests passing, and 544/544 native mutations rejected on both fixtures. A validated minimum-size binary-tree configuration (`F5H-A2T`) further reduces the proof to **57,842 bytes** (−40,304 bytes, or −41.07%) at **1,241,977 CU** peak (**58,023 CU** headroom) while passing the same 8/8 strict matrix, 48/48 negative suite, 544/544 native mutations, and 34 verifier frame diagnostics; leaf salts remain unchanged at 32 bytes. Target not yet established: closing adaptive pre-OOD list binding, a V2 joint candidate-list bound for `C1`, effective V2 extraction, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive privacy simulation, and SHA-256 tree collision resistance above 2¹²⁸ remains open.

With the earlier 8-ary [hardened width-24 native quintic implementation](HARDEN.md) (`F5H`, `COLS = 30`, dual independent copy checks in F, three out-of-domain draws in F \ M, per-column M31 `trace_guard` and inactive balancing across all 27 base columns, and release-parity adapter and pool settlement checks), all [eight signed LiteSVM payments](f5h.csv) passed verification and pool settlement in one transaction under the strict 1,299,999-CU limit after staging a **98,146-byte proof**. The most expensive payment, the fee-37 SPL withdrawal, consumed **1,148,676 CU**, leaving **151,324 CU** below the 1,300,000-CU budget (+104,608 CU and +2,095 proof bytes over the unhardened Phase B baseline in [F5.md](F5.md)). All 48 signed LiteSVM negative and root-history rollover tests passed against the final hardened SBF v3 ELFs (34 verifier / 28 pool frame diagnostics, zero new overflows), and both host-native proofs verified on attempt 0 with joint `(H1, H2, D)` F-ranks `[336, 337, 337]`, 27×103 M31 `trace_guard_w24` ranks, and 465/465 mutations rejected. Target not yet established: closing adaptive pre-OOD list binding, a V2 joint candidate-list bound for `C1`, effective V2 extraction, shared-oracle adaptive transcript transport, accepted-run source refinement, a uniform rank-drop probability bound and adaptive privacy simulation, and SHA-256 tree collision resistance above 2¹²⁸ remains open.

With the earlier unhardened [integrated native quintic protocol over F = M[X]/(X⁵ − X − 6) and widened width-24 Plonky3 Poseidon2 semantic digest](F5.md) (`d = 10, c = 10, r = 14, R_F = 8, R_P = 22`), all [eight signed LiteSVM payments](f5w24.csv) passed verification and pool settlement in one transaction under the strict 1,299,999-CU limit after staging a **96,051-byte proof**. The most expensive width-24 payment, the fee-37 SPL withdrawal, consumed **1,044,068 CU**, leaving **255,932 CU** below the strict limit (+4,111 CU over the [width-16 native quintic measurement](f5.csv) at 1,039,957 CU and 95,659 bytes). Both host-native width-24 proofs verified on attempt 0 with the F-linear rank guard active, rejected all 390 mutations each, and both SBF v3 programs (`f5w24.so` at 34 frame diagnostics and `aspis_pool_w24.so` at 28) compiled with zero new overflows. Target not yet established: closing adaptive list binding, V2 copy candidate charges, effective extraction, shared-oracle transport, source refinement, joint adaptive privacy simulation and tree collision margin above 2¹²⁸ remains open.

Review correction ([REVIEW-F5.md](REVIEW-F5.md)): the Phase B cryptographic verifier, SBF ELFs and all eight strict signed LiteSVM CU measurements reproduce identically, but `r1_pool_adapter_w24.rs` and `pair_forest_w24.rs` omit `asset_id`, `deployment_domain`, `anchor_sequence`, registry/PDA/account-bounds, custody and root-history rollover checks from OPENING2/V1, and `f5w24_prover.rs` omits the per-column M31 trace rank guard over the 27 base columns.

With [complete five-coordinate opening proofs and the retained arithmetic optimisations](OPENING2.md), the signed SPL withdrawal with fee 37 used **1,712,102 CU** for verification and settlement after staging a **102,763-byte proof**, under a raised diagnostic budget. This saves 63,398 CU against the previous opening measurement. It exhausted the strict 1,299,999-CU limit, leaving a gap of 412,103 CU, or 442,103 CU to leave 30,000 CU headroom. Both complete native proofs passed and rejected 247 mutations each, with unchanged proof bytes and 34 SBF frame diagnostics. The eight-payment matrix remains conditional on passing this withdrawal.

With [two copy checks](COPY.md), the most expensive of [eight signed LiteSVM payments](copy.csv) used **1,263,868 CU** for verification and settlement after staging a **100,907-byte proof**. That leaves 36,132 CU below the target. The ten round challenges still use four coordinates.

With [two evaluations of the 29 payment constraints](THETA.md), we measured **1,297,540 CU** at peak for verification and settlement after staging a 100,907-byte proof. All eight signed LiteSVM payments passed. We still need to widen the copy and sumcheck challenges and address the hash collision bound.

With [both halves masked](WIDE-MASK.md), the most expensive of eight signed LiteSVM payments cost **1,294,765 CU** for verification and settlement after staging a **100,907-byte proof**. The remaining work includes the four-coordinate challenges, the collision bound and adaptive privacy. We have yet to establish over 128 bits of attack-work security.

With [twelve wider challenges](SEMANTIC.md) we measured **1,282,651 CU** at peak for verification and settlement after staging a 100,891-byte proof. All eight signed LiteSVM payments passed. In that earlier experiment we masked only the lower half of each coefficient.

The [17-query candidate](CHUNKS.md) peaked at **1,274,126 CU** for verification and settlement after staging a 96,411-byte proof. We ran eight signed payments in LiteSVM with a 1,299,999 CU limit. We used this version as the starting point for the wider challenges.

## Verify two public proofs

From this directory, with Git, Python 3, Rust 1.94.1 and a Linux user systemd session, run

```sh
./prepare_review_v2.sh /tmp/aspis-v2-review
bash /tmp/aspis-v2-review/source/review_v2.sh
```

Choose an unused output directory. The first command reconstructs the source from commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and the experimental changes here. The second checks source and fixture hashes, compiles the host verifier with the optimized Aspis features and checks a SOL transfer and an SPL withdrawal. On a clean build the two proofs verified and the verifier rejected 18 changes to the statements, proof lengths and individual bytes. This host check takes no wallet inputs. For the signed transaction results see [the 17-query measurements](domain17.csv).

## Earlier measurements


The [19-query run](DOMAIN.md) used 97,955 bytes and peaked at 1,335,921 CU including settlement.

The [wider query checks](BATCH.md) peaked at 1,503,012 CU in diagnostic LiteSVM. The lower figures below use four-coordinate query weights.

The [mixed tree follow-up](MIXED.md) reduced the signed 25-query proof to 84,423 bytes at a peak of 1,298,212 CU. The [factored eight-coordinate sumcheck](TERMINAL.md#factoring-the-eight-coordinate-calculation) peaked at 1,365,727 CU. See the [25-query experiments](ESTIMATES.md) and [mask selection proof](MASKS.md).

The initial binary tree with two SHA-256 calls per parent exceeded the 1,400,000 CU transaction limit on all eight fixtures. The 26-query baseline used 1,324,446 CU at peak. Reserve judgment on any full V2 design. These probes change isolated costs and leave the frozen R1 implementation untouched.

The [eight-way implementation](OCT.md) subsequently passed signed LiteSVM fixtures below 1.3 million CU using 32-byte digests.

See the [24 and 25 query follow-up](QUERY-SWEEP.md) for the smaller configurations.

## Terminal transactions

Correction. The original harness used synthetic signatures and disabled transaction signature verification. The signed eight-way follow-up enabled it. LiteSVM 0.16.0 ran ASC8 and ASQ8 with native SOL and SPL, transfer and withdrawal, fees 0 and 37. The same eight proof hashes recur across all nine variants. Upload costs are excluded. See [the 72 matched cases](results.csv). The peak uses a raised 2,000,000 CU diagnostic budget when the strict run failed. Every failure hit the strict CU limit. Successful transactions checked return data, balances, marker creation and unchanged state on rejected replay. The diagnostic budget is only for measurement.

|Probe|Strict passes|Peak CU|Change from base|
|---|---:|---:|---:|
|base|8/8|1,324,446|0|
|mixed|8/8|1,374,636|+50,190|
|field|0/8|1,449,283|+124,837|
|fast8|6/8|1,411,406|+86,960|
|lazy8|0/8|1,425,336|+100,890|
|shadow4|8/8|1,368,126|+43,680|
|shadow6|7/8|1,403,776|+79,330|
|hash|0/8|1,528,076|+203,630|
|both|0/8|1,652,913|+328,467|

The field probes replace polynomial evaluation in ten semantic rounds. They preserve the four-limb fixture values with opaque zero high coordinates. They do not change the actual challenge distribution, wire, terminal relation, or residual batching.

- Mixed multiplies an eight-limb accumulator by a four-limb challenge. This retains the small challenge space.
- Field uses WideExact multiplication. Fast8 uses precomputed coefficients and two partial reductions per dot product. Its fee-paying SPL transfer missed by 2,202 CU and withdrawal by 11,406 CU. Lazy8 delays canonicalization and was slower.
- Shadow4 and shadow6 add an extra evaluation alongside the original check. Their paired difference is 35,650 CU on every fixture. Substituting that difference into the baseline gives an estimated 1,360,096 CU peak with 39,904 CU left. This estimate excludes integration. Degree six does not contain the degree-four field. The six-limb inputs reuse fixture limbs for timing. A change would require a compatible tower, sampler, wire, prover and proof.
- Hash adds a second SHA-256 syscall with 82 input bytes per merged parent, retaining the original authentication and using zero extension bytes in the extra call. Both combines hash with field. Neither implements wider authenticated roots, sibling storage or a new transcript. Adding eight bytes to 1,060 sibling slots alone would add 8,480 bytes to the 65,991-byte proof.
- The statement hash is separate. Pinned Plonky3 0.6.1 Poseidon2 host medians were 489.71 ns at width 16 and 842.30 ns at width 24 across nine runs of 100,000 permutations. This measures host permutation time only. No wider sponge, note encoding, AIR, or on-chain Poseidon2 cost was tested.

## Security limits

For uniform distinct draws against a fixed bad support, the query term is C(13516,26)/C(524288,26), or 137.25192 bits. The original domain gives 124.26642. The earlier 150.27-bit estimate incorrectly held the support cap at 9557. Applying the multiplicity-three rule from V6OneFoldParameterAudit gives thresholds 54065 and 13517, list caps 143 and 141, and incidence 40. The changed constants require a new binding argument. See numeric.py.

The earlier 303,100-root semantic estimate omitted charges. See the [revised calculation](ESTIMATES.md#soundness-sensitivity). Eight M31 digest limbs allow only about 124 generic birthday bits. Neither limit was removed here. The original 22-position privacy guards remain. Seed 1 failed guard4 for the native fee withdrawal and seed 2 succeeded before this matrix was run. All 26 openings were verified. Full hiding, retry leakage, the hash assumptions, residual batching and campaign-level composition remain open.

Next test a compatible arithmetic tower and account for semantic hashing separately from tree authentication. Reassess the tree collision budget before paying for another syscall at every parent. None of these figures establishes 128-bit security or a worst-case CU bound.

## Reproduction and checks

The branch starts at 43efee80665356da7e07ca4cbb9617f7f1f01cbc. The build used a disposable review-cu-43efee8 source copy. The original semantic, one_tx and program entry files matched that revision by SHA-256. The baseline verifier hash matched the earlier doubled-domain run. The external gm-pqpin2-20261207 stage harness, Pool, auxiliary ELFs, tool cache and fixtures are required for the transaction matrix. They are not bundled here.

Use a dedicated Linux build host with an isolated scratch tree. The scripts rewrite scratch sources. Keep the original source in OFFLOADS/review-cu-43efee8. In the recorded layout OFFLOADS is the project-offloads directory under the build account. Copy these scripts into the scratch root alongside the workspace manifests.

1. Run q.py 26 then opt.py with Python 3. This doubles the domain and uses 4/3 reduction cadence and 32-lane unrolling. The prior domain check covered all 524,288 positions. Save the resulting crates/aspis-r1-cost-probe/src/r1_semantic.rs as sem.orig and programs/r1-cost-probe/src/lib.rs as lib.orig.
2. In the staged harness layout run native.py then retry.py. Build relayer_stage2 using Rust 1.94.1, release, r1p-check, and the stage/proofs/emission/r1-cost-probe manifest. Place the binary in the scratch root. Its recorded SHA-256 was 0231c581f1a54febe64c131631845c2b4ca64771c30d9ef6b156c81d9195d2fd. Reuse the matched full26/stage2-fixtures cache with fresh output names.
3. Run bash run.sh base mixed field fast8 lazy8 shadow4 shadow6 hash both using sBPF v3 tools v1.57. The script sets the aspis features. Each build emitted 34 frame diagnostics, also present on the baseline. Run python3 results.py . to validate and export the matrix. The recorded matrix reused compiled ELFs after restoring all eight cases from a single-case pilot.
4. Run python3 check.py > check.rs and compile with rustc -O -C overflow-checks=yes check.rs. Running the binary passed 10,000 cases per kernel against signed polynomial convolution including zero and maximum digits. The kernels use CM31[t] modulo t^n minus (2+i) for n equal to 2, 3 and 4. This differential check covers arithmetic only. Run cargo run --release --locked in poseidon for the independent host benchmark.

Build scopes used 6 GiB MemoryHigh, 8 GiB MemoryMax and zero swap allowance. No release replay, deployment, or change to the security contract.

Target not yet established.
