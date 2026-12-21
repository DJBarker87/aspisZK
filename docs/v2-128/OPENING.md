# Opening the five-coordinate payment proof

The follow-up [arithmetic measurements](OPENING2.md) reduced the signed diagnostic withdrawal to 1,712,102 CU. The strict budget still fails; that page records the matched four-coordinate attribution and the retained overlays.

The signed SPL withdrawal with fee 37 used **1,775,500 CU** for verification and settlement after staging a **102,763-byte proof**, under a raised diagnostic budget. It exhausted the strict **1,299,999-CU** budget, leaving a gap of **475,501 CU**. The eight-payment matrix remains conditional on passing that withdrawal. These are LiteSVM fixture measurements with transaction signature verification enabled, eight field limbs, five coordinates per sumcheck challenge, 17 queries and no grinding.

## Proof format and checks

The compact proof has 102,039 bytes. The one-transaction representation adds a 724-byte certificate and geometry data, giving 102,763 bytes. The assertion in `opening_sbf.sh` concerns `verifier::PROOF_BYTES`, which is the compact length; `one_tx::format::PROOF_BYTES` is the complete length.

The native verifier accepted the complete withdrawal and transfer and rejected 247 mutations of each proof. The mutations include both halves of every terminal claim, changes to roots and opening data, truncation and a different public fee. A separate optimised arithmetic check compared 4,096 products against generic eight-limb multiplication, including four-coordinate and five-coordinate operands and boundary values. The proof hashes were unchanged by the optimisations.

The diagnostic withdrawal returned the expected 792-byte ASR8 data. The SPL vault, fee payout and destination balances were respectively 713,000, 54,000 and 273,000 token units. Marker creation and rejection of a second payment also passed, with protected state unchanged on replay. At the strict limit execution exhausted its budget, returned no data and left all protected accounts, including balances, unchanged. The [transaction records](opening-evidence/spl-diag.json) contain the full return data and logs; the [strict record](opening-evidence/spl-strict.json) contains the rollback check. The [CSV](opening.csv) distinguishes the failed strict run from the successful diagnostic run.

## Frames and arithmetic

The first five-coordinate SBF build emitted 41 frame diagnostics. The seven additions concerned `Prepared::from_point`, `terminal_point`, `composition_pair`, `PointWeights::mle_at`, the claim-array constructor within `read_state`, the Boolean copy audit and the unprojected Poseidon audit. Borrowing the claim arrays, decoding terminal values into a vector, splitting round evaluation, placing openings on the heap and reusing the final equality table removed the five additions on the verification path. Smaller heap-backed audit temporaries removed the other two. The final build emitted **34 diagnostics**, matching [COPY.md](COPY.md). Those inherited diagnostics remain; this count does not establish stack safety for every entry point.

The reference sampler in the new reader performed binary reduction of each 256-bit hash block. The existing optimised sampler computes the same base-p digits directly. Reusing it saved 1,233,540 CU on the same signed withdrawal. Specialising repeated multiplication by elements in K and by elements of the form a + vc, with c in M31, saved another 55,670 CU. The latter uses two K multiplications and two scalar products when the upper component has only one nonzero coordinate. Dense operands retain generic eight-limb multiplication.

| Implementation | Diagnostic verification and settlement CU |
|---|---:|
| Frame fixes, reference sampler | 3,064,710 |
| Existing fast sampler | 1,831,170 |
| Fast sampler and sparse multiplication | 1,775,500 |
| Alternative cached dense coefficients, rejected | 1,834,859 |

The cached dense-coefficient experiment was 3,689 CU slower than the sampler-only implementation. Its source remains in `opening_prepared.py` for reproducing that comparison; the reconstruction uses `opening_sparse.py`.

## Component measurements

A separate diagnostic ELF brackets the following sections with compute-unit logs. An empty bracket costs 213 CU, which has been subtracted below. Instrumentation changes code generation, so the components describe that ELF and are approximate guides to the uninstrumented cost. Its total, including two 32-product microbenchmarks, was 1,815,067 CU. The [profile CSV](opening-profile.csv) and [raw record](opening-evidence/profile.json) retain the measurements.

| Component | Measured diagnostic CU |
|---|---:|
| Generic eight-limb multiplication, 32 dependent iterations | 16,079 |
| Prepared dense multiplication, 32 dependent iterations | 15,386 |
| Ten five-coordinate Horner evaluations, including decoding | 96,140 |
| Shared terminal selector table | 44,328 |
| Poseidon terminal arithmetic | 144,629 |
| Packed payment constraints | 187,283 |
| Two copy checks using shared selectors and tag data | 275,006 |
| Combining the constraint values | 19,077 |
| Opening aggregation and query folds | 271,631 |
| Final opening-weight evaluation | 152,225 |
| Merkle authentication and SHA | 123,928 |

A second selector-table construction would cost approximately another 44,000 CU in this build. Both copy checks already share that table. The final opening check also reuses its equality table. The generic multiplication microbenchmark is about 502 CU per iteration, including loop and operand barriers.

Further reductions need arithmetic changes beyond the two retained optimisations. The ranges below are engineering estimates based on the measured component costs, with no demonstrated combined saving. They overlap where the same multiplication occurs in two proposed changes.

| Next change | Estimated saving, CU |
|---|---:|
| Reduce dense multiplication and scalar-dot canonical reductions, targeting a 20–30% reduction across the roughly 1.1 million CU arithmetic sections | 220,000–330,000 |
| Accumulate copy-tag scalar dots before reduction and contract common selector terms once | 40,000–70,000 |
| Prefactor common selectors in the packed payment constraints | 30,000–60,000 |
| Cache challenge powers and contract the mask and opening tensors with fewer dense products | 30,000–60,000 |

None of these estimates establishes that the remaining 475,501 CU can be recovered. The current measurements do not meet the requested budget.

## Reproduction and provenance

The overlays reconstruct the experimental Rust tree from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. All entries in [the source manifest](opening-sources.sha256) matched both the prepared host tree and a fresh reconstruction. [The artifact manifest](opening.sha256) records the ELF, signed runner, runner source and fixtures. [The overlay manifest](opening-overlay.sha256) records the scripts. The retained result was developed on branch `v2-128-cu`, with frame fixes in `3793301a372`, sampler reuse in `0ed4f79692a` and the retained arithmetic and evidence in `3b11991946f`.

From this directory reconstruct and check the native proofs with:

```sh
./prepare_opening.sh /unused/path/aspis-opening
bash /unused/path/aspis-opening/source/review_opening.sh
```

Use a dedicated Linux host for compilation and proof generation. The review script uses release builds, two Cargo jobs and a systemd scope with MemoryHigh=6G, MemoryMax=8G and MemorySwapMax=0. With an existing compact-fixture cache, the two native checks reuse those proofs. Without it, time is spent generating the proofs after compilation.

For the signed harness, use a new sibling of the prepared simulator workspace, retaining the existing simulator keys and cached fixtures. Copy the overlay scripts into that sibling and apply `opening_frames.py`, `opening_opt.py` and `opening_sparse.py` to the opening source, in that order. The recorded workspace was `/home/BUILD_USER/project-offloads/v2-smoke.Z4CgcQve/cu-opening-20261213`; its sibling `cu-profile-20261213` held the diagnostic source. Neither replaced the prepared tree.

Run each command below in its own scope with the same 6G/8G/zero-swap limits. Compilation is the expected heavy step in the first two commands; the last two reuse a fixture and run LiteSVM.

```sh
bash opening_sbf.sh final
bash opening_signed.sh ../copy17.DKkuLfpi
# Reuse the five-coordinate cache at final/stage2-fixtures.
bash opening_measure.sh final strict   # expected failure at 1,299,999 CU
bash opening_measure.sh final diag     # 2,000,000-CU diagnostic limit
```

The harness requires the external Pool, auxiliary ELFs, Rust 1.94.1, SBF tools v1.57 and LiteSVM 0.16.0 used by the earlier experiments. The runner signs the compute-budget instruction and enables signature verification. For profiling, copy the final source into another sibling, apply `opening_profile.py`, rebuild there and run the diagnostic withdrawal. Extract the table with `python3 opening_profile_results.py PROFILE_JSON`. The reference-sampler profile needed a 10,000,000-CU diagnostic budget to finish; the final profile fits the 2,000,000-CU diagnostic budget.

The final ELF SHA-256 is `42793aeb8b2aaf05faa82005674ab7cf99bd138c937cc9b3afdc68afeb547857`. The signed withdrawal proof SHA-256 is `1060df2d5ab16b2ae8b0250634b0534df4c899274e5ee983e530f125f655dd8b`. Full runner and fixture hashes are in the artifact manifest. No network transaction, deployment, wallet cleanup or Lean campaign was performed.

Target not yet established. The five-coordinate root-test calculation in [COPY.md](COPY.md) remains a component bound. Overall security still requires the commitment and collision bounds, campaign-level composition with adaptive transcript queries and repeated attempts, privacy at the wider opening points including retries, and the connection between the implemented verifier and those arguments.
