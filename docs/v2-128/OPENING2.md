# Five-coordinate arithmetic costs

The retained arithmetic changes reduced the signed SPL withdrawal with fee 37 from 1,775,500 to **1,712,102 CU**, including verification and settlement after staging. The strict 1,299,999-CU execution exhausted its budget and preserved protected state. The remaining gap is **412,103 CU**, or **442,103 CU** to leave the requested 30,000 CU headroom. The proof still has 102,763 bytes, five-coordinate round challenges, eight field limbs, 17 queries and the original checks. The eight-payment matrix remains conditional on passing this withdrawal.

The matched four-coordinate profile locates most of the increase in terminal arithmetic. The two copy checks, packed payment constraints and Poseidon terminal together add 382,415 CU. Opening aggregation and query folds differ by 34 CU, while the final opening weights add 42,144 CU. Moving the round points outside K changes the arithmetic throughout the terminal relation.

| Component | Four coordinates, CU | Five coordinates, CU | Difference, CU |
|---|---:|---:|---:|
| Selector table | 13,439 | 44,328 | 30,889 |
| Poseidon terminal | 44,922 | 144,629 | 99,707 |
| Packed payment constraints | 59,472 | 187,283 | 127,811 |
| Two copy checks | 120,109 | 275,006 | 154,897 |
| Constraint combination | 8,820 | 19,077 | 10,257 |
| Opening batching weights | 3,729 | 3,726 | −3 |
| Opening aggregation and query folds | 271,665 | 271,631 | −34 |
| Final opening weights | 110,081 | 152,225 | 42,144 |
| Merkle and SHA | 124,466 | 123,928 | −538 |
| Ten Horner rounds and decoding | 82,820 | 96,140 | 13,320 |

These are measurements from instrumented ELFs. The empty bracket cost was 210 CU in the four-coordinate build and 213 CU in the five-coordinate build, subtracted separately. Both round brackets surround the complete round-evaluation call, including decoding and its final canonical-value check. The four-coordinate transaction total was 1,271,432 CU; the five-coordinate total of 1,815,067 CU also includes two multiplication microbenchmarks. Instrumentation changes code generation, so the differences are component attribution rather than an exact decomposition of the uninstrumented 511,632-CU increase.

## Arithmetic measurements

Removing one redundant output fold from the existing dense kernel and using that kernel for squaring reduced the signed diagnostic withdrawal to 1,732,119 CU. Each unreduced output before this last fold is below 128p, so one fold and one conditional subtraction suffice. The comparison covered 12,000 dense products and squares, including K and five-coordinate operands and maximal limbs, against the retained original multiplication kernel.

Karatsuba at the outer quadratic extension gave 1,862,548 CU on the same signed proof, so it was rejected. The dense direct kernel already delays most reductions; reducing the number of base products by using three K multiplications introduced additional canonical additions and subtractions. This comparison concerns the measured SBF build.

Delaying canonical reduction across the small dense dots, scalar dots and copy-tag sums reduced the withdrawal to 1,717,117 CU. The dense accumulator folds each product to less than 2p per limb and permits 4,096 terms. The scalar accumulator folds after every four products. Differential checks covered 4,096 dot cases of varying lengths, including a 4,096-term maximal-limb case. Both complete native proofs passed at each step and rejected 247 mutations per proof, their bytes were unchanged, and each SBF build emitted 34 frame diagnostics. The [step CSV](opening2.csv) records retained and rejected variants.

## Factoring the terminal calculation

Packing the path and occupancy residuals before multiplying their common selectors, together with specialising the sparse point products in the final mask weights, saved another 5,015 CU. The packed path and occupancy calculations agreed with the previous expressions on 2,048 arbitrary E inputs. The native verification and mutation checks passed on both complete proofs, the bytes were unchanged, and the SBF build retained 34 frame diagnostics.

Accumulating each copy-pattern contraction in one dense dot was also tested. Including that change gave 1,717,965 CU, which was 5,863 CU slower than the retained subset, so the copy-pattern change was rejected. Reconstruction therefore applies `opening2_algebra.py --no-copy`. The source for the rejected comparison remains available through the script's default mode.

The opening query folds already batch their products before reduction. Both copy checks already share their selectors and tag data, and the final opening check already reuses the final equality table. The source inspection found no duplicated table whose removal could account for the remaining gap. The shared selector table is expanded using prepared five-coordinate factors before its rows are consumed.

## Remaining measured costs

The final diagnostic ELF gave the following components after subtracting its measured 211-CU empty bracket. Its transaction total, including the two multiplication microbenchmarks, was 1,749,630 CU. The [profile CSV](opening2-profile.csv) and [raw record](opening2-evidence/profile.json) retain the observations.

| Component | Final diagnostic CU |
|---|---:|
| Dense multiplication, 32 dependent iterations | 14,927 |
| Prepared multiplication, 32 dependent iterations | 14,268 |
| Selector table | 44,740 |
| Poseidon terminal | 133,299 |
| Packed payment constraints | 172,245 |
| Two copy checks | 254,274 |
| Constraint combination | 19,088 |
| Opening batching weights | 3,728 |
| Opening aggregation and query folds | 271,443 |
| Final opening weights | 144,672 |
| Merkle and SHA | 123,930 |
| Ten Horner rounds and decoding | 96,160 |

The dense multiplication benchmark fell from about 502 to 466 CU per iteration, including its loop and operand barriers. The arithmetic sections in this table, excluding batching-weight construction, total 1,135,921 CU. Recovering the 442,103-CU headroom gap through those sections alone would require a further reduction of about 39%. The measured changes do not establish such a reduction.

The next arithmetic experiment would accumulate signed convolution coefficients across an entire dense dot before reducing them, comparing bounded u64 blocks with u128 accumulators on SBF. The current dense dot still partially folds every product. The copy checks and final opening weights retain 398,946 CU between them, which gives their measured cost envelope; their attainable saving is unmeasured. The next algebra experiment would contract the schedule and public-digest selector tensors before multiplying terminal openings, within the 172,245-CU payment component. The 5,015-CU saving from packing path and occupancy residuals gives one measured comparison for this approach. Neither proposal justifies a forecast that the requested budget can be met.

Target not yet established. Besides the compute gap, [SECURITY128.md](SECURITY128.md) records the missing campaign, candidate/list, effective extraction, OOD sampler and binding, hash and source-refinement obligations. [MASK-FIVE.md](MASK-FIVE.md) records the failing sufficient hiding criterion. The OOD move to E with counter-based redraw was outside this arithmetic job and was not implemented.

## Reproduction

In a new copy of the COPY workspace, copy `opening_profile.py` and `opening2_copy_profile.py` from this directory, then apply the latter once. Build the SBF program with the same command as `opening_sbf.sh`, retaining COPY's proof-size assertion. Run `runner_wide` with signature verification enabled, `DIAG=1`, the retained simulator signer and the cached fee-37 SPL withdrawal. The measured source copy is `cu2-20261213/copy-profile`, a new sibling beneath the supplied build-host parent. The original prepared workspaces were retained. Each build and run used a 6/8 GiB systemd scope with swap disabled.

[The raw record](opening2-evidence/copy-profile.json), [CSV](opening2-attribution.csv) and `opening2_profile_results.py` retain the measurements and extraction. The five-coordinate comparison uses the existing [profile](opening-profile.csv) and its source brackets. No protocol parameter changed.

For the retained source, run the following on a Linux build host:

```sh
bash prepare_opening2.sh /unused/path/opening2
# Reuse the complete compact-fixture cache when available.
bash /unused/path/opening2/source/review_opening2.sh
```

The preparation script reconstructs the pinned Rust base and all prior opening overlays, checks the prior source manifest, then applies `opening2_arithmetic.py`, `opening2_dots.py` and `opening2_algebra.py --no-copy`, in that order. It copies the three differential examples and checks [the final source manifest](opening2-sources.sha256). A separate local reconstruction matched all 55 entries on the build host; [the check log](opening2-evidence/host-reconstruction.log) records that comparison. The native review script uses release optimisation, three jobs, 6/8 GiB limits and no swap. It generates proofs sequentially if the two compact fixtures are absent.

For signed measurements, apply those same three overlays once in a new sibling of the original opening workspace, retain its simulator keys and fixture cache, and use `opening_sbf.sh packed`. Copy the cached `stage2-fixtures` link into `packed/` and use the supplied signed `opening_runner` with `opening_measure.sh packed diag` or `opening_measure.sh packed strict`, each in a capped scope. The strict measurement writes an empty successful-row list and one rejection, so the older measurement script's successful-row assertion exits with status 1. [The strict record](opening2-evidence/spl-strict.json) reports 1,299,999 CU, empty return data and `protected_state_unchanged=true`. Compilation was the expected heavy step; the cached native checks and signed LiteSVM runs used no new proof generation.

The final workspaces are `cu2-20261213` and `cu2-profile-20261213` under the supplied build-host parent. [The artifact manifest](opening2.sha256) pins the ELFs, signed runner, runner source and fixture files; [the overlay manifest](opening2-overlay.sha256) pins the scripts and examples. The final ELF SHA-256 is `4aa6d6b45439753985da2d6abef8be21ccd2192a282ac453cdaa667051c6d432`; the signed withdrawal proof remains `1060df2d5ab16b2ae8b0250634b0534df4c899274e5ee983e530f125f655dd8b`. The source base remains `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, on branch `v2-128-cu2`. The attribution and arithmetic milestones are commits `027ff5c2bb0` and `6c4e55def1a`. No Lean campaign, deployment, network transaction or key cleanup ran.
