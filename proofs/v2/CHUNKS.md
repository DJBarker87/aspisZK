# Encoding the larger domains

For 17 queries we evaluate each column at 67,108,864 points. Storing the results for all 26 base columns and three four-coordinate columns would require 9.5 GiB before allocating space for the trees, salts or folded values.

Instead we encode 262,144 fibres at a time. Each fibre contains four points. For the first commitment, 26 base columns and one four-coordinate column occupy 120 MiB per block. For the second commitment, two four-coordinate columns occupy 32 MiB. We hash the leaves in their original order, using the global index to look up each salt. We retain the coefficients, salts and trees so we can open a fibre after sampling the queries.

The recursive evaluator reads entry floor(j/2) in the next level. At depth k a block starting at index s therefore starts at s/2ᵏ. There are eight levels, and the block length is a multiple of 256. Each block starts and ends on a boundary at every level. For the sampled positions we recompute the four channels directly from the coefficients and apply the inverse circle transform.

## Signed results

| Configuration | Proof bytes | Peak CU | CU below 1.3 million |
|---|---:|---:|---:|
| [18 queries](domain18.csv) | 96,783 | 1,298,505 | 1,495 |
| [17 queries](domain17.csv) | 96,411 | 1,274,126 | 25,874 |

We ran transfers and withdrawals for SOL and SPL, each with fees of 0 and 37. In both configurations the SPL withdrawal with fee 37 cost the most. The measurements include the pool and verifier after proof upload. We first used a 1.4 million CU limit. We then signed again with the limit set to 1,299,999 CU and checked that the program and proof bytes matched. In each configuration the host agreed with the direct calculation of the folds on all eight proofs and rejected 64 byte changes.

The 17-query withdrawal with fee 37 took 182.27 seconds including compilation, proof generation and settlement. Peak process RSS was 4,172,296 KiB. The SBF builds still emitted 34 frame diagnostics each. These are fixture measurements. We kept the four-coordinate semantic inputs and 32-byte hashes. For the remaining security work see [the sensitivity calculations](ESTIMATES.md#soundness-sensitivity).

## Checks

We compared the entire SPL withdrawal with fee 37 for the 19-query case against the earlier unblocked encoder. The statement and proof were byte-identical. For the larger domains the verifier checks the recomputed openings against their original roots.

Run `python3 -B terminal_domain_layouts.py NEW_DIRECTORY` to reproduce [the layout checks](terminal_domain_layouts.csv). The script checks every entry in both factor tables against direct exponentiation. It constructs a set of positions attaining each authentication capacity and also checks random sets, including the folded indices. The final source files for the reduction variant are listed in [the 18-query manifest](domain18.sha256) and [the 17-query manifest](domain17.sha256).

| Queries | Positions | Fanout from leaves | Interpolation multiplicity | Fixed-support sampling exponent | Proof bytes |
|---:|---:|---|---:|---:|---:|
| 19 | 4,194,304 | six levels of 8, two of 4 | 5 | 130.39 | 97,955 |
| 18 | 8,388,608 | seven levels of 8, one of 4 | 5 | 132.53 | 96,783 |
| 17 | 16,777,216 | eight levels of 8 | 5 | 133.67 | 96,411 |

The exponents are −log₂ of the probability that all queries hit one fixed set of the proposed maximum size. Run `python3 terminal_domain_screen.py` for the list bounds and assumptions. These figures concern only sampling.

## Reproduction

Use a separate scratch copy of the mixed 25-query workspace per configuration, with the four clean inputs for the terminal experiment. Use a capped build scope with swap disabled. The default harness generates all eight payments sequentially. The two alternatives below use separate workspaces.

```sh
COUNT=18 PLAN=33333332 bash terminal_domain_wide.sh
COUNT=18 bash terminal_domain_replay.sh
```

```sh
COUNT=17 PLAN=33333333 bash terminal_domain_wide.sh
COUNT=17 bash terminal_domain_replay.sh
```

For the 18-query measurements we generated the four SOL proofs concurrently using `terminal_domain_native.sh` during SPL proving. For 17 queries we ran the first command with `PEAK_ONLY=1` and then `bash terminal_domain_fill.sh` to generate the other seven proofs in two groups before replay. We used 6/8 GiB high/maximum limits for single builds, 13/16 GiB for the four SOL proofs and 18/21 GiB for the 17-query groups. Each transaction used a signed compute budget. The separate replay uses the same proof and program bytes with a lower signed limit.
