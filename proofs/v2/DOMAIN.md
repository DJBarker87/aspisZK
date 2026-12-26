# Nineteen queries on a larger circle

We tested 4,194,304 query positions, eight times as many as in the [25-query run](BATCH.md). Each query still opens four circle values per column. We kept the two sets of powers for batching, all eight coordinates in the final sumcheck and the checked reciprocals.

| Signed LiteSVM run | Peak CU including settlement |
|---|---:|
| 25 queries, 84,923 bytes, diagnostic | 1,503,012 |
| 19 queries, 97,955 bytes, diagnostic | 1,369,009 |
| Fixed offsets for eight-way parent hashes | 1,365,923 |
| One pass over the line values | 1,339,577 |
| One pass over all 38 scalar coordinates | 1,335,921 |
| Fixed offsets and delayed field reductions | 1,316,269 |

The last four runs used the normal 1.4 million limit. We checked [all 40 receipts](terminal_domain.csv) against the program hashes and compared the eight payments byte for byte across the five builds. Each run covered SOL and SPL, transfers and withdrawals, and fees of 0 and 37. The remaining gap was 16,269 CU.

## Choosing the parameters

At multiplicity 3, counting the sampling term twice already exceeds 2⁻¹²⁸. At multiplicity 5 the proposed interpolation thresholds are 144,180 and 36,045. For a fixed set of at most 36,044 positions, the probability that all 19 distinct uniform queries land in the set is

    C(36044,19) / C(4194304,19) ≈ 2^(−130.395).

Run `python3 terminal_domain_screen.py` for the interpolation dimensions, list bounds and a sensitivity calculation with 160 decoder trials. Two sampling terms, the residual term and that illustrative decoder allowance give about 2^(−129.377). This excludes the semantic and hash terms. The semantic challenges still use four-coordinate values and the commitments use 32-byte hashes. The V2 attack-work target remains open.

## Cost and checks

We used six levels of eight children followed by two levels of four. The maximum sibling counts are 774, 774 and 681. The proof occupies 10,055 + 19 × 832 + 32 × 2,229 + 384 + 19 × 20 = 97,955 bytes. The prover evaluates more points and sends 13,032 additional bytes. We did not measure upload costs.

For the privacy checks we included the 19 queries and filled out the original 22-position arrays with three additional positions. These additional positions occur only in the prover checks. With the first available folded positions the prover rejected seeds 1 through 4 for the first SPL transfer. We retained this failed experiment. With the three positions spaced apart, both rank checks passed on the payment fixtures. We have not isolated the original rejection or proved a general rank bound.

For the combined pass we accumulated the 26 base coordinates and the twelve coordinates of the three K-valued openings together. For each of the four signed sums we kept five accumulators, four for the K weight and one for the scalar weight. We reconstructed the three K products after the loop. The later experiment collects equal terms before reduction. The local arithmetic comparison covered 2,048 sums of 19 products.

## Reproduction

Run `python3 terminal_domain_prepare.py NEW_DIRECTORY` to generate Rust sources from the pinned Git revision. The variants are in `work/domain`. Run `python3 terminal_domain_arithmetic.py` for the extra reduction check.

For the signed runs use a fresh scratch copy of the mixed 25-query build with the clean inputs from the terminal experiments. All builds and proof generation require a capped scope. The first command reproduces the rejected guard selection. Keep its SBF program for the second run.

```sh
bash terminal_domain.sh
bash terminal_domain_guard.sh
bash terminal_domain_oct.sh
bash terminal_domain_line.sh
bash terminal_domain_lanes.sh
bash terminal_domain_check.sh
bash terminal_domain_reduce.sh
bash terminal_domain_check.sh
python3 terminal_domain_results.py spaced fixed8 line lanes reduce
bash terminal_domain_reencode.sh
```

On both the combined and delayed-reduction builds the direct fold checks agreed on all eight host fixtures. Both rejected 64 individual byte changes. We also regenerated the SPL withdrawal with fee 37 using the block encoder. The statement and entire proof matched the original. The run including compilation and settlement took 39.82 seconds with peak RSS 1,055,512 KiB.
