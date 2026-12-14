# Two copy checks in the same proof

Several rows of the payment calculation use the same value. The prover supplies a column H so that the verifier can check that those copies agree. To repeat the check at a second pair of challenges we need a second column of helper values.

We used the 214 active positions in G for the second helper. The prover still needs space for the random values that hide the coefficients of the ten sumcheck polynomials. Each polynomial has 28 coefficients. We put 14 in each of two consecutive blocks of 16, leaving two positions free per block.

Our first choice, blocks 4 to 23, passed the joint rank test for the openings but failed the early trace test at all three trial points. Moving the last four blocks to 60 through 63 let us pass both tests. We count blocks from zero.

## Cost of the second check

We used the same [SPL withdrawal](fixtures-copy/withdrawal.bin) for all three measurements. The file contains a 1,948-byte public statement followed by a 100,907-byte proof.

| Calculation | Signed LiteSVM verification and settlement after staging |
|---|---:|
| Compute the row selectors separately for each check | Exhausted 1,400,000 CU |
| Reuse the selectors, tags and weights | 1,318,588 CU |
| Also evaluate the two halves of each polynomial separately | 1,263,868 CU |

All [eight signed payments](copy.csv) passed with a 1,299,999 CU limit. We tested transfers and withdrawals in SOL and SPL with fees of 0 and 37. The fee-paying SPL withdrawal cost the most. The SBF compiler reported 34 stack frame diagnostics, as in the previous experiment.

To see why the last change works, write each coefficient as a + vb, where a and b belong to the four-coordinate field K. Write the polynomial as A + vB. At a point x in K we can evaluate A(x) and B(x) separately. Each step of Horner’s rule then takes two multiplications in K. We keep all eight coordinates of the answer.

This saved 54,720 CU. The ten round challenges still lie in K. If we choose x outside K, multiplication by x mixes the two halves and we need a different calculation. The campaign bound also needs to account for hash collisions. We have yet to establish more than 128 bits of security.

## Reproduction

On a Linux build host with the pinned Rust toolchain run

```sh
./prepare_copy.sh /tmp/aspis-copy
cd /tmp/aspis-copy/source
bash review_copy.sh
bash copy_arithmetic.sh
```

The first check recomputes the transcript and the two terminal evaluations, checks the ranks and tries 20 changes to the proof. The second compares the optimized loop with ordinary field arithmetic on 4,096 polynomials.

For the signed simulations start with a fresh paired-theta workspace and an empty fixture cache. Run the scripts in this order under separate systemd scopes with swap disabled.

| Script | MemoryHigh / MemoryMax |
|---|---:|
| copy_pair.sh | 6 / 8 GiB |
| copy_shared.sh | 6 / 8 GiB |
| copy_validate.sh | 6 / 8 GiB |
| copy_fill.sh | 18 / 21 GiB |
| copy_short.sh | 6 / 8 GiB |
| copy_replay.sh | 6 / 8 GiB |

## A candidate for the ten round challenges

Can we keep the two short multiplications when the round point lies outside K? We tried adding one more coordinate to the point. Write the point as x + iy + u(z + iw) + vc, where v² = u and u² = 2 + i. Multiplication by vc shifts each pair of coordinates one place. Only the last pair needs the extra factor 2 + i.

We chose the following ranges so that each sum of products fits in a 64-bit unsigned integer before reduction. Here p = 2³¹ − 1.

* Take x and c modulo 2²⁹.
* Take y modulo 2³⁰ and add 2²⁹.
* Keep z and w unchanged.

Then x + max(y, p − y) ≤ p. The two other factors in the original calculation contribute at most 2p and the new terms contribute at most 3c < p. Even after adding the next polynomial coefficient, the sum is at most 4p² + p, below 2⁶⁴.

For a fresh uniform 256-bit block, reduce modulo p⁸ and use the first five base-p digits in that order. Each possible point has at most

    ⌈2²⁵⁶ / p⁸⌉ × p³ × 4 × 2 × 4

preimages. A nonzero polynomial of degree at most 27 fixed before the draw has at most 27 roots. Multiplying the preimage bound by 27 × 10 and dividing by 2²⁵⁶ gives less than 2⁻¹⁴¹ for these ten root tests alone.

[The arithmetic test](copy_sparse.py) agreed with generic field multiplication on 4,096 polynomials. The signed runs above still use points in K. Next we need to carry the extra coordinate through the prover, terminal constraints and opening weights and measure the complete transaction.

After running the two host checks above, run

```sh
python3 copy_sparse.py
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    cargo +1.94.1 run --locked --release -j2 -p aspis-r1-cost-probe \
    --features r1p-check,aspis --example copy_sparse
```
