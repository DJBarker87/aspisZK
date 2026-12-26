# Masking both halves of the sumcheck

Superseded for five-coordinate round points: [MASK-FIVE.md](MASK-FIVE.md) gives quotient rank four and a failing sufficient hiding guard; the rank-one single-column argument below applies to the earlier K-valued points.

In the [first eight-limb experiment](SEMANTIC.md) we wrote each coefficient as a + vb, with a and b in the four-coordinate field K. We added a random value to a. We left b unchanged.

The prover already commits to two columns of random values in K, called D and G. For each of the ten rounds we take 28 entries from D and 28 from G. We pair them to form the coefficients of a polynomial of degree at most 27. Write these ten polynomials as h₀ through h₉. The new mask is

    M(x) = h₀(x₀) + h₁(x₁) + … + h₉(x₉).

The prover sends the sum of M over the Boolean cube before drawing η. Each coordinate takes each of its two values 512 times, so the sum is

    512 × Σᵢ (hᵢ(0) + hᵢ(1)).

We now transmit both halves of this sum. That costs 16 bytes. The [previous proof](SEMANTIC.md) already had room for both halves of all 280 coefficients. We also had one evaluation per column in the opening argument. We changed the weights of that evaluation to use all ten coordinates. At the end of sumcheck the verifier uses the evaluations of D and G as the two halves of M.

## Which entries can we use?

The prover folds groups of four coefficients twice. Each group of sixteen therefore contributes one element of the eight-coordinate field to the final message. Suppose we change all sixteen entries to vary the mask. We may also change the final message. To hold that element fixed we have two equations over K.

We first tried taking the first 28 entries in each group of 32. In ten of the sixteen-entry blocks we had no spare entries. On a withdrawal fixture we lost twenty more degrees of freedom than intended.

Taking fourteen entries in each block left two spare. Leaving the last two spare failed the early trace check on three test points. We moved the spare entries to the beginning. For polynomial i, coefficient j now comes from index

    32i + 2 + j + 2 floor(j/14),     0 ≤ j < 28.

The verifier computes one weight for the first fourteen powers of xᵢ. For the second block it multiplies that weight by xᵢ¹⁴. We also removed multiplications by the zeroth power in the fold and power tables.

## Checking the available randomness

For fixed challenges and query positions we form a matrix over K with 1,024 columns, one for each coefficient in a single mask column. We include the seven opening weights, the twice-folded message, the original and folded query values and the two opening polynomials. We count two rows for each eight-coordinate value. We use the same matrix for D and G.

Let A be this matrix and B its restriction to the 744 spare columns. The space of changes to the 280 selected entries that preserve the observations has dimension

    280 − rank(A) + rank(B).

For a change to be possible, its image under A must lie in the column space of B. The number of independent conditions is therefore the difference of the ranks. One condition is unavoidable because we disclose the value of the mask at the final point. The [rank check](mask_rank.rs) tests for 279 remaining dimensions. Counting changes to the entries includes nine ways to redistribute constants between the ten polynomials without changing M.

| Layout | Rank of A | Rank of B | Dimensions |
|---|---:|---:|---:|
| First 28 of 32, one withdrawal | 293 | 272 | 259 |
| Last 14 of each 16, withdrawal | 293 | 292 | 279 |

The [prover](mask_guard.py) checks the ranks before publishing. It retains the trace and aggregate tests. For padding it searches the inactive rows for 94 independent columns instead of relying on the previous fixed selection. We replaced the previous final semantic rank test, which used the old masking polynomial. The earlier preliminary filters still run. These fixed-challenge calculations leave the adaptive privacy argument and the effect of retries open.

## Signed payments

We ran SOL and SPL transfers and withdrawals with fees of 0 and 37. All eight passed with a signed limit of 1,299,999 CU. The most expensive was the SPL withdrawal with fee 37 at **1,294,765 CU** including settlement after staging a 100,907-byte proof. On the [same eight proofs](mask_pair.csv), removing the multiplications by one saved 4,975 CU per transaction. The SBF compiler reported 34 frame diagnostics as in the previous experiment.

We got ranks 293 and 292 for all eight proofs. The prover used the shared basis for the folded queries. In the host review we evaluated the four folded rows individually. The verifier rejected all 160 changes to upper limbs.

## Reproduction

From this directory run

```sh
./prepare_mask_wide.sh /tmp/aspis-mask-review
bash /tmp/aspis-mask-review/source/review_mask_wide.sh
```

The first command reconstructs the source and checks the file hashes. The second builds the optimized Rust verifier on Linux, checks the withdrawal proof and repeats the rank calculation. It also checks the round messages, the terminal expression by interpolation and the packed field decoder at the modulus and word boundaries.

For signed measurements use a fresh copy of the twelve-challenge build workspace. Run `mask_wide.sh` followed by `mask_wide_matrix.sh`. The second script includes the optimized replay. We used memory high and maximum limits of 18 and 21 GiB for the matrix and 6 and 8 GiB for the other commands, with swap disabled.
