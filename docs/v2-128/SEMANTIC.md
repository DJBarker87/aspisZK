# Twelve wider challenges in the payment proof

We kept the 17 queries and changed the arithmetic in the ten rounds of sumcheck. The prover sends 28 coefficients in each round. Previously it sent four 32-bit words per coefficient and we supplied four zeros when timing the eight-word calculation. We now send all eight words. The extra 10 × 28 × 16 bytes bring the proof to **100,891 bytes**.

## Which calculations changed?

Write K for the four-coordinate field and E for its quadratic extension. For a point x in K¹⁰ we first calculate the payment constraints C(x) as before. To test that they vanish at every Boolean point, we weight each value by

    ∏ᵢ (1 − xᵢ + zᵢ(2xᵢ − 1)).

At a Boolean point each factor is either zᵢ or 1 − zᵢ. Summing the weighted values therefore gives the multilinear interpolation of the table of constraints at z. We now choose all ten coordinates of z in E.

We also choose μ and η in E. If h is the copy helper, a the indicator of an active copy row and M the original mask including its extra term, the expression we sum is

    M + η (C × ∏ᵢ (1 − xᵢ + zᵢ(2xᵢ − 1)) + μh + μ²(1 − a)h).

The prover can still fold the columns in K because the ten evaluation points chosen after the round messages remain in K. We interpolate the two K components of each round polynomial separately. The verifier reads each coefficient once, adds it to the boundary sum and stores it in the order needed for Horner evaluation.

For a separate check, write each wide challenge as b + vc with b and c in K. Replace v by a variable t in the expression inside the parentheses. The product of ten linear factors has degree at most ten in t. The two copy terms have degree at most two. We evaluate the previous terminal function at t = 0, …, 10 and interpolate at v. [The host check](semantic_wide.rs) also replays the challenge hashes, evaluates all ten round polynomials directly and checks the final masked value.

## Measurements

We ran [eight signed LiteSVM payments](semantic_wide.csv) with a limit of 1,299,999 CU. The fee-paying SPL withdrawal cost the most at **1,282,651 CU** including settlement after staging. That leaves 17,349 CU below our target. The same payment cost 1,274,126 CU in the [previous experiment](domain17.csv). The difference of 8,525 CU includes changes in the sampled query positions.

All eight proofs had nonzero upper halves in all 280 coefficients. The interpolation and round checks agreed on every proof. For each round we changed a bit in the upper half of the constant coefficient and separately set one limb to the modulus. The verifier rejected all 160 changes.

In the first SBF build we used 5,504 bytes of stack in the new evaluator. LiteSVM rejected that transaction. After combining decoding and summation we saw no frame diagnostic for that function. The 34 earlier SBF frame diagnostics remain.

## Security work still open

The masks in this experiment take values in K. They add nothing to the upper half of a coefficient. Use synthetic payments only. We need masking across both halves, wider challenges for the copy and constraint checks and the ten round evaluations, and a collision bound that supports the attack-work target. The earlier R1 results do not cover these changes.

## Reproduce the host check

From this directory run

```sh
./prepare_semantic_wide.sh /tmp/aspis-semantic-review
bash /tmp/aspis-semantic-review/source/review_semantic_wide.sh
```

The first command applies [the experimental changes](semantic_wide.py) to a fresh copy of the [17-query source](CHUNKS.md) and checks the changed files against [their hashes](semantic_wide.sha256). The second compiles the optimized verifier on Linux and checks the public SPL withdrawal fixture.

For the signed LiteSVM runs we used a separate copy of the 17-query build workspace with an empty fixture cache. Run `semantic_wide.sh` followed by `semantic_wide_matrix.sh` in that workspace. We used memory high and maximum limits of 6 and 8 GiB for the first run and 18 and 21 GiB for the two groups of proofs, with swap disabled.
