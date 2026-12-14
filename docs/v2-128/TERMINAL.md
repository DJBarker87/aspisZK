# Six or eight coordinates for the final sumcheck?

We tried both on the same eight signed LiteSVM payments. Each run included pool settlement after proof upload. The most expensive case in each run was an SPL withdrawal with fee 37.

| M31 coordinates per challenge | Peak CU | Difference from 1,300,000 |
|---:|---:|---:|
| 4 | 1,298,212 | −1,788 |
| 6 | 1,391,301 | +91,301 |
| 8 | 1,399,196 | +99,196 |

In each [matched case](terminal_compare.csv) we kept the public statement and the first 84,039 proof bytes identical. Only the final 384 bytes changed. We used 25 queries and the [mixed tree](MIXED.md) throughout.

## Why keep eight places in the arithmetic?

Write p = 2³¹ − 1. We already use the field K with p⁴ elements for the query weights. To do arithmetic with these weights in a larger field, we need a whole number of K coordinates. Two K coordinates take eight M31 limbs. A field with p⁶ elements cannot contain K because 4 does not divide 6.

We can still choose a challenge of the form (a,b,c,d,e,f,0,0) in the eight-limb field. With six free coordinates we have about 2¹⁸⁶ choices. We save work when we multiply by that challenge directly. Once we multiply two such values, we generally need all eight places to write down the result. This is why the six-coordinate version saved only 7,895 CU at peak.

For each of the seven draws we take the first six base-p digits of one 256-bit hash. For a fresh uniform block any particular challenge has probability at most ceil(2²⁵⁶/p⁶)/2²⁵⁶. For fixed nonzero discrepancies, one linear combination and six quadratic rounds give at most 1 + 6 × 2 possible roots counted across the draws. The resulting local bound is at most 13 × (1/p⁶ + 2⁻²⁵⁶). This calculation covers only the final sumcheck. The earlier semantic challenges, the Horner cost probe and the 32-byte digests remain as in the mixed experiment.

## Reproduction

Use a fresh copy of the mixed 25-query scratch build with the signed runners' inputs and the seed 1 and seed 2 generators. Run each build in a capped scope as described in AGENTS.md. In order, run

```sh
bash terminal.sh
bash terminal_fast.sh fast_e terminal_mul.py
bash terminal_fast.sh lazy_e terminal_lazy.py
bash terminal_fast.sh digits terminal_digits.py
bash terminal_fast.sh dots terminal_dots.py
python3 terminal_results.py terminal fast_e lazy_e digits dots
bash terminal_seed1.sh
bash terminal_six.sh
python3 terminal_compare.py ../rank25/pivot
bash terminal_check.sh ../rank25/pivot/stage2-fixtures
```

On [seed 2](terminal.csv) we used a diagnostic limit of 2 million CU for the first three eight-coordinate builds. We reduced the peak from 1,430,122 to 1,405,165 CU by grouping products before reduction. Expanding 2³² as 2(p+1) to convert hash bytes to base p brought the peak to 1,397,744 CU under the normal 1.4 million limit. We used this version for the eight-coordinate run on seed 1.

In the six-coordinate build we compared 100,000 full products and 100,000 multiplications by a six-coordinate operand against the original field multiplication. All matched. The six digits also matched repeated division on 100,000 blocks. The host verifier accepted all eight fresh proofs and rejected the eight old certificates and all 3,072 single-byte changes tested.

## Factoring the eight-coordinate calculation

We kept eight coordinates for subsequent experiments. On the first eight payments we saved 33,469 CU at peak by changing the order of the arithmetic. We reused the same [proofs](terminal_savings.csv) throughout.

| Calculation | Seed 1 peak CU | Seed 2 peak CU |
|---|---:|---:|
| Original eight-coordinate calculation | 1,399,196 | 1,397,744 |
| Collect repeated sums and products | 1,380,296 | — |
| Also share four factors and reuse the fold powers | 1,365,727 | 1,364,285 |

For the first change we collected equal terms in the fixed table of inactive positions. We also used Horner's rule for the seven terms in κ and kept the products of pairs of challenges that we had already calculated for the equality table.

For the second change consider two rows whose weights have the form ABCDE and ABCDF. We compute ABCD once. The two points in question differ only in coordinates 6 and 7. We group these coordinates together in the last of the five factors. Complementing both coordinates reverses the four entries in that factor. For example, (1−a)(1−b) becomes ab. We can therefore construct the second row by copying the first and reversing its last four entries. We also kept the powers of ρ from the fold for use in the query sum.

Run the following in the same scratch build after the seed 1 and seed 2 runs above, under the same memory limits.

```sh
bash terminal_factor.sh
bash terminal_factor.sh share terminal_share.py
bash terminal_verify.sh
python3 terminal_savings.py
```

The host comparison agreed with the original row construction and weight sums and with direct multiplication of the six query factors. All 16 signed settlements passed. On the host we also checked rejection of the 16 earlier four-coordinate certificates and 6,144 individual byte changes.

## Sending reciprocals with the proof

For each query the verifier divides by five coordinates during the two folds. The prover already knows the query positions by the time it packs the proof. We appended five M31 reciprocals per query in the order circle x, circle y, line x, line y, line z. This costs 25 × 5 × 4 = 500 bytes.

The verifier still derives the denominators from the sampled positions. For each denominator d it reads one unsigned little-endian integer u and checks u < p and du = 1 in M31. For nonzero d exactly one encoding passes. For zero d none passes. No additional random challenge is needed.

Run these last in the scratch build. The previous 84,423-byte verifier and the new 84,923-byte verifier use different fixed lengths.

```sh
bash terminal_inverse.sh
bash terminal_inverse_check.sh
python3 terminal_inverse_results.py
```

On [eight signed seed 1 payments](terminal_inverse.csv) we saved 8,464 CU in every case. The peak including settlement fell from 1,365,727 to 1,357,263 CU. We checked that each statement and all 84,423 original proof bytes matched. The host verifier rejected all eight proofs without the appended values, 4,000 single-byte changes and 3,000 substitutions of zero, p or u+p. We measured no upload costs.
