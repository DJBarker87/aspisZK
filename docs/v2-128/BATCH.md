# Combining the 25 query checks

For each query let Dᵢ be the difference between the first fold and its authenticated value. A verifier can check all 25 equations separately, or take a random weighted sum and check it once. We use the same weights for the second fold and the terminal query polynomial. We need to bound the probability that the sum vanishes when some Dᵢ is nonzero.

Write p = 2³¹ − 1, K = F(p⁴) and E = K + VK, with V² = U in K. The earlier four-coordinate choice gives fewer than 2¹²⁴ possible draws. We tested two replacements in the packed verifier and the honest certificate generator. In each case we continued the transcript after the old query draw, before combining the claims. The old draw remains unused on this path.

## Powers in E

At row 64 we take ρ from all eight base-p digits of a hash block. Set wᵢ = ρⁱ. For fixed differences the polynomial has at most 24 roots. For a fresh uniform block the probability of hitting one is at most 24(1/p⁸ + 1/2²⁵⁶).

For each power x + Vy we can use the existing four-coordinate calculation twice, first with x and then with y. After each fold we multiply the second sum by V and add it to the first. This requires reading the openings twice.

## Two sets of powers

Instead choose a in K and b in F(p) from the first five base-p digits at row 65. Set wᵢ = aⁱ + Vbⁱ. The second pass now needs only a base-field multiplier for each opening coordinate. The running sums and final challenges still use all eight coordinates.

Here is a local bound for this alternative. Let d be the highest index with D_d nonzero. Divide the equation by D_d. Take the two K coordinates. The first equation has leading term aᵈ, the second bᵈ. All remaining terms have total degree less than d. When d is zero the sum cannot vanish.

For positive d, on the common solutions we can replace either aᵈ or bᵈ by terms of lower total degree. Repeating this reduces any polynomial to a linear combination of the d² monomials aⁱbʲ with i,j less than d. On any finite set of distinct solutions we can interpolate arbitrary values. For each point, multiply linear factors that vanish at each of the other points and rescale to give one at the chosen point. Hence there are at most d² solutions, even before restricting b to the base field.

With a fresh uniform 256-bit block, each pair has probability at most 1/p⁵ + 1/2²⁵⁶. The bound is therefore 576(1/p⁵ + 1/2²⁵⁶), about 2^(−145.83). This calculation assumes fixed differences before the draw. A campaign bound still needs the transcript and commitment arguments, the other challenge rows and the query sampling analysis.

## What we measured

We used the eight seed 1 payments from the [reciprocal experiment](TERMINAL.md#sending-reciprocals-with-the-proof). All proofs are 84,923 bytes. We compared the public statement, the first 84,039 proof bytes and the last 500 bytes. Only the 384-byte final certificate changes when we change the weights.

The first eight-coordinate run failed with a relation error. The generator had changed a test helper while the active prover still used the older weights. We corrected the selection of the prover function and compared the new sums against direct circle and line folds at each of the 25 queries. The host rejected all eight previous certificates.

The two-pass scalar implementation uses 38 M31 lanes. The first 26 contain base values and the remaining twelve hold the coordinates of three K values. We reduce each signed four-term sum once before multiplying by a canonical coefficient. Each product is below 2⁶². After each group of three queries we fold every accumulator, leaving less than 2³⁴ before the next group. Three products and the carried value therefore fit in a u64.

In the combined pass we read the 26 base lanes once and use five accumulators for each of the four signed sums. We keep the twelve extension coordinates separate. This changes only the verifier calculation and leaves the certificate intact.

Use the scratch build from the reciprocal experiment under the same capped scopes. Builds here spend most of their time in optimized compilation and fixture generation. The signed LiteSVM diagnostic configuration permits 2 million CU and a 256 KiB heap. It measures costs above the network limit.

```sh
bash terminal_rho.sh
bash terminal_rho_check.sh
bash terminal_split_run.sh
bash terminal_fused.sh
python3 terminal_rho_results.py rho split fused
```

| Weights | Peak CU including settlement |
|---|---:|
| Four-coordinate reference | 1,357,263 |
| Eight-coordinate powers | 1,676,620 |
| Two sets of powers | 1,526,719 |
| Two sets with one base-lane pass | 1,503,012 |

All [eight signed payments per configuration](terminal_rho.csv) completed in LiteSVM. Both sets of host comparisons agreed with the direct folds and rejected the earlier certificates. We reused the same eight proofs for the combined pass and checked the proof and verifier hashes. The SBF compiler still emits 34 frame-size diagnostics. The packed candidate remains 203,012 CU over the engineering target. The semantic experiment still uses four-coordinate inputs and the commitments still use 32-byte digests.
