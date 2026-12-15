# Referee report on soundness of the two folds

I obtain 133.546341 bits for the sum of the fifteen STARK error bounds in [PROOF128](PROOF128.md), with no grinding. My answer to the per-submission question in the [design of record](V2-RECORD.md) is yes, for the stated mathematical verifier on canonical public statements. I count a fresh verifier transcript here. For an adversary who computes many transcripts before submitting a single proof, I include the earlier oracle reads in the campaign bound.

I would retain the mathematical result and revise the qualifications on work and historical identification below. I found no ERROR in the implication from acceptance outside the charged events to recovery of a spend. The authors of BCH+25 give only a sketch after Theorem 4.6, so I give an independent proof at the three parameter choices.

## The list before the out-of-domain draws

NOT AN ISSUE (lines 3–31). With p = 2³¹−1 the quintic divides X^(p⁵)−X and does not divide X^p−X. Since the irreducible factors of the former have degree one or five, the quintic is irreducible. Also p⁵ is 3 modulo 4. I used G of order p¹⁰ for all three Reed–Solomon codes, with evaluation sets in M. In particular there is no need for G to be a prime field.

For the generator g I checked norm one and g^(2³⁰) = −1. The two factor tables in `fast_domain.rs:9–35` give exactly the powers in line 25. The four sign choices have exponents in the two distinct classes ±128 modulo 512, each completed by the half turn. Neither axis occurs. The four children on the first line have coordinates l, −l, −r, r by the two high bits of the reversed index. Four distinct children of a degree-four map exhaust the fibre, so the factors divided out in both transforms are nonzero.

In the circle parametrisation the products following y have degrees 0 through 511 by binary expansion. Multiplication by (1+t²)⁵¹² gives even and odd parts from A and yB respectively, each of degree at most 1,024. Injectivity follows by substituting the nonconstant rational function for x in each part. Thus the ambient dimension is 1,025 and the circle image has codimension one.

For s distinct tuples retain T common matches per tuple. A pair intersects at most d times by a differing coordinate. If mₓ counts retained incidences, then Σ mₓ² ≤ sT+s(s−1)d and Σ mₓ = sT. Cauchy–Schwarz gives the stated floor. Frobenius fixes the domain and the received symbols in each column's field, so uniqueness at more than d points gives descent to that field. The uniform list cap at C1 applies to 27 base columns and D. Even an exact C1 encoding permits more than 469 different constant helper pairs in C2. Projecting a full tuple preserves its common matches even when several tuples have the same projection.

| n | d | T | T²−nd | list cap | m | curve degree | exceptional scalars allowed in line 43 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8,388,608 | 1,024 | 101,951 | 1,804,071,809 | 469 | 10 | 1 | 529212457110552515 |
| 2,097,152 | 255 | 25,488 | 114,864,384 | 460 | 10 | 3 | 399246391137247107 |
| 524,288 | 63 | 6,372 | 7,572,240 | 436 | 10 | 3 | 101599241861691146 |

### The cited statements

NOT AN ISSUE (lines 35–43). In [BCH+25, Theorem 4.6, pp. 28–29](https://eccc.weizmann.ac.il/report/2025/169/download/#page=28) the code has “dimension k + 1”. Here is the mathematical statement with typography normalised. Write 𝒟 for the domain, C for the code and M for the curve degree in this quotation only.

> ρ = k/n,  u₀,…,u_M : 𝒟 → 𝔽_q,  γ ∈ (0,1−√ρ).
>
> E = {z ∈ 𝔽_q : ∃ A ⊂ 𝒟, |A| ≥ (1−γ)·n, (u₀ + zu₁ + … + z^M u_M)|_A ∈ C|_A, [u₀,…,u_M]|_A ∉ C^(M+1)|_A}.
>
> |E| ≤ M·(((2(m+1/2)⁵ + 3(m+1/2)γρ)/(3ρ^(3/2)))·n + (m+1/2)/√ρ),  m = max(⌈√ρ/(1−√ρ−γ)⌉,3).

Take k = d, q = p¹⁰ and γ = 1−T/n. Each positive margin in the table proves the strict upper inequality on γ, and T < n proves the lower. The three ceiling arguments are approximately 9.999018, 9.787092 and 9.198231. I took the integer square root of the squared bound after multiplying by the curve degree. The Y-degree in Lemma 3.1 is below 958 in all cases, well below the characteristic, so no irreducible factor of positive Y-degree can be inseparable in Y. For a convention where ⊂ is strict, full-domain agreement also follows by applying the conclusion to every T-subset containing the same d+1 points.

[BCIKS20, Theorems 1.5 and 1.6](https://opencryptology.org/2020/654.pdf) conclude “there exist D′ ⊂ D and v₀, …, vℓ ∈ V” with |D′|/|D| ≥ 1−δ and uᵢ = vᵢ on D′ for all i. In the Johnson regime they require proximity probability above ℓε for the curve or ε for the affine space, with ρ = (k+1)/n and ε = (k+1)² / ((2 min(1−√ρ−δ, √ρ/20))⁷ q) in Theorem 1.2. Existence of D′ leaves open agreement on a prescribed A. [Hab25, Theorem 2, p. 4](https://opencryptology.org/2025/2110/versions/20260428T172000Z.pdf#page=4) bounds the same E for a line by “|E| ≤ (ℓ⁷/3)·(ρ·n)²” with ρ = k/n, ℓ = (m+1/2)/√ρ and γ = 1−(1+1/(2m))√ρ for integral m ≥ 3. The choice m = 5 covers the circle threshold by rounding. Neither comparison is needed for the cubics.

### An independent proof for these parameters

Let wₓ(Z) = Σᵢ uᵢ(x) Zⁱ over G, of degree at most D, where D is 1 or 3. I bound the number of z for which some degree ≤ d polynomial P agrees with wₓ(z) on a set A of size at least T but the individual words fail to interpolate on A. This proof uses multiplicity ten. It only counts coefficients and requires no construction of a large matrix.

Choose a nonzero Q(X,Y,Z) with X,Y weight i+dj < 10T on every monomial XⁱYʲ and Z-degree ≤ b = 10000D. Require the coefficients of UʳVˢ for r+s < 10 in Q(x+U,wₓ(Z)+V,Z) to vanish identically for every domain point x. Put a = ⌊(10T−1)/d⌋. There are (b+1)Σⱼ₌₀ᵃ(10T−dj) unknowns and at most 55n(b+Da+1) linear equations. Each substitution contributes at most Da to the Z-degree, and there are 55 pairs (r,s) per point. The surplus is positive in each row.

| d | a | b | surplus | independent upper bound on the size of E |
|---:|---:|---:|---:|---:|
| 1,024 | 995 | 10,000 | 7,542,883,480 | 341712471828974960 |
| 255 | 999 | 30,000 | 19,252,314,220 | 63982981403054544 |
| 63 | 1,011 | 30,000 | 15,148,577,422 | 3975415410855504 |

For any match as above, Q(X,P(X),z) has at least 10T roots counted with multiplicity and degree below 10T, so it vanishes identically. Factor Q over G. Factors independent of Y can vanish identically in X for at most b scalars in total, by considering a nonzero coefficient in X. Otherwise take an irreducible factor R with R(X,P(X),z) = 0 and positive Y-degree aᵣ. Write bᵣ for its Z-degree.

Take an indeterminate t over G and work over K = G(t). Then H(Y,Z) = R(t,Y,Z) is irreducible over K by Gauss's lemma. Its derivative J in Y is nonzero because aᵣ < p. The resultant in Y of H and J excludes at most 2aᵣbᵣ scalars z. Indeed the resultant of polynomials of bidegrees bounded by (i,j) and (k,l) has Z-degree at most il+kj by the Sylvester determinant. Outside these exclusions J(P(t),z) ≠ 0.

In the fraction field of K[Y,Z]/(H), expand the root of R(t+U,·,Z) starting at Y through order d in U. At order i ≥ 1 the unknown coefficient occurs linearly with multiplier J. Its value has denominator J^(2i−1) and numerator of bidegree at most (2i−1)(aᵣ,bᵣ). To see the induction, a term from UʳVˢ in R(t+U,Y+V,Z) involves s previous coefficients of total index i−r. Their combined denominator exponent is 2(i−r)−s ≤ 2i−2 after removing the unknown linear term. Clearing to J^(2i−2) and including the coefficient from R costs at most 2i−1 copies of the bidegree. Division by J gives the claimed form. This argument uses polynomial expansion in arbitrary characteristic.

Set e = 2d−1. Substitute U = X−t in the truncated expansion and write the result as B(X,Y,Z)/J^e with numerator bidegree in Y,Z at most e(aᵣ,bᵣ). At (Y,Z) = (P(t),z) the expansion equals P(X) by uniqueness of the recursion and deg P ≤ d. For each domain point x form

    B(x,Y,Z) − J^e wₓ(Z).

If H does not divide this expression, its resultant with H is nonzero and excludes at most 2e aᵣbᵣ + Daᵣ scalars. Outside the exclusions every match implies divisibility, so B/J^e agrees with wₓ(Z) on all of A in the fraction field. Interpolate on d+1 points of A. The interpolation weights belong to G and G[Z] embeds in the field because H has positive Y-degree. Comparing coefficients of Z gives degree ≤ d interpolants for every uᵢ on the whole of A.

Finally Σ aᵣ ≤ a and Σ bᵣ ≤ b. The total bound b + 2ab + n(2eab+Da) gives the last column. Each entry is smaller than the corresponding allowance in line 43. This verifies the required special cases independently of the factor count in the published sketch.

## From the list to the queried positions

NOT AN ISSUE (lines 41–71). In `crates/aspis-core/src/field/quintic.rs:609–648` the digit multipliers are 2ⁱ C(i,j), since 2³² = 2(1+p). The largest high part is 12,304, so one correction per digit suffices. Writing B = 2²⁵⁶, I obtain ⌈B/p⁵⌉ = 2535301206359416914826800145153. Put a = ⌈B/p⁵⌉/B and b = a². The two independent blocks in `decic.rs:226–231` give the latter atom bound. The samples are slightly biased.

For each of the 29 free coefficients, fix all the others and apply the line result over G after denominator scaling. Independence gives cost K₀(1)b for each direction. A union gives all 29 interpolants on the very same A, then subtraction gives the constant column. The ambient tuple belongs to the fixed joint list. In the quotient by the circle image a nonzero free coefficient of the affine equation leaves at most one solution in that direction. A nonzero constant alone leaves none. This costs at most 469b. The separate opening discrepancy at row 30 costs another 469b by choosing the first wrong vector per tuple. Combining the three correlated agreement charges with the subspace charge gives 246.219065 bits.

Let S consist of indices u where the first fold agrees with V at u and the second agrees with f at ⌊u/4⌋. If |S| ≥ 25,488, its image has size at least ⌈25488/4⌉ = 6372. On this image apply the cubic result to V's four channels fixed before α₁. Reassembly interpolates V on all children. Uniqueness identifies the second fold with f. Apply the other cubic result on S to the channels fixed before α₀. Reassembly now gives 4|S| ≥ 101952 common circle matches. Each reassembly has the required degree because the channel multipliers have distinct leading degrees 0 through 3 in the line transform, and the signed circle transform separates 1,y,x,xy. Quantifying over all sets at each draw permits this reverse order.

Otherwise all 21 original indices must land in the same S of size at most 25,487. Repeated parents on the second line preserve this implication. Permuting the domain leaves the 64 independent masked words and the completion event invariant. Thus H = C(25487,21)/C(2097152,21) suffices once. The scan exhaustion bound costs 679.712009 bits and concerns rejection only.

The verifier absorbs all 120 evaluations before the three independent streams and all 90 endpoints before g. In `quintic.rs:592–605` the subfield test excludes exactly the first p residues, each of maximum mass since B mod p⁵ exceeds p. The rational map has inverse y/(1+x) off the missing base point and no pole in F. The unnormalised mass per accepted parameter is at most c = a/(1−pa). A fixed differing column has at most 1,024 parameter roots. Hence C(469,2)(1024c)³ suffices without conditioning on distinctness. Exhaustion and coincidence of sampled points have bounds 3(pa)¹⁶ and 3c, respectively 1982.415037 and 153.415037 bits. The pair collision charge establishes uniqueness once endpoints are bound. The extractor only needs existence.

## Transcript and relation

I use V, O, W and P for `f5w24_verify.rs`, `f5w24_one_tx.rs`, `f5w24_weights.rs` and `f5w24_prover.rs` in `crates/aspis-r1-cost-probe/src`. In `crates/aspis-statement/src/pool_v1` I use C, T, R and Y for `f5w24_copy.rs`, `f5w24_terminal.rs`, `f5w24_poseidon.rs` and `f5w24_types.rs`. In the probability column L = 469.

NOT AN ISSUE (lines 73–117). I get the following order and negative binary logarithms. The 2,037 public bytes comprise 8+316+17+2·848 bytes in Y:383–418,592–609. The initial hash includes C1 at V:348–385. The 65,372 proof bytes follow from 12,952 through the final message, 21·928 openings, 1,001·32 siblings, 480 certificate bytes and 420 geometry bytes.

| Rows | Draw | Data fixed before the draw | Source lines | Probability | Bits |
|---|---|---|---|---|---:|
| 0–3 | λ₁, χ₁, λ₂, χ₂ | C1, four empty records | V:393–423, P:1557–1560 | L(3724a)² | 277.401281 |
| 4 | θ | C2 | V:415–416,549–553 | 32La | 141.126556 |
| 5–14 | equality point | ten empty records | V:393–423, T:574–575 | 10La | 142.804628 |
| 15 | μ | empty record | V:418, T:576–581 | 4La | 144.126556 |
| 16 | η | mask sum | V:418–421,454–456 | La | 146.126556 |
| 17–26 | semantic points | 27 coefficients each | V:266–329,425–443 | 270La | 138.049740 |
| 27 | three parameters | terminal values including D at index 119 | V:189–237,444–458,543–547 | C(L,2)(1024c)³ | 418.256191 |
| 30 | 29 free gⱼ | endpoints after reseeding | V:31–36,105–127,561–562 | (29K₀(1)+2L)b | 246.265394 |
| 31 | κ | inactive claim | V:60–79,563 | 7La | 143.319201 |
| 32 | α₀ | first polynomial | V:82–100,564 | (K₁(3)+6L)b | 251.529943 |
| 33 | α₁ | folded root and second polynomial | V:82–100,565 | (K₂(3)+6L)b | 253.504333 |
| 34 | 21 indices | 64 final coefficients | V:130–182,566 | H | 133.624793 |
| 35 | ρ | empty record | V:567, O:914–923 | 40a | 149.678072 |
| 49 | λ | two calculated claims | O:29–30,498–518 | a | 155.000000 |
| 50–55 | six points | constant and quadratic coefficients | O:395–410,518–529 | 12a | 151.415037 |

For a broken link, the polynomial for its producer differs from its own consumer in a tuple entry and from other consumers in the tag. At most 133·24 choices of λ permit cancellation of this pole. Its remaining positive multiplicity is below p. Excluding all 266 endpoints and zero handles disabled slots and the extra product at C:409–418. Clearing denominators gives degree at most 265. The two helper sums per test isolate the active rows by subtraction. Thus 3192+267+265 = 3724, and both tests concern the same C1 projection before any C2 choice. The independent schedule check covers 266 distinct slots on 207 active rows including both append alternatives. I checked the windowed powers at C:298–385 and the separation of enabled weights from the unconditional denominators at C:528–668.

After C2 the union must cover all full candidates through the semantic rounds. For a nonzero row the polynomial in θ has degree ≤32 by T:562–573. The Boolean interpolation has total degree ≤10, and the four helper sums multiply distinct powers of μ. After the mask sum a nonzero residual gives a nonzero slope in η. The carry into each bit in `f5_poseidon.rs:316–335` depends only on lower bits, so a successor evaluation has individual degree ≤10. Squaring, selection and equality weighting give at most 22. Eight copy factors of degree ≤2, a helper and two selectors including equality give at most 19. In R:159–374 the selected constants inside the S-boxes are multilinear, and two successive fifth powers give at most 25. The outer local and block selectors use disjoint bits. Equality weighting raises the maximum to 27, also the mask maximum. The verifier reconstructs the linear coefficient from the incoming sum, so a false sum gives a nonzero difference even after trimming.

The inactive value may depend on g. It changes only the constant in κ at V:478–513. W:182–259 gives the three row evaluations, mask and three circle evaluations. In W:285–391 the high digits contract against equality weights and the last two bits flip for xor-12 under `transport.rs:4–23`. The two low digits use exponents 0,3,2,1 and two factors of 1/4. In each product of cubics only degrees 0 and 4 contribute to the inner product divided by four. O:375–392 therefore leaves a nonzero difference of degree ≤6 for a false incoming claim.

The five reciprocals are unique by O:38–69. O:79–121,224–275,284–371 computes both residuals in query order. Sorting for authentication occurs later. Repeated parents retain distinct powers of ρ. The second test goes through O:414–529, where the six query factors begin at D₂(z) for z = D₂(l). A false pair of claims cancels at most once in λ. Each of the six remaining products of multilinear extensions has individual degree ≤2. Root counting over G also bounds roots in F. The claims and final vector are already fixed, so there is no further list factor.

### Reading a spend

NOT AN ISSUE (lines 183–201). Descent matters here. For base inputs `quintic.rs:352–366` packs four residuals into the first four basis coordinates. The path, occupancy, range and digest selectors in T:136–494 separate simultaneous equations, with scalar slots 94 and 95 free of digest entries. I checked the cyclic external rows and diagonal internal layer at R:64–155 against `poseidon24.rs:119–205`. The leading transition, three other full-round pairs, four partial quadruples and three partial pairs give eight full and 22 partial rounds. Each quadruple checks three intermediate values.

The links in C:50–183 equate the sponge continuations, owner, key and salt (0–7), values and partial difference (8–14), occupancy and outputs (15–20), append (21–60) and 24 path stages (61–132). The last path stage ends at block 56. T:411–456 binds the public digests and append siblings. At the first zero bit the prover must supply the running digest before the next compression as the new frontier entry. T:100–132 handles the remaining frontier entries including a full carry, as in Y:129–161.

Each conservation equation adds two 30-bit integers, so neither sum exceeds p−1. The [release witness and balance](../../proofs/foundations/relayer-updates/SpendRelation.lean#L12-L46) permit zero private values. A zero input forces zero recipient, change and fee. Y:363–369 excludes withdrawal in this case. The [deposit](../../crates/aspis-statement/src/pool_v1/deposit.rs#L88) and [public withdrawal](../../crates/aspis-statement/src/pool_v1/payment_relation.rs#L253-L260) positivity rules concern different inputs. The honest builders in `f5w24_trace.rs:323–336,378–390` impose stronger conditions. Occupancy still requires membership and a nonzero final limb for a selected second note. I recommend retaining the value range. The zero CU delta follows from leaving the verifier unchanged.

PRESENTATION. The comments in T:2–11 and `f5w24_format.rs:43–62,167–169` give earlier column or byte counts. Cite the executable constants and update the comments at the next overlay revision. The earlier two-support and fixed-input estimates in §2 of the record should be labelled historical throughout. The current calculation charges the list union before identification and H only once.

## Adaptive queries to SHA-256

NOT AN ISSUE (lines 119–143, 203–211). On fresh call i there are at most i−1 old answers and 2i marked targets including the current input. I obtain J(s) = (3s²+s)/2²⁵⁷ by summation. The private-salt initial input has length 2,139. The semantic lengths are 39, 71, 59, 579 and 2,439. Opening lengths are 1,838, 78, 278, 310, 2,598, 38 and 118. Equal lengths within a family have distinct row tags. The 66-byte reseed begins with U and the 66-byte parent with 0x52. Leaf lengths are 546, 194 and 194 with distinct tree tags (O:536–583). Overlap of 35-byte suffix formats at rows 27 and 30 requires equal states from distinct absorptions. There is at most one predecessor state and one root, or two child digests, per input.

At the first absorption of each root, complete missing branches independently in each tree. A later accepted path crossing a missing edge would require a fresh answer hitting a marked target. A different preimage of an existing answer requires a collision. O:585–665,689–891 sorts, compares repeated hashes, pairs siblings by prefix and uses the remaining index bit for orientation. This proves stability even with late authentication and identical subtrees.

The distinction between reserving randomness and revealing it in lines 137–141 is necessary. Outside earlier graph failures, each new group has a unique predecessor chain. A previously queried successor before its state was produced would cause a target hit. The oracle simulator can therefore assign independent blocks at the group start and reveal them later in arbitrary order. Only syntax determines the slots. Actual counters and scan termination determine which branch the verifier follows. In particular V:139–176 may advance once more after completion on word eight. Conditioning on earlier tapes fixes earlier challenges without conditioning on any later success. This also fixes the completed words relevant at row 35. Repeating an absorption creates no new trial. P:236,1888–1899 limits the fixture prover to eight attempts. The campaign counts every branch.

I count 245 transcript calls, including eight advances for the scan, and 63 leaf calls. At each depth the maximum number of occupied prefixes is the smaller of 21 and the number available there. Two fixed leading bits in the folded tree give 367+367+327 parents. Thus the mathematical verifier makes at most 1,369 calls, including on rejected prefixes. Let Q count adversary reads, A all other shared reads outside the proof verifier and adversary, and k all submissions. For S = Q+A+1369k and V the sum in the table, I obtain

    Pr[any acceptance without extraction] ≤ min(1, (Q+A)H + kV + J(S)).

Every false statement acceptance is included. A single submission with Q = A = 0 costs V+J(1369), strictly below 2⁻¹³³. No bound independent of Q follows for one submission after adaptive preprocessing.

PRESENTATION (lines 282–299). Specify whether W bounds actual reads or the upper estimate S. For actual reads, even with uncharged early rejections, each fresh read starts at most one group of cost ≤ H. Thus WH+J(W) suffices for extraction, and WV+J(W) is conservative. For Q+A+k ≤ W use WV+J(1369W). The separate condition t ≤ W for the combined calculation restricts k under the stated work allowance t = U+256S+2³⁸k. For example the specified allowance 2³⁸ per acceptance cannot be financed by one unit per submission alone.

| W | WV + J(W) + P(W,1) | WV + J(1369W) + P(W,1) |
|---|---:|---:|
| 2⁶⁴ | 69.546341 | 69.546341 |
| 2⁸⁰ | 53.546341 | 53.546340 |
| 2⁹⁶ | 37.546341 | 37.502873 |
| 2¹²⁰ | 13.197179 | 0.000000 |

Entries are negative binary logarithms after capping at one. Integer search gives log₂ of the last W below half as 127.189695 and 116.788599 respectively, unchanged to six places on dropping P. At 2¹²⁸ calls the collision union is nearly 1/2 and J is about 1.5. Holding all other terms fixed gives widths 258 and 279, rounded up to 264 and 280 bits, or 1,004 and 3,012 extra bytes for siblings and roots alone. These are crossings of probability upper bounds. They give no estimate of the work of an attack.

## Extraction costs

NOT AN ISSUE (lines 145–181). For any good acceptance the correlated agreement argument applies to the entire S. Consequently every successful fibre in the scan agrees with a single joint tuple, even if some branches were completed with zeros. There are at least 25,488 successes. After transforming the four signed values per fibre, the 256 distinct nodes suffice because the product basis has consecutive degrees 0 through 255. An invertible change of basis followed by a Vandermonde evaluation gives an invertible matrix. Solving the same system for 27·4 right-hand sides recovers the base columns. Applying the permutation in `transport.rs:10–23` then gives the rows needed for a direct spend check. The extractor can read the three paths from the indexed verification log without any fresh oracle query or rewind. In wire order the third and fourth signs give the odd difference a₃−a₂ as in O:114–121.

I obtain 45 operations in M from three complex products and nine doublings. In G I count 232 for four affine combinations, 32 for two transforms, 12 for two cubics and 126 for the final evaluation. The circle transform can divide its last component successively by x and y. The matrix has 93,184 elements or 372,736 bytes. With full pivot-row division and full updates my arithmetic bounds are

    256(27·16 + 7·3 + 255) + 256·364·511 = 47,798,272
    9(24·5 + 4·11) + 8·24·4 + 22(4+23+48) = 3,894
    (1 + 3·2 + 2 + 24 + 21)·3894 + 10 + 3·22 + 20 = 210,372
    447·2²¹ + 47,798,272 + 210,372 = 985,435,588.

Pricing every G operation at 4(25+16+4+8)+10 = 222 base operations gives 187,300,613,572 operations in M. A withdrawal saves two permutations and 22 absorption additions. Three paths of 22 lookups per index cost at most 35,433,480,192 trie edges after indexing. Including 63 parent records of 66 bytes, 934 leaf bytes per index and 54 permutation charges gives 233,412,791,802 < 2³⁸ with the stated accounting. This count excludes the overhead assigned to U and the initial 256S edge allowance.

Until success 256, at least 25,233 successful indices remain unseen. Comparing each independent draw with a Bernoulli trial of rate 25233/N gives the stated domination even with repeats. I obtain 362.338402 bits for the binomial lower tail by integer summation. Using the looser 260 bits gives at most 21,276.539136 expected tests and fewer than 57,519,257 expected operations. The deterministic remainder visits all untested indices if necessary. It adds zero failure conditional on good acceptance, with no random stopping assumption.

GAP (line 167). I could not reproduce the comparison to 1.23·10²⁷ operations and 1.62·10¹⁶ cells. With multiplicity five, 15·2²³ rows and monomials of weight i+1024j < 5·101951, I count 127,134,918 columns and 15,997,274,853,212,160 cells. Even full Gauss–Jordan updates on this matrix cost at most 4.026·10²⁴ field operations per solve. Specify the earlier matrix, number of solves and operation unit, or remove the comparison. The new bound is independent of the earlier estimate.

## Historical identification and Poseidon2

NOT AN ISSUE (lines 213–255) for the conditional reduction. On a fixed path a first differing child pair gives a collision with a computed child on each side. At a vacant pair the opening gives a zero preimage. Equal children at an occupied pair identify the selected slot by occupancy. Distinct note openings then give a note collision. Owner equality implies key equality only when an original key is available and owner collisions are excluded. For the separate ownership result the targets must be independently uniform keys with disclosure through the digests alone. Reusing key and salt gives the same nullifier by construction.

The [hash games, Definitions 1 and 3](https://www.cs.ucdavis.edu/~rogaway/papers/relates.pdf#page=6) use “H_K(M′) = Y” for Pre with Y = H_K(M) on a random input and “(M ≠ M′) ∧ (H_K(M) = H_K(M′))” for Coll with random K. The zero game fixes one target, and the path game restricts inputs and requires witnesses. The [Poseidon2 compression formula, pp. 7–8](https://opencryptology.org/2023/323/versions/20260428T172000Z.pdf#page=7) is “C(x) := Trₙ(P(x) + x)”. In `poseidon24.rs:253–312` the node digest is Tr₁₀(π(x)). I compared all 214 constants and the 23 shifts with [p3-mersenne-31 0.6.1](https://docs.rs/crate/p3-mersenne-31/0.6.1/source/src/poseidon2.rs) and recomputed the 21 empty roots. Neither citation supplies concrete bounds for the fixed V2 functions.

For a uniform permutation with 0 ≤ h ≤ t < p¹⁰ let C = t(t−1)/2 and β = p¹⁴/(p²⁴−t). Every first exposure matches ten prescribed coordinates with probability ≤ β. For owner collisions charge t inverse initial capacities and C forward prefix pairs. For notes and nullifiers charge another C capacity pairs to cover merging or exposing the second input backwards. For nodes charge C+t to establish forward note exposure, 2t for a zero child, 2C for either slot matching a forward prefix in either time order, and C+t for a prefix collision or zero. The four totals sum to (9C+7t)β. For a hidden owner pair the unexposed input and output have at least p¹⁰−t and p¹⁴−t choices. The one reserved pair and at most t−1 earlier evaluations leave at least p²⁴−t choices for a fresh response off the pair. Union over calls and targets gives ht(1/(p¹⁰−t)+1/(p¹⁴−t)+β). The reduction must evaluate proposed answers within budget. P(t,h) is the sum of the collision, zero and owner preimage bounds capped at one, with P = 1 when t ≥ p¹⁰. The reduction can return the first discrepancy across an indexed history, so no additional factor of k is needed.

GAP for an unconditional historical claim (lines 235–272). The five numerical inequalities are explicit assumptions for the fixed permutation. The random-permutation derivation does not transfer to a public arithmetic circuit. In particular an unrestricted universal quantifier over programs for a fixed compressing function admits a program containing a collision. Specify how the choice of algorithm and any function-dependent advice are charged, or retain the result expressly conditional on those inequalities. Historical identification further requires authenticated checkpoints and accessible openings for the original notes. None of these hypotheses enters extraction for the mathematical relation.

For k = h = 1, A = 0 and the illustrative t = 4096(Q+1369)+2³⁸ I recomputed the following negative logarithms. The allowance for U is an assumption about work.

| Q | Linear | SHA | Collisions and zero | Owner Pre | Combined |
|---|---:|---:|---:|---:|---:|
| 0 | 133.546341 | 234.576873 | 231.830016 | 270.999971 | 133.546341 |
| 2⁶⁴ | 69.624793 | 127.415037 | 155.830075 | 233.000000 | 69.624793 |
| 2⁸⁰ | 53.624793 | 95.415037 | 123.830075 | 217.000000 | 53.624793 |
| 2⁹⁶ | 37.624793 | 63.415037 | 91.830075 | 201.000000 | 37.624793 |
| 2¹²⁰ | 13.624793 | 15.415037 | 43.830075 | 177.000000 | 13.258403 |

## Scope and reproduction

GAP for compiled verification and settlement (line 301). Target not yet established. The exact-field theorem assumes the public conditions at Y:346–381,562–590. T:516–521 checks the payment and selected transition conditions. The adapter constructs the statement and supplies public slices at `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs:429–459,548–591`. Applying the theorem requires accepted-run correspondence for the parser, field arithmetic, slices, adapter and pool, together with the ordered shared SHA history including rejections and calls outside the verifier. The record reports 1,277,025 CU measured for verification and settlement in one transaction after staging on the heaviest tested case. The 1,282,896 CU ceiling is an estimate. I made no new CU measurement. Adaptive privacy and rank loss remain separate.

I reviewed revision `bb6fe8eaf41` and reconstructed the pinned Rust tree with all 30 manifest digests matching. The Python checks require only the standard library. From this directory, with an unused output name, run

```sh
bash prepare_v2_record.sh "$PWD/check-referee"
python3 -B referee128.py check-referee/source
```

Omit the source argument for arithmetic alone. The [independent checker](referee128.py) uses exact integers or rational numbers for comparisons and rounds logarithms for display. I did not run a Rust build, simulation or Lean replay.

| Input | SHA-256 |
|---|---|
| [PROOF128.md](PROOF128.md) | `b38431fbc280b7df329b47034b4581cd34ae26a96ff19345cc327361dd35e554` |
| [Source manifest](v2-record-sources.sha256) | `2c7f32bad8406b2073ceda12f262d4f497249695f0a9b19e9e76fe10dde3f299` |
| [Plonky3 parameter crate](https://static.crates.io/crates/p3-mersenne-31/p3-mersenne-31-0.6.1.crate) | `84dd482a1c88e78b7a91e1df4db9a49a9e63e23c8d119d5dd936c63988466e05` |
