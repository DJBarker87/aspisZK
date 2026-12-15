# Soundness of the two folds in Aspis V2

For the [design of record](V2-RECORD.md) I obtain a joint list of at most 469 traces before the three out-of-domain evaluations. The first commitment fixes a list for the 27 base columns and the mask D. The prover then commits to two copy helpers, so the list for all 30 columns depends on both roots. Every trace on the second list projects into the first. A bound for all 30 columns from C1 alone would be false, since even a prover who encodes every column exactly can still choose the two helper polynomials.

The owner's decision of 15 December 2026 was

> the V2 target reads as "128-bit class": every STARK/IOP soundness term above 128 bits, and hash binding at the SHA-256 generic-collision level (2^128 birthday), as for any SHA-256 system.

The upper bound on success reaches 1/2 at about 2^127.2 units when counting all reads and 2^116.8 when counting each submission once. The [campaign calculation](#work-and-the-remaining-margin) gives the two conventions. Neither crossing estimates an attack cost. In the exact-field model every STARK/IOP term exceeds 128 bits and the sum for one submission gives 133.546341 bits without grinding. SHA-256 binding has a quadratic random-oracle bound at the generic birthday scale. A claim for compiled verification and settlement in one transaction still requires correspondence with the model and an account of every shared hash call.

## Agreement on a common set

Write M for the field of order p = 2³¹ − 1, F for M[X]/(X⁵ − X − 6) and G for F[Y]/(Y² + 1). I use the irreducibility calculation in [CA §1.1](CA.md). Let N = 2²¹. In each of the following three codes I count agreement at evaluation points. In a vector of columns, a point counts only when every column agrees there.

| Code | Length n | Degree bound d | Required agreement T | Maximum list size L |
|---|---:|---:|---:|---:|
| Circle in rational coordinates | 8,388,608 | 1,024 | 101,951 | 469 |
| First line | 2,097,152 | 255 | 25,488 | 460 |
| Second line | 524,288 | 63 | 6,372 | 436 |

I number the rows of the table from 0. These are thresholds inside the Johnson radius, with T₀ the ceiling of 1.1√(n₀d₀) and each subsequent threshold the ceiling of the preceding threshold divided by four. At the exact Johnson boundary the following denominator would vanish.

The circle basis spans A(x) + yB(x) for deg A, deg B ≤ 511. Indeed the factors after y are x and successive iterates of D₂(x) = 2x² − 1. Products indexed by binary digits have distinct degrees 0 through 511 with nonzero leading terms. In the parameter t = y/(1+x), substitute x = (1−t²)/(1+t²), y = 2t/(1+t²) and multiply by (1+t²)⁵¹². This gives a polynomial of degree at most 1,024. The even and odd parts recover A and B separately, so the map is injective. Its image U has codimension one in the ambient Reed–Solomon space. Scaling each received symbol by the same denominator preserves every agreement set. I use the ambient space even when a received column has no polynomial representation.

The domain consists of four sign choices for the coordinates of g^(128 + 512 rev₂₁(u)), 0 ≤ u < N, where rev₂₁ reverses 21 bits and g = (2,1268011823) has order 2³¹ in the norm-one group. Negating the exponent and adding half the group order give the four choices. The exponents before adding the half order run through half a period in steps of 512, and their negatives occupy a different residue class modulo 512. Thus all 4N points are distinct and neither coordinate vanishes. The map D₂(x) identifies precisely each group of four, since the fibre has size at most four. On the first line the four indices 4v through 4v+3 give nodes (l,−l,−r,r), where r² = 1−l². This follows by reversing the two low bits, which adds multiples of a quarter turn to the doubled angle. The four nodes have a common image D₂(D₂(l)) on the second line. Distinctness and the degree-four bound again imply full fibres, so l, r and D₂(l) are nonzero.

**Joint list lemma.** For any received vector W the list Λ(W) of polynomial tuples agreeing on at least T common points has size at most L in the corresponding row, even in the ambient code over G. For each of s distinct tuples choose T matching points. Two tuples differ in some column, so their chosen sets intersect in at most d points. Counting incidences and applying Cauchy–Schwarz to the point multiplicities gives

    (sT)² ≤ n(sT + s(s−1)d),     s ≤ floor(n(T−d)/(T²−nd)).

Restricting to U can only shorten the list. For a column received over M or F, applying the corresponding Frobenius map to any interpolant preserves all matches. Since T > d the interpolant is fixed, and the change of basis back to the circle is defined over M. This proves descent, including for the base columns needed to unpack the payment constraints.

## Recovering all columns from an affine combination

I use [BCH+25, Theorem 4.6, pp. 28–29](https://eccc.weizmann.ac.il/report/2025/169/download/#page=28), the list version of correlated agreement. For words u₀,…,u_D over G, outside at most K(D) exceptional z in G, **every** set A of at least T positions on which Σ zⁱuᵢ restricts to a degree ≤ d polynomial also admits degree ≤ d interpolants for all uᵢ on A. With ρ = d/n, γ = 1−T/n and h = m+1/2, the constants are

    m = max(3, ceil(√ρ / (1−γ−√ρ))),     K(1) = floor(((2h⁵+3hγρ)n/(3ρ)+h)/√ρ).

For D > 1 take the floor only after multiplying the real expression by D. Here m = 10 in all three rows. The degree convention in Theorem 4.6 gives dimension d+1, so the ambient circle dimension is 1,025 even though the message dimension is 1,024. The multiplicity five used to select the thresholds is distinct from m. The same-set conclusion is essential when A depends on z. The ordinary existence conclusion in [BCIKS20, Theorems 1.5–1.6](https://eprint.iacr.org/2020/654) would allow a different set. [Hab25, Theorem 2](https://opencryptology.org/2025/2110/versions/20260428T172000Z.pdf#page=4) gives the mutual form on a line. I use Theorem 4.6 as stated for both lines and cubics. The authors give a proof sketch following the statement.

Let a = ceil(2²⁵⁶/p⁵)/2²⁵⁶ and b = a². These bound the largest atoms of the F and G samplers. In `crates/aspis-core/src/field/quintic.rs:609–650` the five digits come from expanding each little-endian word xᵢ with multiplier (2³²)ⁱ = 2ⁱ(1+p)ⁱ, carrying in base p and dropping the higher digits. For a digit accumulator A = 2³¹h+r, its quotient is h plus the carry from r+h ≥ p. The maximum h is below 2¹⁵, so a single correction suffices. Reduction of the uniform block modulo p⁵ thus has at most ceil(2²⁵⁶/p⁵) preimages per value. The two halves in `decic.rs:226–231` use distinct blocks.

With the floor taken after the degree multiplier, the exact integer caps K₀(1), K₁(3), K₂(3) are 529212457110552515, 399246391137247107 and 101599241861691146. The sum of the three mutual agreement charges and the circle subspace charge has negative logarithm 246.219065.

**Affine lifting theorem.** Fix W over the two commitments and let W_g = W₀ + Σ gⱼWⱼ with 29 independent G coefficients. Except with probability at most (29K₀(1)+469)b, every circle codeword agreeing with W_g on any A of size at least T₀ is the same combination of a tuple in Λ(W) agreeing on A.

To prove the theorem, fix j > 0 and all coefficients except gⱼ. Apply the line result to the sum of the other columns and Wⱼ in rational coordinates. The conditional error is at most K₀(1)b regardless of the fixed coefficients. After a union over j, all 29 columns restrict to ambient codewords on A. Subtract their contributions to obtain the same for W₀. Uniqueness on A identifies the combined interpolant everywhere. This conditioning avoids any uniformity assumption on the product distribution.

For each tuple on the fixed ambient joint list with a component outside U, project its combination to the quotient by U. If only the constant term survives, the projection cannot vanish. Otherwise fixing the remaining coefficients leaves at most one value of a free coefficient for which the sum belongs to U. The extra charge is at most 469b. This step is needed because agreement with an ambient polynomial need not imply agreement with a circle polynomial.

## From the final message back to the list

Let V be the first line word authenticated by the folded root and f the second line codeword encoded by the final 64 coefficients. Write fold₀ and fold₁ for inversion of a four-point evaluation followed by evaluation of the four resulting channels as a cubic in α₀ or α₁. The circle channels multiply (1,y,x,xy) with coefficients of degree ≤255 in D₂(x). The line channels multiply (1,l,D₂(l),lD₂(l)) with coefficients of degree ≤63 in D₂(D₂(l)). Adding and subtracting the signed values, then dividing by four and the indicated nonzero coordinates, inverts these maps. In coefficient order the folds replace each block of four by its ordinary cubic evaluation.

After f is fixed, define the following subset S of first line indices u, writing v = floor(u/4).

    fold₀(W_g)(u) = V(u)    and    fold₁(V)(v) = f(v).

If |S| ≥ 25,488, its image contains at least 6,372 indices. Apply Theorem 4.6 to the four channels of V on the second line. They were fixed before α₁. Except at cost K₂(3)b they interpolate on the image, giving a first line polynomial P agreeing with V on all four children of each image point. By uniqueness fold₁(P) = f. Hence fold₀(W_g) agrees with P on S. Applying the same result to the channels of W_g fixed before α₀ costs K₁(3)b. Reassembling gives a circle polynomial agreeing with W_g on 4|S| ≥ T₀ points whose first fold equals P. Affine lifting recovers a joint tuple t with both folds as claimed. The reasoning works backwards because each exceptional event quantified over every possible later set.

If |S| is smaller, the probability of drawing 21 distinct indices in S is bounded by

    H = C(25487,21) / C(2097152,21),     −log₂ H = 133.624793.

Only one set is needed because both tests use the same indices. The factor two in [the record](V2-RECORD.md) is avoidable. The scan takes the low 21 bits of each independent 32-bit word, skipping duplicates. Invariance under permutations of the domain gives uniform sampling without replacement conditional on completion. Failure to finish in 64 draws causes rejection and has probability at most C(64,44)(20/N)⁴⁴.

## Three simultaneous evaluations

The verifier draws three parameters t outside M from independent streams before receiving any endpoint values. The rational map has no pole over F and takes F excluding M bijectively to the extension points outside the base circle. Since 2²⁵⁶ mod p⁵ ≥ p, the probability of rejection on a single try is exactly pa. Summing over the first successful try among 16 bounds the mass of any accepted parameter by c = a/(1−pa). Exhaustion and duplicate points cause rejection, with probabilities bounded by 3(pa)¹⁶ and 3c respectively.

A distinct pair on the fixed joint list differs in some column with at most 1,024 roots. Thus the probability that two tuples agree at all three points is at most C(469,2)(1024c)³, with negative logarithm 418.256191. This is an unconditional upper bound on the coincidence and successful sampling together. No conditioning on distinctness is needed. Once the opening claims are bound, the three vectors therefore identify a unique joint candidate outside this event.

## Round errors in transcript order

I analyse a canonical public statement and the exact-field verifier. The source references below use V for `f5w24_verify.rs`, O for `f5w24_one_tx.rs`, W for `f5w24_weights.rs` and P for `f5w24_prover.rs` in `crates/aspis-r1-cost-probe/src`. The record tags and lengths are in `f5w24_format.rs:79–102,120–195`. The initial hash covers the domain, encoded public statement and C1 root (V:348–385). Each row absorbs its payload before sampling. I write L = 469. The last column gives the negative base-two logarithm of the upper bound, rounded to six places. All probabilities in the calculation are rational.

| Row | Payload and squeeze | Source | Error | −log₂ |
|---|---|---|---|---:|
| 0–3 | Empty records, λ₁, χ₁, λ₂, χ₂ | V:393–423, P:1557–60 | L(3724a)² | 277.401281 |
| 4 | C2 root, θ | V:393–423,549–553 | 32La | 141.126556 |
| 5–14 | Empty, ten equality coordinates | V:393–423 | 10La | 142.804628 |
| 15 | Empty, μ | V:393–423 | 4La | 144.126556 |
| 16 | Mask sum, η | V:393–423 | La | 146.126556 |
| 17–26 | 27 coefficients per row, ten semantic points | V:266–329,425–443 | 270La | 138.049740 |
| 27 | 120 evaluations, three parameters | V:189–237,444–458,545–547 | C(L,2)(1024c)³ | 418.256191 |
| 30 | 90 endpoints, 29 G coefficients | V:31–36,105–127,561–562 | (29K₀(1)+2L)b | 246.265394 |
| 31 | Inactive claim, κ | V:60–79,563 | 7La | 143.319201 |
| 32 | First fold polynomial, α₀ | V:82–100,564 | (K₁(3)+6L)b | 251.529943 |
| 33 | Folded root and second polynomial, α₁ | V:82–100,565 | (K₂(3)+6L)b | 253.504333 |
| 34 | Final message, 21 indices | V:130–183,566 | H | 133.624793 |
| 35 | Empty, ρ for residuals | V:60–79,567, O:915–925 | 40a | 149.678072 |
| 49 | Two G claims, λ | O:29–30,498–518, V:60–79 | a | 155.000000 |
| 50–55 | Two G coefficients per round, six final points | O:395–410,518–529, V:60–79 | 12a | 151.415037 |

The sum R of the error column has −log₂ R = 133.546341. The two G folds each need two SHA blocks. Every other field draw outside row 30 uses F. The missing row numbers have no squeezes. In particular the residual challenge is at 35. The verifier receives no attempt number. In P:236,1888–1895 the fixture prover tries indices 0 through 7, deriving later seeds from the fixture seed and index under a retry tag. An adversary may choose arbitrary coins and restart without limit subject to the total budgets.

### Copy and semantic checks

For the statement files below I omit `crates/aspis-statement/src/pool_v1/`. Fix a projected C1 candidate and the public inputs. If an enabled link is broken, choose the first broken producer. The two endpoints of each link share a tag distinct from every other link tag. Each endpoint polynomial has the tag as constant term and its tuple entries as coefficients of λ through degree at most 24. The producer differs as a polynomial from its own consumer and from every other consumer by the tag. The chance of matching any enabled consumer is at most 133·24a. Thus the signed rational sum of reciprocals 1/(χ−endpoint) has a pole at the producer with positive multiplicity at most 133, nonzero in F. Exclude at most 267 values of χ for all endpoints including disabled links and the empty slot value zero. This exclusion also covers the extra denominator factor in `f5w24_copy.rs:400–418`. Clearing the enabled denominators leaves a nonzero numerator of degree at most 265.

Away from these exceptions, vanishing row residuals force the active helper entries to equal the corresponding signed sums, regardless of how the prover chose C2. Vanishing sums of H and of (1−active)H force the active sum to vanish. Thus one test can conceal a broken link with probability at most (3192+267+265)a. Both tests must fail for the same projected candidate, and the four draws precede any new prover payload. This proves the first row of the table. Link selectors, patterns and helper signs are in `f5w24_copy.rs:50–195,243–283,298–418,515–668,673–705`.

After C2, fix a full candidate. The 33 Boolean row residuals comprise seven Poseidon lanes, 24 payment lanes and two copy lanes. If any row is wrong, choose the first wrong row. Batching by θ can erase that row at at most 32 roots. Summing the batched table against the Boolean equality weights gives its multilinear extension at the ten fresh coordinates. A nonzero table gives a nonzero polynomial of total degree at most ten. Adding the four helper sums in powers μ through μ⁴ leaves a nonzero polynomial whenever the constant or any helper sum is nonzero. For a false zero claim the prover can choose a mask sum after μ, but the sum of the actual D mask is fixed. The difference between the claimed sum and the true masked sum has a nonzero coefficient of η. These arguments give rows 4–16 by conditioning in order and taking a union over the full list (`f5w24_terminal.rs:25–33,510–581`).

In the ten following rounds the true summand is the D mask plus η times the terminal expression. The mask has individual degree at most 27 (W:237–247). The state extensions are multilinear. Complementing bits preserves this property. Each successor coordinate is multilinear in the original bits by the binary carry recurrence (`f5_poseidon.rs:316–335`), so a state evaluated at the successor has individual degree at most ten. The value constraints square at most a successor, giving degree at most 20 before the range selector. The path constraints multiply a successor by at most a bit and a selector. The other payment constraints have lower degree (`f5w24_terminal.rs:136–493`). Each copy denominator has degree at most two, so even eight factors, a helper and the active selector have degree at most 18. Two consecutive fifth powers give degree 25. In groups of four partial rounds the prover supplies three intermediate values whose equalities are checked, so each fifth power starts from degree one. The local and block selectors use disjoint bits and together add at most one, as does the equality weight (`f5w24_poseidon.rs:157–374`). Thus 27 suffices throughout.

In each sumcheck round the verifier reconstructs the linear coefficient so the values at zero and one sum to the incoming claim. If the incoming claim is wrong, the sent polynomial differs from the true partial sum. The difference vanishes with probability at most 27a. The verifier compares the last value with the terminal expression using the supplied evaluations, including D at offset 119. The list union applies through round 26 because the prover has yet to identify a candidate.

### Why the evaluations are bound

For a fixed candidate compare the seven vectors of evaluations in V:478–513 with the seven true functionals in W:182–259. If any vector differs, choose the first differing vector. Its affine combination vanishes with probability at most b by fixing all but one coefficient, or with probability zero for a nonzero constant. This costs Lb in addition to the list and subspace charges at row 30. The verifier includes the inactive claim as the constant of a degree-seven polynomial in κ. Even if the prover selects the inactive claim after seeing g, a discrepancy gives a nonzero polynomial unless the preceding test failed. This proves the 7La bound. The argument requires only the value of the inactive functional on the batch. It never assumes a malicious prover balanced individual columns.

Write w for the coefficient vector of the combined functional. In each block the primal cubic has coefficients in natural order, and the dual cubic places wᵢ/4 at exponent −i modulo four (W:262–273, `weights.rs:6`). In the sum of their products the coefficients at degrees zero and four therefore add to one quarter of the incoming inner product. O:375–392 reconstructs coefficient four by this equation. A false inner product makes the difference polynomial nonzero of degree at most six. A fresh G point preserves the discrepancy except with probability 6b per candidate per fold. Apply this argument to the actual folds of each candidate, even before the verifier knows which candidate could explain V. The final weights are the twice-folded dual (W:285–391).

At row 35 the authenticated openings and inverse hints are determined on any accepting path. O:38–93,99–371,914–923 computes the weighted differences for the two pointwise fold tests, with weights 1,ρ,…,ρ²⁰. The first difference is checked directly. For the second, the verifier compares the weighted fold values against the corresponding evaluations of f through the final sumcheck. A nonzero residual vector yields a nonzero polynomial of degree at most 20 over G even if indices repeat on the second line. The root bound applies on F as well. Both residuals together cost at most 40a.

At row 49 the verifier combines the folded inner product and the weighted query claim by λ. A wrong pair can cancel at at most one value. The resulting sum is over the six-bit cube, of the product of the multilinear extensions of the final coefficients and combined weights. O:414–496,516–529 evaluates these extensions, using the six successive line factors for the query part. The six quadratic rounds cost at most 12a by the same partial-sum argument. No list union is needed here, since the final message, the claims and the weights are fixed at their respective draws. Outside the charged events, acceptance therefore implies membership of every queried position in S, recovery of a full tuple, correctness of its seven vectors and vanishing of its Boolean residuals and active copy sums.

## A shared random oracle

Give the attacker the entire public history of a single classical random function from byte strings to 256 bits, including verifier reads. The attacker may query any strings, reuse answers, interleave unrelated transcript branches and choose statements after preprocessing. Count repeated queries too. For a complete log with at most s calls, define

    J(s) = (C(s,2) + s(s+1)) / 2²⁵⁶.

**Binding and order lemma.** Except with probability at most J(s), every accepted opening agrees with a word fixed when its root first entered the transcript, and each accepted transcript has a unique ordered sequence of state-producing inputs back to its initial hash. The order here concerns dependencies between hash inputs. The attacker need not request challenge outputs in transcript order.

For each fresh input mark as targets the 32-byte fields where a previous hash output would be required. These are the final root in the initial input, the state in a squeeze, advance, reseed or absorption, the additional root in row 4 or 33, and both children in a parent. Include the targets of the current input before answering. A fresh answer at call i hits a previous answer with probability at most (i−1)/2²⁵⁶ and a marked target with probability at most 2i/2²⁵⁶. Adding over calls proves the claim on probabilities, including self-references. Repeats give the original answer and create no new input. The second term covers guessing a root or descendant whose preimage becomes known only later. Collision resistance alone would miss that event.

Here is the parsing argument for at most two fields per string. The initial input has the fixed prefix in `r1_wire.rs:9–12` and `f5w24_format.rs:17`, a zero, a length, 2,037 public bytes and a root (`f5w24_types.rs:592–616`). Semantic absorptions contain the state, zero, 0xa0 plus row, and a tagged length record. Opening absorptions have the same first 34 bytes and then a four-byte length and payload (V:43–57). The possible lengths are 39, 71, 59, 579, 2439 and 1838, 78, 278, 310, 2598, 38, 118 respectively. The row byte distinguishes equal lengths. The 66-byte reseed starts with ASCII U and ends in a state. A parent starts with 0x52,02 and has length 66. Salted leaves start with 0x10 and a tree tag 0x71, 0xf1 or 0x72 and have lengths 546, 194, 194. Squeezes and advances have lengths 33–36 with state first, then 1 or 2. Row 27 and row 30 can use identical suffixes on 35-byte inputs. Their states come from different absorptions, so equality would require a collision. Other strings may be queried without restriction.

Index first inputs by answer. At a root, follow the two child fields recursively to depth 21. Use zero data for any missing, wrongly typed or noncanonical subtree or leaf. If a later accepted path crossed a missing edge, the required output would have hit an earlier target. A replacement of an existing input would give a collision. The root itself is treated the same way. Repeated identical subtrees are allowed. Sorted authentication combines neighbouring children or uses a supplied sibling with orientation determined by the index. Induction on the level identifies every computed node with the node at that position under the recorded root. The verifier also compares duplicate folded hashes (O:552–665,688–891). Only indices floor(u/4) of the third tree are used. Thus zero completion is stable for every accepted query, including when authentication runs last.

**Adaptive charging lemma.** Let Q count attacker SHA calls and k count submissions. For the proof verifier alone the probability of any charged algebraic event on an accepted path, or a binding or order failure, is at most

    Q H + k R + J(Q + 1369k).

To prove the linear part, sample independent hidden blocks when a fresh, properly linked absorption input is queried. Assign the blocks to the corresponding future squeeze inputs and reveal them only on reads. For rows 0–3 reserve all four at row 0, and for rows 5–14 all ten at row 5. The intervening records are uniquely prescribed. At row 27 reserve the three streams of 16, at row 30 all 58 blocks, at rows 32 and 33 two each, and at row 34 eight blocks. Every other independent draw takes one block. State advances remain ordinary fresh hashes. In particular a prover can ask for an advance before asking for a squeeze.

For precision, attach a reserved block to a future state only when the state-producing call occurs. Propagate the position in an empty-record chain or the scan along its unique advance edges. The state after the scan is determined by V:139–180, including the possible extra iteration when completion occurs on the last word of a block. At row 27 only the advance with the three first-success counters is valid. One can reserve unused blocks too and track all syntactically possible advances, ignoring invalid paths when testing the algebraic events. The allocation to squeeze slots depends only on input syntax and the graph of state hashes, never on the hidden values. For instance all eight scan positions have assigned slots whether the verifier reaches them or not. No fresh state can have a previously read squeeze or advance under it without hitting a target, and no two producing calls can claim the same state without a collision. For an invalid predecessor the call cannot become linked later without a target hit. Induction on actual calls now gives the random-function law up to the first graph failure. Each new read reveals an unused independent block or a fresh ordinary answer. The reservations themselves are private bookkeeping and create no extra hash calls.

When charging a new group, condition on the preceding graph and already assigned earlier tapes, even those still hidden. The projected or full words, earlier draws and current payload are fixed, and the new tape is independent. Use the row bound on this prefix, without conditioning on future acceptance or absence of future collisions. Prefixes that never extend can only increase the union. The argument also applies to row 35 because every opened value on an accepting extension is already determined, and to row 49 because its two claims are absorbed. A repeated absorption contributes no new trial. A single attacker input starts at most one group, whose charge is at most H. Verifier inputs start at most one group of each kind per submission, even on rejected prefixes. The other verifier hashes cannot parse as absorptions. These counts give QH and kR.

The transcript costs at most 1 + 27·3 + 50 + 1 + 60 + 3 + 8 + 17 + 3 + 7·3 = 245 calls. The 63 leaf calls include duplicate comparisons. At depth i from the root of a height-h binary tree at most min(21,2ⁱ) parents occur. Sum over i from 0 to h−1 for h = 21,21,19 and add two ancestors to the last tree because its indices occupy the low quarter. This gives 367 + 367 + 327 parents, hence 1,369 calls including authentication. For a larger execution count **all** other shared SHA reads, including return binding, pool operations and any preprocessing, as an additional A calls charged like attacker queries. The proof does not assign a fixed unmeasured cost to a pool transaction.

## Straight-line extraction

The extractor reads the public statement, proof and ordered SHA log through verification, including the answers. It retains the verifier's challenges, roots and verdict, or replays the verifier once against the log. It makes no new oracle queries and never rewinds the prover.

For each distinct index u examined, recover the two four-point leaves at u and the folded leaf at floor(u/4) from the log, with the zero completion in the binding lemma. Test **both** equalities defining S with the actual affine coefficients, fold challenges and final message. Save the first 256 distinct successes. If the scan exhausts the domain first, return failure. The 21 transmitted openings alone would leave 235 fibres missing. The log contains the hash preimages for the other leaves, or fixes their completion. In particular, the extractor may test an index that the verifier never requested.

Outside the charged events, acceptance implies |S| ≥ 25,488. Apply list correlated agreement to the **whole** image of S, then to the whole of S and then to all 4|S| circle points, exactly as in [the two-fold argument](#from-the-final-message-back-to-the-list). The resulting tuple agrees with the received columns at every one of these points. The set of 256 successes can depend on all the challenges. No proximity theorem is being applied to this smaller set.

At each success invert the four signed values for each of the 27 base columns separately. For a column with values a₀,…,a₃ in wire order, put u₊ = a₀+a₁, u₋ = a₀−a₁, v₊ = a₃+a₂, v₋ = a₃−a₂. The four values for interpolation are

    ((u₊+v₊)/4, (u₋+v₋)/(4y), (u₊−v₊)/(4x), (u₋−v₋)/(4xy)).

Write l = D₂(x). Each channel has degree at most 255 in l. At each of the 256 distinct nodes form the row of products of the eight factors l, D₂(l), …, D₂⁷(l), indexed by the set bits of j from 0 to 255, with the empty product first. Product j has degree j and nonzero leading coefficient. The evaluation matrix is therefore invertible over M by the ordinary root bound. Solve against the 108 columns of channel values. Entry j for channel i gives coefficient 4j+i of the original column. Undo the row permutation, read the witness as below and check the spend relation directly, returning failure on any discrepancy. The helper columns and mask enter the scan, but their coefficients are unnecessary for reading a spend. The verified result is valid even on an exceptional transcript. The additional failure probability on a good acceptance is exactly zero.

### Cost of extraction

I count each field addition, subtraction, multiplication or division as one operation, specifying the field where the cost differs. Copies, bit tests, comparisons and integer indexing are separate. These are arithmetic bounds for an explicit algorithm. I have no wall-time measurement. For m distinct tested fibres followed by interpolation and a transfer check the count is

    447m + 47,798,272 + 210,372 ≤ 985,435,588.

For the scan, recover the circle points at u, 4v and 4v+3 from the two fixed factor tables, where v = floor(u/4). Three complex products cost 18 operations over M. Compute the two line nodes, their common next fold coordinate via the intermediate z = D₂(l₄ᵥ), and all six factors starting at D₂(z), for nine applications of D₂ costing 27 operations. Evaluate f by combining adjacent coefficients as a+tb for each successive factor t, costing 126 operations over G. The line transform uses eight additions or subtractions, divides the two odd differences by their respective nodes, scales four entries by 1/4 and divides the last two by z (O:284–354). The circle transform above likewise costs 16 operations. Evaluate each cubic by Horner's rule in six operations. Forming the four affine combinations costs 4·29·2 operations. Thus 45 operations are over M and at most 402 over G, including divisions only by base elements. Skipping the circle test on a failed line saves work.

Interpolation uses M throughout. Each row costs 27·16 operations for the channels, 7·3 for doubling and 255 operations for the products. Retain both line nodes from the scan. Set product 1 to the appropriate signed node at a cost of at most one negation. For each remaining product remove the highest set bit to find the preceding product and multiply once. Gauss–Jordan elimination on 256 rows of width 364 takes 256·364·511 operations by dividing every pivot row and updating every other row in full. Save each multiplier before overwriting the row. The matrix occupies 93,184 base elements, or 372,736 bytes with four-byte limbs. This replaces the dense multiplicity-five interpolation at about 1.23·10²⁷ operations and 1.62·10¹⁶ cells.

For a transfer, recomputing one owner digest, three commitments, one nullifier, 24 path nodes and 21 append nodes takes 54 permutations and 96 absorption additions. Each permutation costs 9·(24·5+4·11) for the external matrices, 8·24·4 for round constants and fifth powers, and 22·(4+23+48) for internal rounds, totalling 3,894 base operations. A withdrawal omits one commitment. Check ranges, occupancy, public fields, path directions, frontier and integer balance directly by comparisons, selection and integer addition. In particular test the last limb for nonzero without computing an occupancy inverse.

To express the arithmetic in M alone, multiply two elements of F by schoolbook convolution in 25 products and 16 additions. Reducing degrees eight down to five by X⁵ = X+6 costs four more products and eight additions. Thus a product in G costs at most 4·53+10 = 222 base operations. Addition or division by a base element takes at most ten base operations. Even pricing every operation in G at 222, the total is at most

    N(45+402·222) + 47,798,272 + 210,372 = 187,300,613,572 operations in M.

Index the first preimage of each SHA answer in a binary trie, retaining the call number and a reference to the log. Over s reads this takes at most 256s edge steps and 1+256s trie nodes, plus reading the log bytes. Share the index across submissions and ignore entries after the relevant cutoff. Each tested index needs at most 66 lookups of at most 256 steps each for the three depth-21 paths, inspecting at most 63 parent records and 934 bytes of leaves. Repeated subtrees cost no extra lookups per path. This gives at most 35,433,480,192 trie edges per full scan after indexing. The scan needs no full decoded word. The total cost is linear in log size plus the stated polynomial cost per acceptance and any verifier replay.

For a smaller expected cost, draw up to 65,536 independent private 21-bit indices, skipping repeats with a bitmap of N bits. If necessary scan the remaining indices in order. This preserves the deterministic worst-case arithmetic bound. For any fixed good acceptance, until the 256th success each draw succeeds with conditional probability at least r = (25,488−255)/N. Coupling with independent Bernoulli trials of rate r bounds the expected draws by 256/r and the probability of needing the fallback by

    Pr[Binomial(65536,r) ≤ 255] < 2⁻²⁶⁰.

The expected number of tests is at most 256/r + N·2⁻²⁶⁰ < 21,277. Including the transfer check the expected arithmetic cost is below 57,519,257 operations. The fallback adds no error term. I use the worst-case cost in reductions.

### From a trace to a spend

I use the range in [the spend game](../SOUNDNESS.md), namely nonnegative values below 2³⁰ and a strictly positive public withdrawal. The statement must satisfy `f5w24_types.rs:346–381,562–590` with the canonical live snapshot and proposed afterstate. A witness comprises the input nullifier key, salt, value, pair and path to the anchor, the new note openings, and the append to the stated live lane. Public destination and fee fields are bound as statement data. Historical validity of the anchor and authority to settle are separate pool conditions.

Undo the five base-four digit permutation in `transport.rs:4–23`. At a Boolean row a packed four-tuple of M elements is zero in F only if all four entries vanish. The semantic lane ranges in `f5w24_terminal.rs:136–493` are disjoint whenever simultaneously active. In particular the path reuses absorption lanes on blocks 57–62, occupancy reuses initialisation lanes on block 63, and the two scalar checks occupy slots 94–95 beyond the public digest. The selector for a row evaluates to one there and zero elsewhere. Thus the following reconstruction uses individual equations.

* In each of blocks 0–56 read the input state at local row 0, the absorbed words at 12 and the output at 11. The leading transition adds the first 14 absorbed words and applies the initial linear layer and two full rounds. Local rows 1, 2–5, 6–8 and 9–10 apply two full, sixteen partial, six partial and four full rounds respectively. The three auxiliary equations per quadruple fix the intermediate S-box inputs. In the external layer of `f5w24_poseidon.rs:64–117`, expanding the partial sums gives the four cyclic rows beginning with (2,3,1,1), then adds the sum across the six blocks in each column. In the internal layer at lines 119–155 each lane receives the total sum plus its diagonal multiple, −2 for lane zero and the prescribed power of two elsewhere. Both agree with `crates/aspis-statement/src/poseidon24.rs:119–206`, so induction gives the specified permutation. Initialisation sets the sponge domain and length, or the node tweak at lane 23. Absorption zeros the unused suffix. Links 0–3 (numbered from zero) copy all 24 lanes between successive sponge blocks.
* Read the key at row 12, lanes 0–9, the salt at row 28 lanes 10–13 and row 44 lanes 0–5, and the value at row 44 lane 6. Links 4–7 equate the owner digest from block 0 to the first ten words of block 1 and the key and salt to the input of blocks 25–26. Blocks 1–2 therefore compute the input commitment and 25–26 the public nullifier. For the transfer recipient and the change note read the consecutive chunks at local row 12 of blocks 27–28 and 30–31, respectively. The public digest and asset checks bind their commitments and the common asset (`poseidon24.rs:253–312`).
* For level i from 0 through 23 read the bit at row 913+4i and the two children at the next row. The bit is Boolean and selects the child equal to the running digest. Links 61–132 start with the input commitment, then copy both children into the node and the result to the next level, ending at block 56 and the public anchor. The nodes occupy blocks 4–24 and 54–56. The bits give the pair position, twenty membership bits and three lane bits. Links 15–16 bind the second child and selected bit to row 1017. The occupancy equations require either zero second child and first position, or an inverse for the last limb of the second child. Links 17–20 and row 1018 similarly give the output pair, recipient followed by change for a transfer, or change followed by zeros for withdrawal.
* Links 8–14 with the public withdrawal amount where applicable identify the values reconstructed from 30 Boolean digits at rows 1008, 1010 and 1012 and their successor and xor-12 rows. At rows 1014–1015 the partial difference also has 30 bits. The two equations are input = payment + partial and partial = change + fee. Each sum is at most 2³¹−2 < p, giving integer equality.
* Block 33 computes the output pair digest. Links 21–60 use bit i of the live index to place the running digest on the left for zero and on the right for one in blocks 34–53. The public digest equations supply the empty root on the right or the old frontier on the left, respectively. They also bind the last root and the new frontier entry at the first zero bit, if any. The remaining entries are fixed by `f5w24_terminal.rs:100–132`. This is the append recurrence in `f5w24_types.rs:129–161`, including the all-ones index.

These deductions concern the mathematical constraints. They use the literal link layout, field operations, and equality between the verifier's linear layers and the specified Poseidon2 layers. The optional source check in the script verifies all link rows, slots, patterns, selector buckets and tags against the reconstruction, including both payment variants and the two alternatives for each append bit.

### Zero private values

The [release spend relation](../../proofs/foundations/relayer-updates/SpendRelation.lean#L12-L46) quantifies over `Fin (2^30)` for all three values. Zero belongs to this set. The [integer balance in SOUNDNESS](../SOUNDNESS.md#the-statement) therefore allows zero change, including a withdrawal of the entire balance after fees. Both the [release public check](../../crates/aspis-statement/src/pool_v1/payment_relation.rs#L253-L260) and the V2 check (`f5w24_types.rs:363–369`) require a positive public withdrawal. The [release deposit rule](../../crates/aspis-statement/src/pool_v1/deposit.rs#L88) requires a positive deposit. The V2 fixture builders also require positive private values (`f5w24_trace.rs:323–336,378–390`).

If the input is zero, nonnegativity and integer equality force both outputs and the fee to zero. A zero input therefore permits only a transfer, and the prover must still supply an opening and a membership path. Zero value does not denote an empty tree position. A zero-value transfer can consume append space and a nullifier, which matters for availability. For knowledge and conservation under the release relation there is no gap and I recommend no verifier change. The additional cost is exactly 0 CU by construction.

## Campaign theorem

For every classical adversary making at most Q SHA oracle queries and submitting at most k proofs, in the shared random-oracle experiment above, let A bound additional shared SHA calls outside the proof verifier and adversary. Count all preprocessing, targets, retries, abandoned branches, repeats and rejected submissions in the same log. Statements may depend on every earlier verdict. The game starts without an uncharged supply of other users' proofs or correlated oracle advice. Write S = Q+A+1369k and V = R. For the mathematical spend relation,

    Pr[any false statement accepted]
      ≤ Pr[any acceptance without extraction]
      ≤ min(1, (Q+A)H + kV + (C(S,2)+S(S+1))/2²⁵⁶).

Here H = C(25487,21)/C(2097152,21), −log₂ H = 133.624793 and −log₂ V = 133.546341. Apply the adaptive charging lemma once to the entire history. Outside the union, every accepted prefix admits the reconstruction above, irrespective of later calls. A false statement has no valid witness, proving the first inequality. In particular Q = A = 0 and k = 1 gives an upper bound strictly below 2⁻¹³³. With only Q fixed and unrestricted free verification there is no small bound from this argument.

### From an extracted witness to a historical note

For knowledge of a witness the verifier and extractor evaluate the same deterministic Poseidon2 equations. The bound above needs no assumption about the difficulty of finding hash collisions. For a historical note we also need to compare two computations of the anchor root.

Assume an authenticated history starting from the empty forest. Each occupied pair must have the actual openings of its notes available to the reduction, from the deposit fields or previous extraction. Count the work to generate the history, including all targets. For the historical claims count only acceptances whose anchor the pool authenticates as the root of the eight lanes at the stated checkpoint sequence. Continue to count every submission and every hash read in the probability bound. This hypothesis excludes an arbitrary starting root with no known history. The model covers a note at the position selected by the witness. Equal notes can occur at several positions.

Compare the extracted path with the historical tree at the same position. Starting at the common root, a first different ordered pair of children gives a node collision. Otherwise both paths agree down to the pair digest. At an unused index the digest is ten zero limbs, so the extractor has supplied a preimage of zero under node compression. At an occupied index compare the two children of the pair node as well. Equal children give the same commitment in the selected slot. The occupancy equation forbids selecting an absent second slot. Distinct openings of the selected commitment give a note collision. Hence the owner digest, salt, value and asset agree. If the history also records an original secret key, a different key gives an owner collision. With equal key and salt the nullifier is identical by evaluation. A collision between *different* key and salt inputs matters for availability. Reusing the very same key and salt already gives equal nullifiers, as in [SOUNDNESS](../SOUNDNESS.md#the-statement).

For an honest owner with a secret key we can also bound the probability that an adversary spends the note. Give the adversary the owner digest, even if the payment would conceal the digest. Generate the note and history from the digest alone. The extractor returns a preimage of the digest unless the path or note comparison failed. This reduction requires h independent uniform secret keys in M¹⁰, with no correlated disclosure beyond functions of the public digests. It does not cover a prior proof by the targeted owner, a disclosed nullifier derived from the same key, or a low-entropy key source.

### Poseidon2 assumptions and generic bounds

I use collision resistance (CR), fixed-target preimage resistance at zero and random-input preimage resistance (Pre) in the sense of the [standard hash games](https://eprint.iacr.org/2004/035.pdf). I specify the input restrictions and multiple targets below. The [Poseidon2 paper, pp. 7–8](https://eprint.iacr.org/2023/323.pdf#page=7) describes a sponge and a compression construction with feed-forward. V2 truncates the permuted node directly. I derive separate generic bounds for the V2 encodings. The paper supplies no concrete advantage bound for this fixed instance.

Write π for the permutation in `crates/aspis-statement/src/poseidon24.rs:119–205`, with [Plonky3 0.6.1 parameters](https://docs.rs/p3-mersenne-31/0.6.1/p3_mersenne_31/constant.MERSENNE31_POSEIDON2_RC_24_EXTERNAL_FINAL.html). The width is 24, the S-box exponent is five and there are eight full and 22 partial rounds. Each digest consists of the first ten output limbs. At lines 253–312 the prover initialises the last ten sponge lanes with the domain, length and eight zeros. The prover adds up to 14 message words into the first 14 lanes before each permutation. The owner, nullifier and note domains are respectively 0x41530001, 0x41530002 and 0x41530003 (`spend.rs:14–16`). The node input is the two ten-limb children followed by (0,0,0,0x41531005), with the tweak in `poseidon2.rs:559`.

For node CR require a computation of at least one child on **each** side of the collision. Start with a computed note commitment or the zero empty pair and apply at most 23 node compressions with arbitrary siblings and orientations. For the zero target require a computed note as a child of the pair. The historical tree and extracted path supply exactly these computations. This is collision resistance on the domain of paths, with witnesses for the children. A bound for arbitrary pairs of 20 free limbs does not follow from counting ten output limbs. Only four lanes of a node input are fixed, whereas a child computed from a note imposes another condition.

Let t bound the work of the reduction as specified below, including the evaluation of its answers. Put

    D = p¹⁰,    C = t(t−1)/2,    b₂₄ = p¹⁴/(p²⁴−t),    0 ≤ h ≤ t < D.

For the fixed public π I **assume** the following classical advantage bounds, capped at one. Each assumption concerns the entire campaign, including preprocessing. The rows need no independence.

| Game | Inputs or targets | Upper bound |
|---|---|---:|
| Note CR | owner digest, salt, value, asset (22 words) | (2C+t)b₂₄ |
| Owner CR | two different ten-word keys | (C+t)b₂₄ |
| Node CR or preimage of zero | paths as above | (4C+4t)b₂₄ |
| Nullifier CR | key and salt (20 words) | (2C+t)b₂₄ |
| Owner Pre | any of h public owner digests | ht(1/(D−t) + 1/(p¹⁴−t) + b₂₄) |

**Generic calculation.** For this calculation alone draw a uniform permutation on M²⁴ and allow at most t forward or inverse evaluations in total, including history, empty roots and verification of the answers. Mark a permutation pair by the direction in which it was first exposed. Each fresh response is uniform over at least p²⁴−t states. Matching ten prescribed coordinates costs at most b₂₄. Repeated pairs need no new charge. All roles share the same permutation.

The capacity is the last ten state limbs. For owner CR, an owner input first exposed by an inverse evaluation has to match the prescribed initial capacity, costing at most tb₂₄ over the experiment. Among forward pairs a collision of output prefixes costs at most Cb₂₄.

For notes or nullifiers, apply the same initial-capacity charge. The second input retains the first output's last ten limbs. Charge a match between the capacity of a forward output and that of an inverse response, or between two forward outputs. For an unordered pair of calls the later response has to match the earlier response on ten lanes in either case. The total charge is at most Cb₂₄. Outside these events both evaluations were first exposed forward, and different messages have different final inputs. Indeed different first blocks have different output capacities, and for equal first blocks the added suffixes differ. A final prefix collision costs another Cb₂₄.

For nodes, first pay (C+t)b₂₄ to ensure forward exposure of the note computations on the paths. Follow either path upwards to the first node exposed by an inverse call. One of its child slots must equal zero or the prefix of a forward output. Matching zero in either slot costs at most 2tb₂₄. Matching a forward output costs at most 2Cb₂₄, including when the forward evaluation comes later. We can ignore the four fixed lanes in these upper bounds. All remaining path nodes were exposed forward, so a prefix collision or zero prefix costs at most (C+t)b₂₄.

For Pre fix one target and simulate the other h−1 owners by ordinary evaluations. Reserve the hidden permutation pair before any queries, revealing the ten-word output prefix. Until a query touches the hidden pair, the input key is uniform among at least D−t choices and the remaining output among at least p¹⁴−t choices. Indeed each exposed pair deletes at most one choice on each side, and every consistent hidden pair admits the same number of permutation completions. A forward or inverse guess therefore costs at most the first two fractions in the Pre row. A different input exposed forward can match the target prefix with probability at most b₂₄ per call. For a different input exposed by an inverse call the response must match the owner capacity, also at cost at most b₂₄. Sum over calls and targets. The reduction tests any proposed key by evaluating π, so an unevaluated final guess is included.

The generic calculation explains the numerical hypotheses. The STARK enforces the rounds of the fixed π, so substituting a random permutation inside the STARK would change the relation. In particular the nominal ten-limb birthday scale p⁵ does not prove the hypotheses for Poseidon2.

### Combined campaign bound

Let E be the event that extraction fails on any acceptance, that an extracted input has no matching historical opening at its position, or that an adversary obtains acceptance for a targeted unexposed owner as above. Include also owner and nullifier collisions among the evaluated inputs. Given the stated history and Poseidon2 assumptions, write

    P(t,h) = min(1, (9C+7t)b₂₄ + ht(1/(D−t) + 1/(p¹⁴−t) + b₂₄)).
    Pr[E] ≤ min(1, (Q+A)H + kV + J(Q+A+1369k) + P(t,h)).

Use P = 1 for t ≥ D. Take h = 0 for historical identification alone. Run the campaign once, index the log and extract after each acceptance. Stop at the first discrepancy and return the two different inputs, zero preimage or target key described above. Comparing with the authentic path requires at most 24 levels per acceptance given an indexed history. For the collision events count evaluations available to the reduction, including any collision pair submitted by the adversary. The reduction can index the inputs by their digests. Summing the game bounds therefore costs no extra factor of k or number of historical positions.

For fixed π I count elementary word operations, memory accesses and field operations, charging at least one step per permutation in either direction. Count all preprocessing, without free advice about π. For a fixed public function a hard-coded collision would invalidate an unrestricted nonuniform version of the hypothesis. Let U cover all work other than the explicit counts below, including the adversary, verifier, SHA simulation, reading the log bytes, history generation and comparison, copies, integer arithmetic and bookkeeping. Count one step per trie edge, inspected path byte and base-field operation. With S = Q+A+1369k, it suffices to use

    t = U + 256S + 2³⁸k.

Indeed after indexing, the arithmetic cap plus N·(66·256+63·66+934) for lookup and record inspection plus 54 permutation charges totals 233,412,791,802 < 2³⁸ per acceptance. The budget U includes any further costs of implementing those operations. These are analytical counts. SHA query count alone gives no bound on U.

For the following numerical example take k = 1, A = 0, h = 1 and t = 4096(Q+1369)+2³⁸. This is an independent allowance of U = 3840(Q+1369) steps for the rest of the reduction. Each entry is −log₂ of a probability upper bound. The fourth column includes all four collision rows and the zero target. The last column assumes the five bounds for fixed π.

| Q | Linear union | SHA term J | CR and zero | Owner Pre | Combined |
|---|---:|---:|---:|---:|---:|
| 0 | 133.546341 | 234.576873 | 231.830016 | 270.999971 | 133.546341 |
| 2⁶⁴ | 69.624793 | 127.415037 | 155.830075 | 233.000000 | 69.624793 |
| 2⁸⁰ | 53.624793 | 95.415037 | 123.830075 | 217.000000 | 53.624793 |
| 2⁹⁶ | 37.624793 | 63.415037 | 91.830075 | 201.000000 | 37.624793 |
| 2¹²⁰ | 13.624793 | 15.415037 | 43.830075 | 177.000000 | 13.258403 |

### Work and the remaining margin

The [security contract](../../history/research/100bit-spend-path-20261013/design/SECURITY-CONTRACT-20261021.md) distinguishes a fresh attempt from an adaptive campaign. For a conservative comparison suppose Q+A+k ≤ W, counting a submission once even if the attacker does no local hashing. Then S ≤ 1369W. Impose the separate budget t ≤ W for the semantic reduction with h = 1. The combined bound is at most

    min(1, WV + J(1369W) + P(W,1)).

If W counts all SHA reads, including the verifier's, use J(W) when S ≤ W. The table gives −log₂ of each upper bound. Zero means the capped bound is one.

| W | All reads | Each submission counted once |
|---|---:|---:|
| 2⁶⁴ | 69.546341 | 69.546341 |
| 2⁸⁰ | 53.546341 | 53.546340 |
| 2⁹⁶ | 37.546341 | 37.502873 |
| 2¹²⁰ | 13.197179 | 0.000000 |

Both bounds increase with W. I searched the integers for the largest W giving a bound strictly below 1/2. The base-two logarithms are 127.189695 for all reads and 116.788599 for submissions. Omitting P gives the same rounded crossings for extraction alone, without any restriction on semantic work. For historical identification the additional condition t ≤ W matters. Counting a submission once cannot by itself pay for extracting from every accepted submission. These crossings describe the range of the upper bounds.

At 2¹²⁸ shared calls the SHA collision union alone is nearly 1/2 and J is about 1.5. The quadratic bound covers transcript states and Merkle targets as well as the three roots. A tighter reduction could avoid paying for arbitrary collisions. For a width calculation I hold the call counts and challenge distributions fixed and widen all binding hashes, including transcript states. At W = 2¹²⁸ replacing 2²⁵⁶ in J by 2ʷ requires w ≥ 258 for the all-reads envelope and w ≥ 279 for the submission envelope to give less than 1/2. Byte alignment gives 264 and 280 bits. The first byte-aligned option adds 1,004 bytes for 1,001 siblings and three roots alone. A deterministic extension of a 256-bit digest cannot supply the additional entropy. These are sensitivity calculations. A wider construction needs a fresh transcript analysis and measurement of verification and settlement in one transaction after staging under 1,300,000 CU. No grinding credit enters any bound.

For the implementation claim, it remains to establish accepted-run correspondence for the exact arithmetic, parsing, public slices, adapter and pool, and transport the shared log including rejections and the actual extra calls. The rank and adaptive privacy obligations in [the record](V2-RECORD.md) concern a separate experiment.

## Where this comes from

I used the overlays at `877522636d9` on Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. Run `python3 -B docs/v2-128/proof128.py` for the numerical bounds. To repeat the source checks run the following from `docs/v2-128` with a fresh output directory.

```sh
bash prepare_v2_record.sh "$PWD/check128"
python3 -B proof128.py --source check128/source
```

The script tests the sign order and both folds on a reproducible base-field column. From 256 fibres it evaluates the column at another node by Lagrange interpolation and recovers all 1,024 coefficients by elimination. The second command also checks the 30 hashes in [the source manifest](v2-record-sources.sha256), both factored domain tables, the copy schedule, the semantic domain constants and all 21 empty lane digests starting with the zero pair. The calculation uses exact rational probabilities and integer square roots. Logarithms and decimal displays are rounded. I ran the reconstruction and these checks without compiling a binary.
