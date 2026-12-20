# Aspis V2 mathematical models, pass 10

Target not yet established. At the proposed campaign size the upper bound I proved for the private derivations is about $2^{-123.9084}$. The oracle contribution alone is below $2^{-132}$, yet even if I omit it the remaining estimate exceeds $2^{-128}$. This is a limitation of the estimate. I have no lower bound on the distinguishing advantage.

The V2 objective remains more than 128 bits of classical security without grinding, with verification and settlement, including pool operations, in one transaction within 1,300,000 CU after staging. I worked on the mathematical models in Lean 4.32. I made no measurement of execution costs or claim of correspondence with Rust.

## Privacy over a campaign

Let $n$ count honest payments, $q$ external hash queries, $k$ submissions and $p$ requested proofs. Put $U=2^{256}$, $f=(2^{31}-1)^5$, $a=\lceil U/f\rceil/U$, $r=U\bmod f$ and $B=151520064$. I used the following upper bounds for the number of reads charged to one payment and for the loss from sampling and publication.

$$R=q+1369k+2^{28}(p+n),$$

$$L=8(3/U+29595/2^{496})+24576(r/U)^2+2176a.$$

For the [adaptive payment experiment](lean/P10/Calls.lean) I proved that every randomised Boolean test of the final view has acceptance probabilities in the real and simulated experiments differing by at most

$$D(n,q,k,p)=\min\left\{1,n\left(\frac{B^2+200(1+R)}{U}+L\right)\right\}.$$

The quantifiers in `Campaign.Seeded.many` allow any finite mixture of initial background functions and strategies, with an empty initial history. Each branch has $n$ payments and $s$ ordinary reads, including one public digest per payment. I require $s\le q+1369k+2^{28}p+(2^{28}-B)n$. Unused reads can have their answers ignored. The counts for submissions and requested proofs are allowances for reads. I do not derive them from a transaction model. The strategy can select each request and payment from all earlier answers. Each payment supplies a valid trace for the specified relation, a family of computations, field enumeration, geometry, public input, payloads, frames, encoders and a function of the stopped result and forest tape. The simulator uses the eight-attempt stopped law and an independent uniform forest tape.

### Which requests share a charge

In [the private schedule](lean/P10/Groups.lean) I used 200 pairs, each consisting of a hidden word position and a rule for reading one digest from a byte string. The counts are 80 original derivations, 16 private tags, 24 tree streams, 40 further seed keys and 40 expansion streams. Positions can repeat. For example, all $2^{21}$ salt requests of one tree contain the same tree seed at the same offset. The counter distinguishes their keys. The 200 pairs need no assumption of 200 independent master seeds.

I kept the master word on the hidden side throughout the comparison. I use the [payment allocation](lean/P9/Allocation.lean) to read the resulting tape after executing the schedule. To bound a subsequent query I replace the ten original words in each attempt by ones in an auxiliary observation. I proved [equality with the original observation](lean/P10/Split.lean) whenever these words are nonzero. Changing a single protecting word leaves the auxiliary observation unchanged. For fixed other coins this fixes the relevant field of a query in the comparison experiment, giving probability at most $1/U$ of equality with that hidden word.

In the [one-call comparison](lean/P10/Secret.lean) I charged $B^2/U$ for repeated labels and $200/U$ for the nonzero checks, with one additional $200/U$ per prior or subsequent read. These are union bounds. In the [real execution](lean/P10/Shared.lean) a later call inherits the answers and the list of previous keys, with an empty byte string for unused positions. Repeated queries retrieve the earlier answer. I replaced the calls starting from the last, fixing the independent future tapes to establish that agreement on the requested keys suffices for agreement on the final view. The total number of other keys in this argument is at most $s+(n-1)B\le R$, using natural subtraction. The simulation of the independent calls costs at most $nL$ by the [stopped comparison](lean/P10/Payment.lean).

### Exact evaluation

For $n=k=p=2^{20}$ and $q=2^{96}$, $R=79228162514264900544932872192$. I proved [the following exact value and comparisons](lean/P10/Numerics.lean) in Lean. The first integer is the numerator and the second is the denominator of $D$.

```text
1221920743741236125604462089850233627836313334777799044657396127057494009939076048059147396983787489976219
24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392
```

| Contribution | Rounded estimate | Rounded negative base-two logarithm |
| --- | ---: | ---: |
| Oracle | $1.43492962747\times10^{-40}$ | 132.35614 |
| Sampling and publication | $4.99585100263\times10^{-38}$ | 123.91254 |
| Sum | $5.01020029890\times10^{-38}$ | 123.90840 |

For $q=2^{96}$ and $k=p=2^{20}$ I proved $D\le 2^{-128}$ if and only if $n\le61504$, with strict inequality at 61,504. I also checked the same crossing at 61,504 and 61,505 with $k=p=0$. These are thresholds for this particular bound. For $nL$ alone the crossing occurs between 61,680 and 61,681. In the [publication loss](lean/P7/Sampling.lean) I retained the estimate of $2a$ for a singular helper basis and $270a$ for the exceptional values of the last challenge, over eight attempts. The resulting $2176a$ contribution needs a sharper argument to reach the proposed size.

### Scope of the oracle comparison

The earlier [stopped campaign](lean/P9/Repeated.lean) discards the private cache. I proved a new adaptive comparison for the private derivations. In this experiment the leaf, parent and transcript positions have independent tape entries in place of oracle requests. They still supply inputs to the observation. In particular, the experiment need not give consistent answers to a recomputation of a published parent from its children.

The [actual forest keys](lean/P6/Forest.lean) explain the distinction. A salt request contains the tree seed and a counter. A leaf request contains a tag, payload and salt. A parent request contains a tag and two child digests. The latter two requests need no master seed in their byte strings. The same issue arises for transcript states. Domain separation alone does not give a single common field for those queries.

For the [full fixed-input schedule](lean/P10/Retained.lean) with a supplied digest, $h$ prior reads and $s$ subsequent adaptive reads I proved the separate comparison

$$\frac{B(B+h)+200s}{U}.$$

I retained the public leaf, parent and transcript entries in this comparison. The programmed experiment aborts on overlap of a saved key with the prior history, so the earlier term still carries the factor $B$. The continuation may see expander, tree and transcript outputs. This comparison gives no payment simulator for that view.

I have no simultaneous instantiation of the original [Campaign.many](lean/P7/Contexts.lean) for the full payment schedule. Its split fixes the observation before varying the labels, and its cost charges every site. The remaining obligations are to generate the payloads, transcript frames and computation family from earlier answers, preserve public cache consistency across calls, restrict disclosure to the published paths and prove the joint simulation for those calls. The two estimates above apply to different experiments. Neither gives a largest campaign size for the full verifier.

## Sequential verification and extraction

In [the sequential execution](lean/P10/Sequential.lean) I start with a list of original state producers. Each step checks that the input is fresh at its original position, is outside the squeeze reservations and refers to the preceding output. An increasing stage and round index at active absorptions allows intervening advances. I check the cap of 246 positions and require every active absorption to occur. From that list I [construct the script](lean/P10/Clock.lean), taking the older suffix as the path of each selected request. I proved the first-match order for earlier rounds.

I constructed the challenge values from [issued reservations](lean/P10/Draws.lean). The ordinary streams require every word, the outside draws stop at the first admissible value, and the scan can stop at the 21st distinct line. For the ten semantic and six final rounds I use the individual squeeze at each absorption and the identity packing. I proved that every completion consistent with the issued words gives the required values. From the successful frame parse I also [derived the canonical final message](lean/P10/Read.lean).

For the [public encoding](lean/P10/Public.lean) I proved lengths of 316 and 2,037 bytes for the payment and public string. I serialise the typed fields, include the anchor sequence and delivery address separately, and use the low three bits of the first nullifier word for the lane. This binds the input in the forward direction. I have no inverse or uniqueness theorem for arbitrary public strings.

For the [Merkle checks](lean/P10/Merkle.lean) I used a relation on the supplied bytes and digest layers. Missing siblings occur in ascending index order at each level. I check capacities of 347, 347 and 307 digests, zero padding, three roots and 21 permuted opening records. The same position has a common digest. Leaf and parent requests must occur in the trace. From the checked layers I derived all the authenticated paths under the specified bit order. I proved that each of the five canonical hints per record equals the inverse of its stated nonzero divisor. The area check is relational and the inverse test uses the factored circle coordinates. I did not identify those coordinates with every abstract geometry.

Let $P=2^{31}-1$, $c=a/(1-Pa)$, $\lambda=\max\{1,(af)^{58},(c(f-P))^3\}$ and $J(Q)=(\binom Q2+Q(Q+1))/U$. For every adaptive byte user starting from an empty cache, fixed typed payment and envelope, geometry, field enumeration, layout, packing and extraction scan, I proved under the path convention, `Codes D` and `BCH25_Theorem_4_6 G` that

$$\Pr[\texttt{Online.wireFailure}]\le Q\lambda\frac{659}{1000}2^{-133}+J(Q),\qquad
\lambda-1<2^{-95},\qquad \lambda\frac{659}{1000}2^{-133}<R_{\rm interactive}.$$

Here $R_{\rm interactive}$ is the [interactive bound](lean/Sound/Charges.lean). Failure requires successful public validation, an accepting recorded execution with the claimed bytes and openings, and no valid extracted witness for the payment relation. I retained `parseProof` in the event and removed `readsProof`. In place of an arbitrary script and challenges I require the producer transitions and successful stream reads. I did not prove that parsing the bytes alone yields this execution or that every uninstrumented acceptance supplies the required record. The named BCH hypothesis remains in 4.32. I left the [4.36 development](lean-arklib) unchanged.

## Publication

I reduced the [previous four polynomial hypotheses](lean/P9/Publication.lean) to three finite nonvanishing tests. I proved the following degree bounds and implications conditional on those tests.

| Polynomial | Field and variables | Degree at most | Consequence of nonvanishing |
| --- | --- | ---: | --- |
| [Trace](lean/P10/Trace.lean) | $M$, 65 | 15,870 | Minor of order 119 at the fixed nodes |
| [Helper](lean/P10/Helper.lean) | $F$, 18 | 54,176 | Minor of order 209 at the fixed nodes |
| [Mask](lean/P10/Mask.lean) | $F$, 18 | 8,192 | Minor of order 91 at the fixed nodes |
| [Line](lean/P10/Fibre.lean) | $M$, 21 | 106,845 | All three minors on the surviving fibre |

The fixed nodes are $101+i$ for $0\le i<21$. I proved that $1+t^2$ is nonzero in $F$ and that [clearing each circle row](lean/P10/Circle.lean) by $(1+t^2)^{512}$ costs at most 1,024 degrees. In the trace calculation I used the actual 65 coordinates in the quintic basis. I proved the [linear substitution](lean/P10/Base.lean) and the [row transformation](lean/P10/Transform.lean) that accounts for multiplication before coordinate projection. The row degrees sum to $5(10+55+10+27+3\cdot1024)=15870$.

For the helper I used a common denominator in the last 14 rows and projected the extension coefficients along a linear functional nonzero at the test value. My bound is $8\cdot1024+209\cdot6+14\cdot3195$. The mask uses at most eight rows of positive degree. Both polynomials use the same draws and atom estimate, so I applied the earlier allowance of 47,770 to the mask and 70,386 to the helper. The previous probability calculation is unchanged.

On each surviving fibre I multiply three projected determinant polynomials. Each entry has degree at most 255 in the line nodes, so the total is at most $(119+209+91)255$. I proved [invariance of the minor conditions](lean/P10/Permutation.lean) under the permutation between reverse first occurrence and the chosen enumeration of the sampled set. I need no assumption that the latter is sorted.

In [the combined theorem](lean/P10/Trace.lean) I proved, for any field enumeration and under the three tests, that the probability of publication in one attempt exceeds $9387089/10000000$ and the probability of no publication in eight attempts is less than $1992/10^{13}$. For the [two fixed tests](lean/P10/Tests.lean) I used $t=(7,8,9)$, $x_i=17+i^2$, $\kappa=43$, $\alpha=23$ and $\beta=31$. The mask projection uses only the individual rows. These are algebraic evaluations outside the sampling restrictions. For the trace I require one vector of 65 base coordinates and 119 columns with nonzero cleared determinant.

I proved that [scaled right products](lean/P10/Products.lean) suffice for all three tests. The certificate equations require 66,123 scalar products in total, with a nonzero diagonal. I have not supplied the products or certified the three nonzero minors. I ran no dense elimination or generated-certificate build. The publication estimates remain conditional.

## Where this comes from

The [full statements and axiom output](lean/P10-statements.md) are from [the audit](lean/P10/Audit.lean) on branch `v2-128-lean-p10` at `e193d24d07e`. I checked 313 declarations including 178 theorems. The union of the reported axioms was `propext`, `Classical.choice` and `Quot.sound`. I checked the exact campaign fraction independently with rational arithmetic. The logarithms are rounded estimates.

I compiled one file at a time with Lean 4.32.0, using the existing project cache. With the local object directory on `LEAN_PATH`, I ran `lake env lean -M6144 -j1 --root="$LEAN_ROOT" -o "$OBJECT" "$SOURCE"` from the main formal project. The source root is `docs/v2-128/lean`. I used the last successful measurement for each source at the recorded hash. The [target receipts](lean/P10-receipts.tsv) and [dependency receipts](lean/P10-dependencies.tsv) give the exact target, source revision, SHA-256, exit status, elapsed seconds, peak resident bytes and swaps from the system time utility. I verified each source against its recorded revision and checked the import order.

| Measured invocations | Files | Sum of wall seconds | Largest peak RSS in bytes | Swaps | Exit |
| --- | ---: | ---: | ---: | ---: | ---: |
| New files including the audit | 37 | 121.49 | 3,121,299,456 | 0 | 0 |
| Local imports | 225 | 622.79 | 3,843,932,160 | 0 | 0 |

The sums exclude development iterations. I ran no package build or release replay. The [checksum list](lean/P10.sha256) uses paths relative to this directory.
