# Adaptive extraction and simulation for the V2 mathematical models

Target not yet established.

I studied the mathematical models of the payment verifier over M, F and G. The objective remains more than 128 bits of classical security without grinding, with verification and settlement including pool operations in one transaction after staging, within 1,300,000 CU. I made no change to the release implementation and measured no execution costs in this pass. The models below concern the interactive calculation, a grouped random oracle and a privacy experiment with labelled sites. I have no correspondence result between these models and the byte transcript.

| Finding | Former premise | What I derived | What I still require |
| --- | --- | --- | --- |
| F9 | Free choice of private offset and guard, `checks` and `exceptional` | In `Honest.privacy` I compute the offset from a satisfying trace and derive both bounds. `Example.instance_bound` supplies a nonconstant example. | A supported passing draw, a basis failure bound, freshness and the linear representation of the batch and semantic directions |
| F11 | `Identities` for all interactive tapes, or separate field cardinalities | In `Concrete.exact_registered` I derive the identities by registration over M, F and G. | `Codes`, `RowLayout`, `Tables` and BCH+25 Theorem 4.6 |
| F5 | A product decomposition for each trial and assumed hash charges | In `RO.scheduled` I derive the grouped oracle, authentication and sampler bounds on acceptance without valid extraction. | `Codes`, BCH+25 Theorem 4.6 and the deterministic `Restoration` condition on the submitted transcripts |
| F8 | `before`, `after` and `count` for arbitrary distributions | In `Hybrid.joint` I derive these comparisons and the count for labelled sessions. | The honest-prover premises, the uniform-row identity, independent site labels and the session size and read budgets |

## The honest prover

For a fixed statement I use the same relation as the extractor. A witness consists of 27 columns on 1,024 rows. All 31 lane values must vanish on each row, and all 133 copy differences must vanish as polynomials. The prover computes the base offset by applying the full balanced observation map to this witness. The prover computes the random part by applying the same map after inserting 8,250 free entries.

Previously the [transcript bound](lean/ZK/Model.lean) took an arbitrary private offset, a function from attempts to decisions, the correctness of both rank checks on publication and an upper bound of 272a on the mean loss. Even a prover who rejected every attempt met the last two conditions. In [Honest.lean](lean/P4/Honest.lean) I replaced the decision function by the following rule. A failed or repeated circle draw causes a retry. A completed draw consists of three distinct parameters outside the excluded set. If the scan fails to produce 21 distinct positions the prover stops with an error. Otherwise the prover compares the ranks of the free and full base maps and tests the two changes of joint rank. The changes must be one when adjoining the selected entries and zero when adjoining the active entries. A failed rank test causes a retry.

I require a completed draw in the support of the attempt distribution on which these rank identities hold. I prove that the prover publishes on this draw. The image of the free map lies in the full image by composition, so equality of dimensions gives equality of images. This proves the offset test for every valid witness even when the base rank drops. The joint test supplies the precise premise for the balanced cancellation and simulation argument in [Ranks.lean](lean/ZK/Ranks.lean). Requiring the absolute ranks 509, 510 and 510 on every publication would exclude some passing tapes.

I also proved a sufficient condition for publication in [Minors.lean](lean/P4/Minors.lean). At one supported draw with a completed triple and scan, take 221 common directions per column. If each of the 27 maps has rank 119 and the products of their images are attainable, the uniform image law in `traces` gives every base output in the free image. At helper rank 209, inclusion in the space of dimension at most 209 cut out by the helper equations gives equality by `helper`. At spare D rank 319 with full rank at most 320, inclusion, vanishing of T on spares and a nonzero T value give the kernel identity by `spareD`.

I assume a projection from the full D image at T = 0 onto 91 coordinates, and an injective linear map from the allowed helper outputs paired with those coordinates into the joint output space. I require that combinations obtained from helper and spare D inputs lift into the joint spare image. By the two image identities every pair lifts. The spare rank is therefore at least 2·209 + 91 = 509. A functional vanishing on spares with a nonzero selected value forces a strict rise. The joint upper bound 510 now forces all three ranks, so `pass_of_ranks` applies. In [Publication.lean](lean/P4/Publication.lean) I used these facts to derive publication at that draw together with the privacy estimate of the labelled experiment below. I have not constructed these projections, embeddings and lifts for the circuit, or proved the existence of such a draw for the circuit. This stronger sufficient condition is separate from the dynamic rank tests in the example.

For each fixed witness and base completion, suppose the helper basis exists. I require a balanced representative for the batch difference and 270 opening-preserving directions with semantic matrix I + ηL. Here L depends on the witness, the completion and the other blocks. Choosing direction coordinates by the inverse of the constant matrix gives this normalisation when the constant matrix is invertible. I proved in [Pencil.lean](lean/P4/Pencil.lean) that the determinant has degree at most 270 and constant coefficient one. At a nonroot the semantic map has rank 270. Thus on a passing draw without basis failure, every bad completion gives a root. I applied [the publication estimate](lean/ZK/Exceptional.lean) before conditioning on any decision. Given basis failure probability at most 2a and probability at most a for any guess of η from the other blocks, the mean loss on publication is at most 272a.

The public maps, attempt law, encoder, errors and simulator are fixed across all satisfying witnesses. The eight independent attempts have matching exhaustion errors. I use the general retry bound with zero loss on exhaustion. The specialisation `Retry.eight` for possibly unequal errors would require a retry rate bound and equal laws on every publication, which the semantic exceptions need not satisfy. I retain the uniform-row identity and the oracle comparisons of the earlier transcript theorem. The attempt input already records the results of the circle and scan samplers. The concrete balanced maps, helper representation, normalised directions and distribution of attempts for the payment circuit remain to be constructed.

In [the example](lean/P4/Example.lean) the public relation requires one entry of column 1 to be zero. The offset repeats an entry of column 0. Two satisfying witnesses give different offsets, while the constant trace of ones violates the relation. A fair bit decides whether the circle draw succeeds, independently of uniform η. The joint ranks are 0, 1 and 1, with 270 free semantic coordinates. The observer receives the ordered reasons and the full vectors of base, joint and semantic observations on publication. This example uses the V2 fields and a fixed triple and sample. The reserved-row continuation draws the ideal experiment independently of the reserved list, so the example tests consistency of the assumptions about the observations and retries.

## Registered soundness over the V2 fields

In [Exact.lean](lean/P4/Exact.lean) I applied the registration construction to the exact-field theorem. Previously the field specialisation required all the identities for the accounting strategy. The generic registration result took the three field sizes as hypotheses. I now derive the identities from the polynomial tables and the three sizes from the field tower and the image of M in F. The conclusion for independent uniform interactive coins remains Pr[Unexplained] ≤ R < 2⁻¹³³. The coding identities, row layout, polynomial tables and BCH+25 Theorem 4.6 remain hypotheses.

## Adaptive oracle reads

I use a typed random oracle with answers in a product of a 256-bit digest and an independent uniform finite string X. On each call the policy can inspect every answer so far and the remaining budget. The experiment starts with an empty table. Repeated calls consume a slot and preserve the table. The policy can recover the full sequence of earlier requests by replaying its deterministic choices from the table. Randomised policies can fix private coins independently before the experiment. Each fresh input names at most two digest fields. A branch hash names both children, and a challenge names a predecessor and a root.

At call i, starting at zero, there are at most i previous digests and 2(i+1) referenced fields including the current input. I charge a fresh answer equal to any of these values. I also charge a local error computed from the table, input and new string. In [Oracle.lean](lean/P4/Oracle.lean) I proved by induction on the remaining reads that if the error probability for every fixed table and input is at most ε, the probability of any charge in Q reads is at most

    Q ε + J(Q),    J(Q) = (C(Q,2) + Q(Q+1))/2²⁵⁶.

In [Merkle.lean](lean/P4/Merkle.lean) I proved uniqueness of an opening along any binary path outside the charges. Removing the newest entry cannot change any successful path from an older referenced root. Indeed the new digest misses the root, and the children of each remaining parent are themselves marked. Removing entries down to and including the root absorption therefore recovers the same payload in the earlier table. Missing branches use a fixed default.

In [Draw.lean](lean/P4/Draw.lean) I derived the local error from a density ratio. A partial sampler may return no challenge. If each successful outcome on an alphabet of size n has mass at most b/n, a set of uniform mass e has unconditional sampled mass at most be. The exact sampler projects a fresh independent product onto the requested stage, for which I proved b = 1.

## From authenticated leaves to extraction

Verification and settlement run in one transaction after staging. The extractor also has access to the ordered log. In [Paths.lean](lean/P4/Paths.lean) the verifier reads 21 leaves in each of the first two trees and the corresponding folded leaves at the parent indices. Each path has length 21. For extraction I complete all three words from the earlier tables. I proved that replacing the supplied observations by these words leaves the first residual polynomial and the second query claim unchanged. Consequently the verifier accepts on the completed words whenever the original checks pass outside the hash charges.

I use a round-by-round error estimate for each fixed message t at each stage i. Under a fresh uniform draw y for that stage, the probability of the predicate `(S i).bad t y` is at most `cost i`. In `per_stage` I derived this from the Pass 3 local estimate with the field cardinalities proved in Lean. This estimate alone does not ensure that the comparisons made at the time of a draw are the ones used in the eventual verification.

The state restoration hypothesis in [Restoration.lean](lean/P4/Restoration.lean) concerns equalities of polynomials and symbols. Fix a function of the earlier table and the current input before running the adversary. This function assigns discrepancy tables to fresh inputs. For every submitted path with consistent hashes I require the following conditions before the verdict.

* The completed messages are a run of a Pass 3 prover on the recovered coins. The public layout relates the AIR to the lane and link equations. On this run the polynomial tables satisfy the Pass 3 identities.
* For every group except the two sumchecks there is a recorded call for the group whose sampled coins and assigned message equal the coins and registered message on the run. A group includes all draws with no intervening prover payload. In particular the three out-of-domain draws form one group and the 29 affine coefficients in G form another.
* In each of the ten semantic rounds the current field coordinate, sent polynomial and all 469 comparison polynomials agree with the recorded call at this round's prefix. In each of the six final rounds the current coordinate and the discrepancy polynomial agree. The rest of the vector on each of these calls may differ. Only the current coordinate is required, even though the model lets the adversary inspect the padding.

The function assigning the tables must work simultaneously for all paths. In particular a reused call cannot receive a different table after a later challenge. I proved that these equalities suffice to exclude all fifteen row events outside the local charges. Applying registration, the deterministic Pass 3 implication and extraction then gives a valid trace of the same pinned tuple. The uniform interactive theorem alone would not justify selecting a transcript from an adaptive log.

In [Transform.lean](lean/P4/Transform.lean) the event is the existence of a submitted transcript with authenticated paths and verifier acceptance for which the extractor on the completed words returns no valid witness. The statement and AIR may vary between submissions. I proved the bound for an arbitrary adaptive policy and submission relation satisfying the restoration hypothesis. I used the per-stage counts over M, F and G from Pass 3. They include the list size 469, the simultaneous triple, 29 independent affine coefficients over G, two folds over G and the 21-element subset of a domain of size 2²¹. Write L = (659/1000)2⁻¹³³. For exact draws the bound is QL + J(Q). For density ratios at most 1+δ it is at most QR + J(Q) + QδR. The more general formula allows ε to be any upper bound on the fifteen products of the density ratios with the individual costs.

Q counts every typed read including preprocessing, failed branches and all verifier reads. An adversary budget alone would omit the cost of checking a proof whose challenges the adversary never queried. The earlier campaign statement required product factorisations per trial, assumed the hash bounds and concerned a union of algebraic events. Here I derived freshness on the first read and the hash bounds within the oracle experiment. I treat a whole block group as a single oracle answer. To apply these bounds to the SHA log in [PROOF128.md](PROOF128.md) still requires the transport from individual squeeze and advance inputs, the reconstruction of the predecessor chain and the restoration equalities for the actual message grammar. The grouped bound does not use the sharper distinction between external reads and submissions in that calculation.

## Sampling the grouped challenges

Write p = 2³¹−1, f = p⁵, U = 2²⁵⁶, a = ⌈U/f⌉/U and c = a/(1−pa). In [Blocks.lean](lean/P4/Blocks.lean) I counted the preimages of each residue by mapping an input to its quotient on division by f. Within a residue class the quotient identifies the input and is smaller than ⌈U/f⌉. The chance of drawing a base element is therefore at most pa. For a target outside M, a first hit costs at most a and reaching another attempt costs at most pa. Induction on the number of remaining draws bounds the mass of any successful output by c because a + pac = c. This covers exhaustion without renormalising. Independent coordinate masses multiply, even with partial draws.

For a fixed coding of the grouped draws the maximum density ratio I use is

    b = max(1, (fa)⁵⁸, ((f−p)c)³),    δ = b − 1.

The exponent 58 counts two F coordinates for each of the 29 affine coefficients over G. The three streams of 16 trials run before the prover supplies any of the three endpoint vectors. The verifier checks distinctness on the resulting triple. In [bounds.py](lean/P4/bounds.py) I checked δ < 2⁻⁹⁵, δR < 2⁻²²⁸ and bL < R using exact fractions. The negative binary logarithms of δ and bL are 95.142031047 and 133.601649630 respectively, rounded. The second figure concerns the linear coefficient per grouped read.

In [Scan.lean](lean/P4/Scan.lean) I proved equivariance of the 64-word scan under any permutation of the domain. A permutation taking any 21-element set to any other gives a bijection on the two fibres of the scan. The successful fibres are disjoint, so each has mass at most 1/C(2²¹,21). The input words here are already uniform indices. The scan retains the first 21 distinct indices as an unordered set, in accordance with the enumeration in Pass 3.

In [Schedule.lean](lean/P4/Schedule.lean) I constructed the grouped sampler, proved that the necessary bijections exist and proved the bound QbL + J(Q) on acceptance without valid extraction. The theorem allows any fixed bijections for decoding residues and packing coordinates. At the query stage the packing can be the identity on a single sample. The fresh grouped answer includes independent unused coordinates for the other stages. The density proof applies to every byte order that induces the specified bijections.

## Erasure and programming

In [Hybrid.lean](lean/P4/Hybrid.lean) each of n sites has an independent uniform label in a space of size U. A key consists of this label and a payload. For a fixed intermediate observation, fix the background oracle, the a earlier query keys, the visible sites, the payload and value functions and the observer's strategy. The functions may inspect visible labels. A hidden label is absent from the observer's initial state and the retained table. The full oracle also stores the hidden entries. The observer adaptively chooses q keys, inspecting each response before the next choice. The state may record the entire interaction. A collision of labels or a match with a previous key's label causes a conflict in the full experiment. The simulator applies the conflict rule to visible sites and programs only the visible table.

I compared both experiments to the retained table without the conflict rule. For each site and each subsequent read I use the query in the erased experiment. When the site is hidden, changing its label cannot affect this query. Holding every other label fixed leaves a single guess, even after a sequence of adaptive reads. Induction on the read index gives equality of all observed states until a hit. The argument also charges pairs of distinct sites and matches against earlier keys. I proved in [Erasure.lean](lean/P4/Erasure.lean) that each of the two distances is at most n(n+a+q)/U.

For n ≤ 151,520,064 and a+q ≤ Q+1 the sum of the two counts is at most B² + 2B(Q+1), with B = 2²⁸. I counted ordered pairs on each side because 2·151520064² ≤ B². The allowance of one additional read is for the public digest. I use the site estimate in [ZK128.md](ZK128.md) to interpret n. The full experiment here starts with independent labels and the truncated private field sampler. Its comparison needs no extra truncation charge, so the earlier nonnegative tail allowance suffices.

In [Composition.lean](lean/P4/Composition.lean) I applied the same public session function to each intermediate observation, including errors. I proved that applying the erased experiment after the row sampler and retries agrees with applying the erased experiment inside the public decoder and error handler. I derived the two distance comparisons and their count, retaining the uniform-row identity and the rank and freshness hypotheses of the honest prover. For Q ≤ 2⁹⁶ every randomised binary test has advantage below 2^(-130.9998). The simulator receives no witness argument.

The model assumes an independent label per site, a designated label field and public functions of visible labels. Deriving that representation from the private seed, the salt and parent derivations and the actual shared byte-string oracle remains open. In particular the background table and prior history can be fixed before the labels, and the budget split is fixed in this model. I have yet to derive the law of the internal calls from lazy sampling or handle an actual private computation on conflict.

## Exact arithmetic and scope

The exact rational values used in the soundness comparison are

    H = C(25487,21) / C(2097152,21)
    k₀ = 529212457110552515
    k₁ = 399246391137247107
    k₂ = 101599241861691146
    R = 152009a + (469·3724² + 14·469 + 29k₀ + k₁ + k₂)a² + 109746(1024c)³ + H
    L = 659 / (1000·2¹³³)
    E(Q) = QbL + (3Q² + Q)/(2·2²⁵⁶).

I computed the inequalities comparing bL, R and δ in Python with integer numerators and denominators. I proved the formula bounding the probability by E(Q) in Lean under the restoration, coding and list-decoding hypotheses. The following values are rounded negative binary logarithms of the exact bounds. They refer to an adversary with the indicated total budget in the grouped experiment.

| Q | E(Q) in bits | QbR + J(Q) in bits |
| ---: | ---: | ---: |
| 1 | 133.601649630 | 133.546340971 |
| 2⁶⁴ | 69.601649630 | 69.546340971 |
| 2⁹⁶ | 37.601649605 | 37.546340948 |
| 2¹²⁰ | 13.240418027 | 13.197178738 |

At Q = 2¹²⁸, J(Q) alone is 3/2 + 2⁻¹²⁹. The resulting probability estimate is vacuous at that budget.

The extraction procedure still uses noncomputable choice. I have no cost result for evaluating it. For a claim about the payment protocol I would also need the concrete code and AIR identities, the simultaneous polynomial assignments at each prefix, the reduction from individual hash calls, the external coding theorem, the honest-prover constructions and the private oracle representation described above. The budgets Q in the soundness and privacy calculations refer to different experiments.

## Focused compilation

I used Lean 4.32.0, release `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, on arm64 Darwin with an existing Mathlib cache. I compiled one file at a time. From `docs/v2-128` I used the following commands, with `FORMAL` set to the prepared AspisFormal project. Each value of `name` is a target from the table in order. The target denotes `lean/$name.lean`. I checked the quintic certificate before compiling the dependent files. I verified the source hashes after the last proof.

```sh
python3 -B lean/Sound/quintic_certificate.py --check
dir="$PWD/lean"
mkdir -p "$dir/.build/Sound" "$dir/.build/ZK" "$dir/.build/P4"
(
  cd "$FORMAL" || exit 1
  export LEAN_PATH="$dir/.build:$LEAN_PATH"
  /usr/bin/time -l lake env lean -M6144 -j1 --root="$dir" \
    -o "$dir/.build/$name.olean" "$dir/$name.lean"
)
python3 -B lean/P4/bounds.py
shasum -a 256 -c lean/ZK.sha256
shasum -a 256 -c lean/P4.sha256
```

I recorded the final successful invocation for each file, including the dependencies. For each invocation I give the revision containing the source I compiled. I measured elapsed seconds, maximum resident set size in bytes and the number of swaps with the system time utility. These figures include Lake startup. They exclude earlier edits that failed elaboration. The last column counts the `#print axioms` results. For all 67 new theorems I obtained exactly `[propext, Classical.choice, Quot.sound]`. Among the dependencies I obtained the same list except for `V2.Sound.Certificate.square` with `[propext, Quot.sound]` and `V2.Sound.pair_count` with `[propext]`. I measured 469.39 s in total for the 18 new files and 687.62 s including 40 dependencies. I ran no package build.

| Target | Source revision | Exit | Wall s | Peak RSS bytes | Swaps | Axiom checks |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `ZK/Uniform` | `600d5f2dd27` | 0 | 16.24 | 2,573,893,632 | 0 | 5 |
| `ZK/Ranks` | `600d5f2dd27` | 0 | 4.63 | 2,603,155,456 | 0 | 9 |
| `ZK/Retry` | `600d5f2dd27` | 0 | 3.69 | 2,599,288,832 | 0 | 12 |
| `ZK/Sampler` | `600d5f2dd27` | 0 | 3.64 | 2,603,532,288 | 0 | 6 |
| `ZK/Composition` | `600d5f2dd27` | 0 | 5.24 | 2,692,775,936 | 0 | 15 |
| `ZK/Model` | `600d5f2dd27` | 0 | 3.70 | 2,671,820,800 | 0 | 3 |
| `ZK/Exceptional` | `600d5f2dd27` | 0 | 3.44 | 2,665,316,352 | 0 | 3 |
| `Sound/Field` | `600d5f2dd27` | 0 | 5.28 | 2,757,541,888 | 0 | 4 |
| `Sound/QuinticStep` | `600d5f2dd27` | 0 | 4.10 | 2,778,529,792 | 0 | 2 |
| `Sound/Powers` | `600d5f2dd27` | 0 | 3.45 | 2,763,243,520 | 0 | 1 |
| `Sound/Quintic` | `600d5f2dd27` | 0 | 3.30 | 2,759,049,216 | 0 | 2 |
| `Sound/Rounds` | `600d5f2dd27` | 0 | 2.34 | 1,805,582,336 | 0 | 5 |
| `Sound/OOD` | `600d5f2dd27` | 0 | 2.39 | 1,814,282,240 | 0 | 4 |
| `Sound/Query` | `600d5f2dd27` | 0 | 2.07 | 1,796,882,432 | 0 | 5 |
| `Sound/Numbers` | `600d5f2dd27` | 0 | 2.48 | 1,817,329,664 | 0 | 4 |
| `Sound/Charges` | `600d5f2dd27` | 0 | 8.31 | 1,804,042,240 | 0 | 5 |
| `Sound/Campaign` | `600d5f2dd27` | 0 | 8.96 | 1,794,818,048 | 0 | 4 |
| `Sound/Proximity` | `600d5f2dd27` | 0 | 8.28 | 1,743,634,432 | 0 | 2 |
| `Sound/Sampler` | `600d5f2dd27` | 0 | 15.64 | 1,788,313,600 | 0 | 5 |
| `Sound/Trials` | `600d5f2dd27` | 0 | 9.75 | 1,817,395,200 | 0 | 4 |
| `Sound/Opening` | `600d5f2dd27` | 0 | 3.32 | 1,820,852,224 | 0 | 3 |
| `Sound/Transcript` | `600d5f2dd27` | 0 | 3.75 | 1,810,776,064 | 0 | 2 |
| `Sound/Failure` | `600d5f2dd27` | 0 | 4.97 | 1,810,448,384 | 0 | 3 |
| `Sound/Johnson` | `600d5f2dd27` | 0 | 4.34 | 1,788,887,040 | 0 | 3 |
| `Sound/ListCaps` | `600d5f2dd27` | 0 | 4.58 | 1,792,819,200 | 0 | 3 |
| `Sound/Record` | `600d5f2dd27` | 0 | 26.35 | 2,715,222,016 | 0 | 3 |
| `Sound/Decision` | `600d5f2dd27` | 0 | 3.70 | 1,834,827,776 | 0 | 3 |
| `Sound/Reconstruction` | `600d5f2dd27` | 0 | 3.00 | 2,021,965,824 | 0 | 3 |
| `Sound/Support` | `600d5f2dd27` | 0 | 4.79 | 2,036,023,296 | 0 | 3 |
| `Sound/QueryBinding` | `600d5f2dd27` | 0 | 2.84 | 2,021,064,704 | 0 | 2 |
| `Sound/Product` | `600d5f2dd27` | 0 | 3.28 | 2,021,785,600 | 0 | 1 |
| `Sound/Binding` | `600d5f2dd27` | 0 | 4.06 | 2,047,393,792 | 0 | 3 |
| `Sound/Semantic` | `600d5f2dd27` | 0 | 3.00 | 2,027,454,464 | 0 | 2 |
| `Sound/Copy` | `600d5f2dd27` | 0 | 3.25 | 2,031,828,992 | 0 | 2 |
| `Sound/Core` | `600d5f2dd27` | 0 | 2.66 | 2,018,541,568 | 0 | 4 |
| `Sound/Extraction` | `600d5f2dd27` | 0 | 2.67 | 2,026,881,024 | 0 | 3 |
| `P4/Pencil` | `d1a501ffcf9` | 0 | 45.48 | 1,799,372,800 | 0 | 1 |
| `P4/Honest` | `d1a501ffcf9` | 0 | 23.87 | 2,685,599,744 | 0 | 2 |
| `P4/Example` | `d1a501ffcf9` | 0 | 9.19 | 2,995,044,352 | 0 | 9 |
| `Sound/Count` | `600d5f2dd27` | 0 | 2.60 | 2,008,236,032 | 0 | 3 |
| `Sound/Guarantee` | `600d5f2dd27` | 0 | 2.97 | 2,762,080,256 | 0 | 3 |
| `Sound/Prefixes` | `600d5f2dd27` | 0 | 2.94 | 2,773,467,136 | 0 | 2 |
| `Sound/Registered` | `600d5f2dd27` | 0 | 12.23 | 2,621,571,072 | 0 | 3 |
| `P4/Exact` | `19f986532dc` | 0 | 44.09 | 2,713,026,560 | 0 | 2 |
| `P4/Oracle` | `1cac480551e` | 0 | 23.44 | 1,716,928,512 | 0 | 6 |
| `P4/Merkle` | `1cac480551e` | 0 | 26.17 | 1,436,041,216 | 0 | 7 |
| `P4/Draw` | `1cac480551e` | 0 | 32.78 | 1,550,336,000 | 0 | 4 |
| `P4/Paths` | `ee206dd03b5` | 0 | 30.33 | 1,801,175,040 | 0 | 2 |
| `P4/Restoration` | `ee206dd03b5` | 0 | 18.39 | 2,766,225,408 | 0 | 3 |
| `P4/Transform` | `ee206dd03b5` | 0 | 99.43 | 1,640,382,464 | 0 | 6 |
| `P4/Blocks` | `ce09781cc1c` | 0 | 45.48 | 1,551,843,328 | 0 | 3 |
| `P4/Scan` | `ce09781cc1c` | 0 | 5.07 | 1,805,336,576 | 0 | 4 |
| `P4/Schedule` | `ce09781cc1c` | 0 | 32.55 | 2,572,419,072 | 0 | 6 |
| `P4/Hybrid` | `ff2bee8918d` | 0 | 18.54 | 2,652,979,200 | 0 | 1 |
| `P4/Erasure` | `ff2bee8918d` | 0 | 4.45 | 2,669,559,808 | 0 | 4 |
| `P4/Composition` | `ff2bee8918d` | 0 | 2.68 | 2,675,769,344 | 0 | 4 |
| `P4/Minors` | `4dafc758e7f` | 0 | 4.43 | 2,706,636,800 | 0 | 2 |
| `P4/Publication` | `4dafc758e7f` | 0 | 3.02 | 2,660,450,304 | 0 | 1 |

The SHA-256 of [the source manifest](lean/P4.sha256) is `896e1cac6fbd2a971fe9e850294aca9d9ee2986c597252548aacaf1b18212faa`. It covers the 18 Lean sources and the exact arithmetic script.

## Previous statements

I give the declarations in their original section contexts. Lean generalises the variables used by each statement. I link each declaration to the file containing its definitions, instances and proof. In the earlier campaign result each trial includes the factorisation of the sample space as a product. The earlier statements here serve for comparison. I did not compile FreshCampaign as a dependency of the new transform.

### [ZK/Model](lean/ZK/Model.lean)

```lean
namespace V2.ZK
open PMF LinearMap Module
open scoped Classical
variable {M F View : Type} [Field M] [Field F] [Fintype M] [Fintype F]
  (P : Public M F) (W : Private P)
variable {A R T : Type}
  (pub : T → Public M F) (priv : ∀ t, Private (pub t))
  (encode : List R → T → Decode M F View)
  (error : List R → Bool → PMF View)

theorem transcript [Fintype A] {U f Q : ℕ} [NeZero U] [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (decode : Fin f ≃ F)
    (p : PMF A) (guard : A → R ⊕ Option T)
    (checks : ∀ a t, guard a = .inr (some t) →
      (priv t).offset ∈ range (pub t).trace ∧ (pub t).O.Pass)
    (exceptional : avg p (publicationLoss pub priv guard) ≤ 272 * atom U f)
    (real sim : PMF View) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (n : ℕ) (reserved : (n : ℝ) = 8 * 3072) (finish : List (Option F) → PMF View)
    (before : Close real (rows (twice decode U) finish n []) (left / (U : ℝ) + tail U))
    (uniform : rows ((uniformOfFintype F).map some) finish n [] =
      retry p guard (actual pub priv encode error) 8 [])
    (after : Close (retry p guard (simulated pub encode error) 8 []) sim (right / (U : ℝ)))
    (k : View → PMF Bool) :
    |yes (real.bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ)

end V2.ZK
```

### [ZK/Exceptional](lean/ZK/Exceptional.lean)

```lean
namespace V2.ZK
open PMF Polynomial
open scoped Classical
variable {F : Type} [Field F]
variable {A E : Type} [Fintype A] (p : PMF A) (other : A → E) (eta : A → F)
  (basisFail : A → Prop) {a : ℝ}
variable {M R T : Type} [Field M] [Fintype M]
  (pub : T → Public M F) (priv : ∀ t, Private (pub t)) (guard : A → R ⊕ Option T)

theorem publication_bound
    (basis : avg p (fun w => if basisFail w then 1 else 0) ≤ 2*a)
    (fresh : ∀ g : E → F, avg p (fun w => if g (other w) = eta w then 1 else 0) ≤ a)
    (D : V M 8250 → E → Polynomial F)
    (degree : ∀ x e, (D x e).natDegree ≤ 270)
    (cause : ∀ x w t, guard w = .inr (some t) → ¬basisFail w →
      ¬Good (pub t) (priv t) x → D x (other w) ≠ 0 ∧ (D x (other w)).eval (eta w) = 0) :
    avg p (publicationLoss pub priv guard) ≤ 272*a

end V2.ZK
```

### [Sound/Guarantee](lean/Sound/Guarantee.lean)

```lean
open Polynomial Finset
open scoped Classical
namespace V2.Sound.IOP
variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))
variable (scan : Scan) (perm : Row ≃ Row) (air : Relation B E)

theorem exact_fields (D : Geometry M F G) (A : Air F G)
    (p : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : Row ≃ Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (laws : ∀ r, Identities D A Record.excluded (run D Record.excluded P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133

end V2.Sound.IOP
```

### [Sound/Registered](lean/Sound/Registered.lean)

```lean
open Polynomial Finset
open scoped Classical
namespace V2.Sound.IOP
variable {B E K I J : Type} [Field B] [Field E] [Field K]
variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
variable (p : Strategy (Game D m))
variable (bits : Bits ≃ Row) (layout : (Fin 27 → Row → E) → Links E)
variable (P : Prover D m) (C : Codes D)
variable (scan : Scan) (perm : Row ≃ Row) (air : Relation B E)

theorem registered_bound (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A m (run D m P r) r p bits layout)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins D m => Unexplained D A m (run D m P r) r scan perm air) ≤ R ∧
    R < unit133

end V2.Sound.IOP
```

### [Sound/FreshCampaign](lean/Sound/FreshCampaign.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound
variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
variable {s : Test → Stage}
variable {Q k : ℕ} (external : Fin Q → Trial s Ω B) (pick : Fin Q → B → Option Test)
    (submit : Fin k → Trial s Ω B) (sha : ℕ → Finset Ω)

theorem fresh_campaign {E K : Type} [Field E] [Fintype E] [Field K] [Fintype K]
    (m : Finset E) [Nonempty (Outside m)] (z : E → K) (x : Nodes K)
    (bch25_theorem_4_6 : BCH25_Theorem_4_6 K)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z)
    [Nonempty B] (reads : Fin Q → Trial (stage m z x) Ω B)
    (payments : Fin k → Trial (stage m z x) Ω B)
    (binding : ∀ i ∈ range (Q+1369*k), prob (sha i) ≤ ((i : ℚ) + 2*((i:ℚ)+1)) / 2^256) :
    prob (campaignLoss reads pick payments sha (failure m z x)) ≤
      Q * readLimit + k * submitLimit + J (Q+1369*k)

end V2.Sound
```

## New statements

I give the full statement of each new theorem, including private lemmas. I omit proof terms and retain the source notation. The source files linked from the headings contain the definitions of the predicates, structures and local instances.

### [P4/Pencil](lean/P4/Pencil.lean)

```lean
open Polynomial LinearMap Module
namespace V2.ZK
variable {F : Type} [Field F] {n : ℕ}

theorem pencil_spec (L : Module.End F (Fin n → F)) :
    (pencil L).natDegree ≤ n ∧ pencil L ≠ 0 ∧
    ∀ z : F, (pencil L).eval z ≠ 0 →
      finrank F (range (z • L + LinearMap.id)) = n

end V2.ZK
```

### [P4/Honest](lean/P4/Honest.lean)

```lean
namespace V2.ZK.Honest
open PMF LinearMap Module V2.Sound.IOP
open scoped Classical
variable {M F A E View : Type} [Field M] [Field F]
variable {m : Finset F} (t : Tape M F m)
variable (draw : A → Tape M F m)

theorem publishes (a b : A) :
    guard draw a = .inr (some b) ↔ (draw a).ready ∧ a = b

variable (air : Relation M F)
variable (c : Computation draw air) (w : ValidTrace air)
variable [Fintype A] [Fintype M] [Fintype F]
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F View) (error : List Reason → Bool → PMF View)

theorem privacy {U f Q : ℕ} [NeZero U] [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (decode : Fin f ≃ F)
    (live : ∃ a ∈ p.support, (draw a).ready)
    (basis : avg p (fun a => if fail a then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun a => if g (other a) = eta a then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x a, (draw a).ready → ¬fail a →
      Directions draw air c v a x (eta a) (L v x (other a)))
    (real : ValidTrace air → PMF View) (sim : PMF View) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (finish : ValidTrace air → List (Option F) → PMF View)
    (before : ∀ v, Close (real v) (rows (twice decode U) (finish v) (8*3072) [])
      (left / (U : ℝ) + tail U))
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (after : Close (retry p (guard draw) (simulated (publicData draw) encode error) 8 [])
      sim (right / (U : ℝ))) (v : ValidTrace air) :
    (∃ a ∈ p.support, guard draw a = .inr (some a)) ∧
    ∀ k : View → PMF Bool,
      |yes ((real v).bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ)

end V2.ZK.Honest
```

### [P4/Example](lean/P4/Example.lean)

```lean
namespace V2.ZK.Example
open Honest PMF LinearMap Module V2.Sound.IOP
open scoped Classical

private theorem finite_F : Finite V2.Sound.F

private theorem card_F_eq : Fintype.card F = f5

private theorem hu256 : (U256 : ℝ) = 2^256

private theorem hf5 : (f5 : ℝ) = ((2 : ℝ)^31 - 1)^5

theorem toyBlocks_pass : toyBlocks.Pass

theorem separates :
    full (witness 0).val ≠ full (witness 1).val ∧ ¬Valid air (fun _ _ => 1)

theorem passes (z : F) :
    (draw (true,z)).ready ∧ guard draw (false,z) = .inl .circle

theorem directions (v : ValidTrace air) (x : V M 8250) (a : Attempt) :
    Directions draw air compute v a x a.2 0

theorem instance_bound (v : ValidTrace air) :
    (∃ a ∈ p.support, guard draw a = .inr (some a)) ∧
    ∀ k : View → PMF Bool,
      |yes ((ideal v).bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ)

end V2.ZK.Example
```

### [P4/Exact](lean/P4/Exact.lean)

```lean
open Polynomial Finset
open scoped Classical
namespace V2.Sound.Concrete

theorem finiteOrder {U : Type} {n : ℕ} (h : Nat.card U = p^n) :
    Finite U

open IOP in
theorem exact_registered (D : Geometry M F G) (A : Air F G)
    (s : Strategy (Game D Record.excluded)) (P : Prover D Record.excluded)
    (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation M F) {bits layout}
    (C : Codes D) (rows : RowLayout D A perm air)
    (tables : ∀ r, Tables D A Record.excluded (run D Record.excluded P r) r s bits layout)
    (bch : BCH25_Theorem_4_6 G) :
    prob (event fun r : Coins D Record.excluded =>
      Unexplained D A Record.excluded (run D Record.excluded P r) r scan perm air) ≤ R ∧
    R < unit133

end V2.Sound.Concrete
```

### [P4/Oracle](lean/P4/Oracle.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
variable {P X : Type}

theorem two (k : Key P) : (refs k).card ≤ 2

theorem marked_size (l : Log P X) : (marked l).card ≤ 3*l.length

theorem increment (i : ℕ) : J (i+1) = J i + hashCost i

variable [Fintype X] [Nonempty X] (bad : Fault P X) {ε : ℚ}

theorem step (law : ∀ l k, prob (event (bad l k)) ≤ ε)
    {i : ℕ} (l : Log P X) (k : Key P) (size : l.length ≤ i) :
    prob (event fun a : Answer X => ¬Safe l k a ∨ bad l k a.2) ≤ ε + hashCost i

theorem adaptive (law : ∀ l k, prob (event (bad l k)) ≤ ε) (policy : Policy P X)
    (n i : ℕ) (l : Log P X) (size : l.length ≤ i) (ok : Clean bad l) :
    prob (event fun w => ¬Clean bad (run policy n l w)) ≤ n*ε + J (i+n) - J i

theorem budget (law : ∀ l k, prob (event (bad l k)) ≤ ε) (policy : Policy P X) (Q : ℕ)
    (win : Log P X → Prop) (sound : ∀ l, Clean bad l → ¬win l) :
    prob (event fun w => win (run policy Q [] w)) ≤ Q*ε + J Q

end V2.Sound.RO
```

### [P4/Merkle](lean/P4/Merkle.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
variable {P X : Type} {bad : Fault P X} {l : Log P X} {k : Key P} {a : Answer X}

theorem recorded (h : (k,a) ∈ l) :
    a.1 ∈ marked l ∧ refs k ⊆ marked l

theorem binding (ok : Clean bad l) (ha : (k,a) ∈ l) {k' : Key P} {b : Answer X}
    (hb : (k',b) ∈ l) (eq : a.1 = b.1) : k = k'

theorem unique (ok : Clean bad l) {r : Digest} {bs : List Bool} {v w : P}
    (h : Opens l r bs v) (g : Opens l r bs w) : v = w

theorem drop_new (safe : Safe l k a) {r : Digest} (hr : r ∈ refs k ∪ marked l)
    {bs : List Bool} {v : P} (op : Opens ((k,a)::l) r bs v) : Opens l r bs v

theorem prior_clean {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a) :
    Clean bad pre ∧ ¬bad pre k a.2

theorem frozen {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a)
    {r : Digest} (hr : r ∈ refs k) {bs : List Bool} {v : P}
    (op : Opens l r bs v) : Opens pre r bs v

theorem authenticated {pre : Log P X} (ok : Clean bad l) (atCall : At l pre k a)
    {r : Digest} (hr : r ∈ refs k) {bs : List Bool} {v : P}
    (op : Opens l r bs v) (fallback : P) : read pre r bs fallback = v

end V2.Sound.RO
```

### [P4/Draw](lean/P4/Draw.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
variable {P X Y : Type} [Fintype X] [Fintype Y]

theorem transfer {draw : X → Option Y} {b : ℚ} (h : Density draw b) (E : Y → Prop) :
    prob (event fun x => ∃ y, draw x = some y ∧ E y) ≤ b * prob (event E)

variable (s : Test → Stage)

theorem local_error (sample : Sampler s X) (book : Book s P X)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    (rbr : ∀ i t, prob (event ((s i).bad t)) ≤ cost i)
    {ε : ℚ} (cap : ∀ i, b i * cost i ≤ ε)
    (l : Log P X) (k : Key P) : prob (event (fault s sample book l k)) ≤ ε

theorem exact_density (i : Test) : Density (exactDraw s i) 1

theorem scaled {b : ℚ} (hb : 0 ≤ b) (i : Test) :
    b * cost i ≤ b * R

end V2.Sound.RO
```

### [P4/Paths](lean/P4/Paths.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
open IOP
variable {B E K P X : Type} [Field B] [Field E] [Field K]

theorem Root.correct {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (r : Root P X) {i : Test} (h : r.absorbed l i)
    {bs : List Bool} {v : P} (op : Opens l r.digest bs v) (zero : P) :
    r.value bs zero = v

variable (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (w : Coins D m) (layout : Layout B E K P)
  (T : Messages B E K) (roots : Roots P X) (leaves : Leaves P)

theorem replace {l : Log P X} {bad : Fault P X} (ok : Clean bad l)
    (auth : Paths D m w layout roots leaves l)
    (acc : Accept D A m (fill layout T leaves) w) :
    Accept D A m (fill layout T (complete layout roots)) w

end V2.Sound.RO
```

### [P4/Restoration](lean/P4/Restoration.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
open IOP
variable {B E K P X : Type} [Field B] [Field E] [Field K] [Fintype E] [Fintype K]
  (D : Geometry B E K) (m : Finset E) [Nonempty (Outside m)]
  (sample : Sampler (Game D m) X) (book : Book (Game D m) P X)
  (l : Log P X) (w : Coins D m) (s : Strategy (Game D m))
local notation "S" => Game D m

theorem clean_draw (ok : Clean (fault S sample book) l)
    {i n t y} (call : Logged D m sample book l i n t y) : ¬(S i).bad t y

theorem outside (ok : Clean (fault S sample book) l)
    (h : Restored D m sample book l w s) : ∀ i, w ∉ rowEvent S s i

variable (A : Air E K) (scan : Scan) (perm : IOP.Row ≃ IOP.Row) (air : Relation B E)

theorem explained (C : Codes D) (rows : RowLayout D A perm air)
    (ok : Clean (fault S sample book) l) {T : Messages B E K}
    (h : Registered D m sample book l w A C T) :
    ¬ Unexplained D A m T w scan perm air

end V2.Sound.RO
```

### [P4/Transform](lean/P4/Transform.lean)

```lean
open Finset
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO
open IOP
variable {P X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
variable (layout : Layout M F G P) (scan : Scan)
  (submit : Log P X → Submission D P X → Prop)
variable (sample : Sampler (Game D Record.excluded) X)
  (book : Book (Game D Record.excluded) P X)

theorem unmarked {bad : Fault P X} {l : Log P X} (ok : Clean bad l) :
      Clean (fun _ _ _ => False) l

theorem extractable (C : Codes D) (restore : Restoration D layout submit sample book C)
    (l : Log P X) (ok : Clean (fault S sample book) l) : ¬win D layout scan submit l

theorem per_stage (bch : BCH25_Theorem_4_6 G) (i : Test) (t : (S i).message) :
    prob (event ((S i).bad t)) ≤ cost i

variable [Fintype X] [Nonempty X]

theorem transform (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G)
    (b : Test → ℚ) (nonneg : ∀ i, 0 ≤ b i)
    (density : ∀ i, Density (sample i) (b i))
    {ε : ℚ} (cap : ∀ i, b i * cost i ≤ ε) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => win D layout scan submit (RO.run policy Q [] w)) ≤ Q * ε + J Q

theorem exact_transform
    (submit' : Log P (Coins D m) → Submission D P (Coins D m) → Prop)
    (book' : Book S P (Coins D m))
    (C : Codes D) (restore : Restoration D layout submit' (exactDraw S) book' C)
    (bch : BCH25_Theorem_4_6 G) (policy : Policy P (Coins D m)) (Q : ℕ) :
    prob (event fun w => win D layout scan submit' (RO.run policy Q [] w)) ≤
      Q * readLimit + J Q

theorem biased_transform (C : Codes D) (restore : Restoration D layout submit sample book C)
    (bch : BCH25_Theorem_4_6 G) (δ : ℚ) (pos : 0 ≤ δ)
    (density : ∀ i, Density (sample i) (1 + δ)) (policy : Policy P X) (Q : ℕ) :
    prob (event fun w => win D layout scan submit (RO.run policy Q [] w)) ≤
      Q * R + J Q + Q * δ * R

end V2.Sound.RO
```

### [P4/Blocks](lean/P4/Blocks.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
variable {Y : Type} {f : ℕ} [NeZero f]

theorem reduction (e : Fin f ≃ Y) (size : (f : ℚ) = base^5) (y : Y) :
    prob (event fun x => reduce e x = y) ≤ atom

variable {X : Type} [Fintype X] [Nonempty X]

theorem outside_mass (m : Finset Y) (g : X → Y) (mass : ∀ y, prob (event fun x => g x = y) ≤ atom)
    (size : (m.card : ℚ) = base) (n : ℕ) (y : Outside m) :
    prob (event fun x => outsideDraw m g n x = some y) ≤ accepted

variable {n : ℕ} {Z : Type}

theorem packed (g : X → Option Y) (decode : (Fin n → Y) ≃ Z) {a : ℚ}
    (law : ∀ y, prob (event fun x => g x = some y) ≤ a) (z : Z) :
    prob (event fun x => pack g decode x = some z) ≤ a^n

end V2.Sound.RO
```

### [P4/Scan](lean/P4/Scan.lean)

```lean
open Finset
open scoped Classical
namespace V2.Sound.RO
variable {I : Type}

theorem equivariant (e : Equiv.Perm I) (n : ℕ) (x : Fin n → I) (s : Finset I) :
    collect n (e ∘ x) (s.map e.toEmbedding) = (collect n x s).map e.toEmbedding

variable [Fintype I]

theorem move (s t : Finset I) (h : s.card = t.card) :
    ∃ e : Equiv.Perm I, s.map e.toEmbedding = t

theorem scan_event (x : Fin 64 → I) (s : (Picked I)) :
    chooseSet x = some s ↔ collect 64 x ∅ = s.val

theorem scan_density [Nonempty I] [Nonempty (Picked I)] : Density (chooseSet (I := I)) 1

end V2.Sound.RO
```

### [P4/Schedule](lean/P4/Schedule.lean)

```lean
open Finset
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO

theorem stream_density (t : Stream) {Z : Type} [Fintype Z]
    (decode : (Fin t.count → t.Y) ≃ Z) :
    Density (pack t.draw decode) (inflation t)

variable (schedule : Test → Stream) (s : Test → Stage)

theorem grouped_density (decode : Packing schedule s) (i : Test) :
    Density (grouped schedule s decode i) (inflation (schedule i))

theorem f_size : (orderF : ℚ) = base^5

variable (e : Fin orderF ≃ F)
variable (D : IOP.Geometry M F G)
local notation "S" => IOP.Game D Record.excluded

theorem encodable : Nonempty (Packing (v2 e) S)

theorem limits (i : Test) : inflation (v2 e i) ≤ factor

theorem scheduled {P : Type} (layout : Layout M F G P) (order : IOP.Scan)
    (submit : Log P (Raw (v2 e)) → Submission D P (Raw (v2 e)) → Prop)
    (book : Book S P (Raw (v2 e))) (decode : Packing (v2 e) S)
    (C : IOP.Codes D) (restore : Restoration D layout submit (grouped (v2 e) S decode) book C)
    (bch : BCH25_Theorem_4_6 G) (policy : Policy P (Raw (v2 e))) (Q : ℕ) :
    prob (event fun w => win D layout order submit (run policy Q [] w)) ≤
      Q * (factor * readLimit) + J Q

end V2.Sound.RO
```

### [P4/Hybrid](lean/P4/Hybrid.lean)

```lean
open scoped Classical
namespace V2.ZK.Hybrid
open PMF
variable {U n a q : ℕ} {P State View : Type}
variable (s : Session U n a q P State View)

theorem agreement (x : Labels n U) (clean : ∀ r, ¬hit s r x) :
    full s x = erased s x ∧ erased s x = programmed s x

end V2.ZK.Hybrid
```

### [P4/Erasure](lean/P4/Erasure.lean)

```lean
open scoped Classical
namespace V2.ZK.Hybrid
open PMF
variable {U n a q : ℕ} [NeZero U] {P State View : Type}
  (s : Session U n a q P State View)

theorem guess (i : Fin n) (g : Labels n U → Fin U)
    (blind : ∀ x y : Labels n U, (∀ j, j ≠ i → x j = y j) → g x = g y)
    (E : Labels n U → Prop) (sub : ∀ x, E x → x i = g x) :
    avg (uniformOfFintype (Labels n U)) (fun x => if E x then 1 else 0) ≤ 1 / (U : ℝ)

theorem rare (r : Site n a q) :
    avg (uniformOfFintype (Labels n U)) (fun x => if hit s r x then 1 else 0) ≤
      1 / (U : ℝ)

theorem compare :
    Close (experiment (full s)) (experiment (erased s)) (calls n a q / (U : ℝ)) ∧
    Close (experiment (erased s)) (experiment (programmed s)) (calls n a q / (U : ℝ))

theorem count {Q : ℕ} (hn : n ≤ internal) (budget : a + q ≤ Q+1) :
    (calls n a q : ℝ) + calls n a q ≤ cap^2 + 2*cap*(Q+1)

end V2.ZK.Hybrid
```

### [P4/Composition](lean/P4/Composition.lean)

```lean
open scoped Classical
namespace V2.ZK.Hybrid
open PMF Honest V2.Sound.IOP
variable {M F A E V₀ P State View : Type} {U n a q : ℕ} [NeZero U]
omit [NeZero U] in
theorem post_rows (k : V₀ → PMF View) (d : PMF (Option F))
    (f : List (Option F) → PMF V₀) (r : ℕ) (xs : List (Option F)) :
    (rows d f r xs).bind k = rows d (fun l => (f l).bind k) r xs

omit [NeZero U] in
theorem post_retry {R T : Type} (k : V₀ → PMF View) (p : PMF A) (g : A → R ⊕ T)
    (f : List R → Option T → PMF V₀) (r : ℕ) (xs : List R) :
    (retry p g f r xs).bind k = retry p g (fun l t => (f l t).bind k) r xs

variable [Fintype V₀] (s : V₀ → Session U n a q P State View)

theorem hybrids (p : PMF V₀) :
    Close (p.bind fun v => experiment (full (s v)))
      (p.bind fun v => experiment (erased (s v))) (calls n a q / (U : ℝ) + tail U) ∧
    Close (p.bind fun v => experiment (erased (s v)))
      (p.bind fun v => experiment (programmed (s v))) (calls n a q / (U : ℝ))

variable [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {m : Finset F} (draw : A → Honest.Tape M F m) (air : Relation M F)
  (c : Computation draw air)
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F V₀) (error : List Reason → Bool → PMF V₀)

theorem joint {f Q : ℕ} [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (live : ∃ i ∈ p.support, (draw i).ready)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (finish : ValidTrace air → List (Option F) → PMF V₀)
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (Honest.guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (v : ValidTrace air) (test : View → PMF Bool) :
    let real := (rows (twice decode U) (finish v) (8*3072) []).bind
      (fun z => experiment (full (s z)))
    let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
      (fun z => experiment (programmed (s z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)

end V2.ZK.Hybrid
```

### [P4/Minors](lean/P4/Minors.lean)

```lean
namespace V2.ZK.Honest
open PMF LinearMap Module
variable {M F G : Type} [Field M] [Field F] [Field G] [Algebra F G]
  [FiniteDimensional F G] {m : Finset F} (t : Tape M F m)

theorem jointRanks (r : Minors t G) : t.joint.Pass

theorem ready_of_minors [Fintype M] (r : Minors t G) : t.ready

end V2.ZK.Honest
```

### [P4/Publication](lean/P4/Publication.lean)

```lean
open scoped Classical
namespace V2.ZK.Hybrid
open PMF Honest V2.Sound.IOP
variable {M F A E V₀ P State View : Type} {U n a q : ℕ} [NeZero U]
variable [Fintype V₀] (s : V₀ → Session U n a q P State View)
variable [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {m : Finset F} (draw : A → Honest.Tape M F m) (air : Relation M F)
  (c : Computation draw air)
  (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F V₀) (error : List Reason → Bool → PMF V₀)

theorem from_minors {G : Type} [Field G] [Algebra F G] [FiniteDimensional F G] {f Q : ℕ} [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (i : A) (hi : i ∈ p.support) (r : Minors (draw i) G)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (finish : ValidTrace air → List (Option F) → PMF V₀)
    (uniform : ∀ v, rows ((uniformOfFintype F).map some) (finish v) (8*3072) [] =
      retry p (Honest.guard draw) (actual (publicData draw) (data draw air c v) encode error) 8 [])
    (v : ValidTrace air) (test : View → PMF Bool) :
    Honest.guard draw i = .inr (some i) ∧
    let real := (rows (twice decode U) (finish v) (8*3072) []).bind
      (fun z => experiment (full (s z)))
    let sim := (retry p (Honest.guard draw) (simulated (publicData draw) encode error) 8 []).bind
      (fun z => experiment (programmed (s z)))
    |yes (real.bind test) - yes (sim.bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)

end V2.ZK.Hybrid
```
