# Aspis V2 mathematical models, pass 6

**Target not yet established.** We seek more than 128 bits of classical security without grinding. After proof staging, verification and settlement, including pool operations, must fit in one transaction within 1,300,000 CU. We worked only on mathematical models. We made no CU measurements and proved no correspondence to Rust or SBF.

We corrected the two probability events from [pass 5](REFEREE-LEAN-P5.md), constructed the payment row relation and its copy tests, and proved that both extractors recover the same witness on a clean accepting log under the restoration and code hypotheses. The publication constants remain conditional. At $Q=2^{128}$ the collision term alone is $J(Q)=3/2+2^{-129}$. We cannot use this reduction to infer the security target. The other outstanding obligations include a proof of the code properties for the actual domain, the correlated-agreement input BCH25 Theorem 4.6, binding of the note commitments and a reduction to payment security.

We kept the historical definitions and hashes intact. All pass 6 results use [the new modules](lean/P6) in addition to the existing model. In particular the old predicates still have their original meanings if imported directly.

### Changes to the hypotheses

| Part | Pass 5 input | Discharged here | Retained or added |
|---|---|---|---|
| F9 | A certificate for an abstract attempt | Circle and scan estimates, common trace directions, vanishing and unit for the terminal coordinate | Four screens, helper prediction bounds and minor implication retained. We require a coefficient chain per screen and use a product draw. |
| F5 | Decoder, auxiliary messages, algebra and transfer | Final coefficient decoding, row layout, copy component, path lifting for checked byte paths | We use the C1 prefix and digest equalities for copy registration. Other tables and transfer remain open. |
| F8 | Observation comparison and wiring | Independent private sampling through stopping, public digest read, tree key separation and protection | The uniform digest calculation uses a linear projection and a guard independent of private draws. The full circuit and its wiring remain open. |
| F6 | Six agreement equations, arbitrary operation parameters and a separate extractor | All six equations, stored pivot row, counts from dimensions and agreement of both winning events on clean logs | Code, restoration, density and local soundness inputs retained. Counts use field operations and callback invocations as separate units. |

## Publication and errors (F9)

Let $p=2^{31}-1$, $f=p^5$, $U=2^{256}$, $N=2^{21}$, $a=\lceil U/f\rceil/U$ and $c=a/(1-pa)$. We use the base field $M$, its quintic extension $F$ and the quadratic extension $G$ of $F$.

### Events and hypotheses

In pass 5 we counted a root only if the specialised polynomial was nonzero. In `Chain.fails` we count every zero evaluation. In particular, a zero polynomial fails at every point. For the root estimate we require a nonzero initial scalar and, at each step, a coefficient equal to the preceding value. The evaluated polynomial gives the next value. By induction up to the first failure the current polynomial contains a nonzero coefficient. Consequently the two failure sets coincide **under this chain condition**. Without the condition the implication from zero evaluation to a root of a nonzero polynomial is false.

The old terminal test counted only the absence of any terminal result after eight rejections. We now test `t.join.isNone`. For independent attempts let $r$ be the probability of rejection and $s$ the probability of a terminal scan error. We proved $E_0=1$ and $E_{k+1}=rE_k+s$ for the probability of leaving without a publication. Thus $E_k\le b^k+ke$ whenever $0\le r\le b\le1$ and $0\le s\le e$. These probabilities refer to the guard experiment. Private sampler failures are accounted for separately in F8.

We removed the supplied bounds on the circle and scan events in `Trial.publication`. Each fresh attempt uses three streams of sixteen independent digests and 64 independent uniform line indices, together with an independent finite nonempty factor. The remaining tape fields may depend on all of them. We charge $3(pa)^{16}+3c$ for empty streams and pairwise coincidences. If the scan fails, all 64 words lie in some set of size 20. We proved

$$
\Pr[\text{scan fails}]\le {N\choose20}(20/N)^{64}\le2^{-679}.
$$

We used $20!\ge 2^{60}$. We did not condition this estimate on passing a rank test.

Write $d=(af)^{10}(cf)^3$. With the remaining premises in `Trial.publication` we proved

$$
\Pr[\text{first attempt misses}]\le
\frac{128520}{N-20}+\frac{15870d}{p}+(47770+70386)c+2a+
3(pa)^{16}+3c+2^{-679}<\frac{612911}{10^7}.
$$

Hence the first-attempt publication probability exceeds $9387089/10^7$ and $E_8<1992/10^{13}$. In the last comparison we weakened the additive term to $8/2^{70}$. We retain the four polynomial screens (21, 65, 18 and 18 coordinates), their degree and prediction bounds, the two helper-coordinate prediction properties and the implication from successful tests to `Minors`. We added a coefficient chain for each screen. No unconditional V2 publication probability follows.

### Concrete matrices

We used the entries of [Matrices](lean/P5/Matrices.lean) directly. We numbered the 8,250 free entries by a bijection with the free row and column pairs. For each of the first 57 blocks there are 108, for each of the next six there are 308, and for the last there are 246. The last block excludes the dependent row. We subtract the row 1023 unit from each inactive free unit. We proved that the inactive sums vanish, that all 221 common directions occur in each of the 27 columns, and that their observed images are exactly the corresponding columns of the trace matrix. The enumeration of independent coins is arbitrary.

| Matrix | Result proved in Lean | Outstanding rank calculation |
|---|---|---|
| Trace, 119 by 221 over $M$ | Rank at least 3 if the line weight of index 240 at node zero is nonzero. At rank 119 the free and full images agree. | A nonzero order 119 minor and its probability estimate |
| Helper, 254 by 817 over $G$ | Rank at least 64 for nonzero fold points | Rank 209 and the 45 independent equations |
| Mask, 416 by 744 over $F$ | Rank at least 64 for nonzero fold points. Adjoining the selected coordinates increases rank strictly. | Rank 319, the upper bound 320 on all mask entries and the projection onto 91 coordinates |
| Joint, 600 by 3,072 over $F$ | The terminal coordinate 188 vanishes on spare and active columns. A selected constant has terminal value one and zero positive part. | Rank at least 509 on spares and at most 510 on the whole matrix |

For the two 64 by 64 minors we chose one usable column in each block of sixteen and proved the off-diagonal zeros from the fold support. In the quadratic extension at least one coordinate of a nonzero diagonal entry is nonzero. We constructed the joint maps with 2,378 spare, 280 selected and 414 active input positions. We proved `Concrete.publish` for the constructed attempt if the circle and scan results exist, the trace has rank 119, and the joint lower and upper bounds in the table hold. The last two inequalities suffice by the strict increase and inclusion of images.

The attempt accepts a point record as input. We still need to derive its entries from the sampled challenges, prove the large minors and degree bounds after denominator clearing and coordinate changes, and prove the helper embedding and joint upper bound. The pivot products in [the earlier numerical calculation](ZK128.md) are outside these kernel proofs. The two corrected events alone do not discharge the screen or rank premises.

## Payment and the byte oracle (F5)

We constructed `Payment.relation` and `Payment.air` using the base-four row permutation, the width-24 Poseidon2 round constants, the public statement fields, the empty roots and the 133 tagged links from [the statement overlay](f5w24_statement.py). We proved the permutation involutive. For any geometry, statement, opening functions, challenges, trace and base witness agreeing on the 27 base columns, the 31 unpermuted witness lanes equal the corresponding verifier lanes after permutation. The copy differences also agree. This discharges `RowLayout` for this pair of definitions. We have not proved that satisfying these lanes implies the intended payment semantics or commitment binding.

We constructed the copy component of `Tables`. The projection of the received C1 base words admits a list of at most 469 candidates by the existing list bound under `Codes D`. For each candidate with a broken link we choose one such link before either draw. We proved that the comparison polynomial has degree at most $133\cdot24=3192$. The guard has degree at most 267, and the reduced numerator has degree at most $132+133=265$. Their product has degree at most 532. We used the same tests for both independent challenge pairs.

We checked the endpoint addresses separately on the producer and consumer sides. Each endpoint occupies one of two slots on an active row and the addresses on each side are distinct. When the guard is nonzero, every slot denominator is nonzero, including the challenge itself for an empty slot. The cleared equation gives the helper as the two producer fractions minus the two consumer fractions. On summing, a disabled edge contributes zero. Grouping repeated poles by multiplicity gives the reduced numerator evaluated at the challenge as the reduced denominator times the active sum. The active sum equals the total minus the inactive sum. This proves both `LogUp` implications, with no nonvanishing premise outside the implication in the definition of `LogUp`.

In `copyAux` we read the first root from the current key at the initial absorption and use its preceding log. In `atCopy` we proved `CopyTests` for the combined strategy given `Codes D` and equality of this absorption's prior log and root digest with those of C1 in the submission. We retain the other auxiliary messages as parameters. The terminal polynomial parser accepts exactly 2,560 bytes encoding 64 coefficients with two quintic components and five canonical little-endian base words per component. We proved the identity with the total decoder on accepted inputs. The total function alone does not validate malformed input.

We reconstructed every prefix and first reply from the byte log. For every lift we proved that an observed key of at least 36 bytes has the same digest in the grouped log. We constructed `Paths` from three parsed absorption records and the 21 triples of checked byte paths. The separate partial function `squeeze` uses only the byte trace, the requested key and the reserved address. It returns no digest on an unmatched request. A successful read is the first byte occurrence with that assignment, and we proved equality with the reserved word under **every** lift. We left the historical tape permutation unchanged.

We have not proved that all accepting executions use matched squeezes, or that the absorption records, ancestral paths and coin draws agree throughout `Wire`. We have no complete `transfer` in `Reader.payment`. The remaining `Tables` obligations are the final evaluation and sumcheck tests, parity and value directions, the batch and fold discrepancies, endpoint law and semantic tests. The opening fields of the input AIR, the geometry, canonical statement validation and the sampler packing remain external to the construction. In particular, restricting to accepted traces with an extra matching premise would not establish the requested transfer.

## Private sampling and tree keys (F8)

In pass 5 we compared the observation with a continuation using all 24,576 reserved pairs. We instead compared independent digest blocks directly with the ideal tape up to the first terminal outcome. We sample three fixture words, reserve two blocks for each of 21,345 legacy and 8,250 trace draws, and reserve two for each of 3,072 private field draws per reached attempt. We treat 21,345 as the padded maximum and discard the legacy outputs after success. We proved the decomposition of two digests into sixteen low 31-bit words and sixteen high bits. We used the first accepted word and charged exhaustion of each stream by $2^{-496}$.

For private extension-field draws let $r_f=(U\bmod f)/U$. On stopping after at most eight attempts, `independentBlocks` bounds the statistical distance to `retry … actual` by

$$
8\left(3/U+29595/2^{496}\right)+8\cdot3072\,r_f^2.
$$

For numerical reference we evaluated the integers separately in Python. We obtained $f=45671926060252476630107084286792841360213803007$, $U\bmod f=381116250383543610507298442165971595567872$ and $\lceil U/f\rceil=2535301206359416914826800145153$. The private sampling bound rounds to $2.66237\cdot10^{-67}$. This excludes programming and algebraic errors.

We proved this for any finite challenge space with a fresh draw from a fixed distribution each time, a guard depending on that draw, and the stated public and private linear observation model. The history of rejections is retained. The proof covers any common terminal encoding and a failure distribution indexed by that history. We project 3,072 uniform coordinates onto the balanced kernel using a linear retraction. This gives the uniform law on that kernel. It does not identify the actual balance assignments or the entries of the prover's observation function. A failure on an unused private pair in a future attempt does not terminate this experiment.

We modelled the unpinned public statement digest by one ordinary read before the private circuit. It consumes one prior position, also on a cache hit. We proved the update and the comparison with cost $(n^2+m(a_0+1+q))/U$ for $a_0$ previous queries, $q$ later queries, $m$ slots and $n$ independent labels under the remaining wiring conditions.

For eight attempts and three trees per attempt, we proved the exact counts $24(3N-1)=150994920$ tree calls and $24(3N)=150994944$ labels including the tree seeds. We modelled salt inputs with a little-endian index, leaf inputs with the three tags and payload lengths 512, 160 and 160, and parents with two child digests. We recover the seed, salt or left child from each input. Equal inputs under injective labels force equal sites. With the root, opened salts and both children of each published parent visible, every unpublished tree input has a hidden designated label. This holds for arbitrary opened-leaf and published-parent sets.

The independent experiment does not instantiate `blocks` for a cached V2 circuit. We have not scheduled the tree, seed, retry and transcript operations together, proved causality and equality of the resulting observations, or handled every other possible key depending only on the algebraic draws. We retain the need for a full wiring proof, adaptive split of the query budget, offset and affine parts of `Perturbation`, and a fresh independent secret seed. We have not derived a new numerical privacy exponent for the prover.

## Extraction and accounting (F6)

We implemented the six agreement functions as mathematical data. We test both fibre residuals for zero, evaluate the line basis columns, transform the four base samples for each channel, project the constant coordinate twice, undo the permutation and test all row and copy equations. The projection is a left inverse on the embedded base field. We used uniqueness of a ring homomorphism from $M$ and the power-basis identity at exponent zero. We proved `Agreement` without an agreement premise.

The new elimination routine has no width or height arguments. We store both parts of the normalised pivot row before updating any other row. Each stored cell contributes its own operation count. For the $256$ by $364$ system one pivot costs $1+364+255\cdot728=186005$ field operations, charging one for inversion. We proved that the metered solver returns the same result as the earlier solver, including the case of a missing pivot.

| Quantity | Proved count or upper bound |
|---|---:|
| Fibre predicates evaluated | 2,097,152 |
| Matrix entries assembled | 93,184 |
| Pivot zero comparisons | 32,896 |
| Elimination field operations | 47,617,280 |
| Witness entries decoded | 27,648 |
| Complete relation checks | 1 |
| Scalar and polynomial zero tests in a full check | 31,877 |

For Merkle lookup we materialise the complete two line tables and the folded table from the three prior logs. For lengths $l_1,l_2,l_3$ we proved a bound of $22(2097152(l_1+l_2)+524288l_3)$ digest comparisons. This is a linear scan of the log at each node. The counts have different units. We have not bounded the field operations inside every callback, array and list costs, or memory consumption of executing the extractor. The table routines, elimination, descent and count of failed equations are computable with appropriate inputs. The concrete geometry, polynomial operations and power-basis projection in the assembled mathematical instance use noncomputable data.

For any clean accepting submission under `Codes D` and `Restoration`, we proved that the two extractors return the **same valid witness**. We kept the old winning event and proved a bound on its union with failure of the new extractor. Under the same code, restoration, BCH25, density and local error hypotheses the probability is at most $Q\varepsilon+J(Q)$ with $J(Q)=(\binom Q2+Q(Q+1))/2^{256}$. This concerns the grouped oracle. Applying it to accepting byte transcripts still requires the transfer and registration obligations described above.

## Reproduction and measurements

We used branch `v2-128-lean-p6` from `9523303d81904a7d73afc3a6e6447352b3c22a29`. The experimental overlay base remains `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. We made no change to the release implementation. We used the existing Lean 4.32.0 project and its built Mathlib. We checked files one at a time, including the smallest changed files before their dependants. We ran no package or frozen-manifest replay.

From the documentation directory we checked the generators and source manifests with the following commands.

```sh
python3 -B lean/Sound/quintic_certificate.py --check
python3 -B lean/P6/parameters.py --check
shasum -a 256 -c lean/ZK.sha256
shasum -a 256 -c lean/P4.sha256
shasum -a 256 -c lean/P5.sha256
shasum -a 256 -c lean/P6.sha256
```

For each target in import order we used the following command with the project directory in `FORMAL`, a shared cache in `CACHE` and a module path such as `P6/Guard` in `target`.

```sh
dir="$PWD/lean"
export LEAN_PATH="$CACHE:${LEAN_PATH:-}"
mkdir -p "$CACHE/$(dirname "$target")"
(
  cd "$FORMAL" || exit 1
  /usr/bin/time -l lake env lean -M6144 -j1 --root="$dir" \
    -o "$CACHE/$target.olean" "$dir/$target.lean"
)
```

The tables give each final successful invocation. The source column identifies a commit with the checked file. Wall time excludes earlier development attempts. We stopped one intermediate check of `P6/TreeSites` (source SHA-256 `7b90fd5526a307ce3d3f0aa442bb085a6b144248652fa280ef3538c3e8e6bfa2`, exit 130, 74.72 s, 3,814,637,568 bytes peak RSS, zero swaps). We replaced the concrete cardinality calculation with `sizesFor` on a symbolic leaf count before specialising to $N$. We used the same memory limit. We corrected an unsupported pretty-printer setting in the signature audit before the successful check.

### Successful checks

We checked the sources in [P6.sha256](lean/P6.sha256) at `c389378b73456043ca9024e5a9b845e799a82457`. The SHA-256 of the manifest is `deb9455df6c5f348a01022d1425cb978dca269e5ac32bee3968594d512552a5e`.

We checked 46 pass 6 modules in 230.28 summed seconds. The largest reported peak RSS was 3,851,190,272 bytes. We recorded 0 swaps and 186 axiom checks.

| Target | Source | Exit | Wall (s) | Peak RSS (bytes) | Swaps | Axiom checks |
|---|---|---:|---:|---:|---:|---:|
| [P6/Parameters](lean/P6/Parameters.lean) | `8774c32ec1e` | 0 | 2.39 | 2,787,573,760 | 0 | 1 |
| [P6/Poseidon](lean/P6/Poseidon.lean) | `8774c32ec1e` | 0 | 2.81 | 3,031,646,208 | 0 | 3 |
| [P6/Lanes](lean/P6/Lanes.lean) | `8774c32ec1e` | 0 | 5.67 | 3,012,542,464 | 0 | 1 |
| [P6/Payment](lean/P6/Payment.lean) | `8774c32ec1e` | 0 | 2.56 | 3,015,786,496 | 0 | 7 |
| [P6/Endpoints](lean/P6/Endpoints.lean) | `bf0dd847c21` | 0 | 8.49 | 3,060,203,520 | 0 | 6 |
| [P6/CopyDegree](lean/P6/CopyDegree.lean) | `bf0dd847c21` | 0 | 2.36 | 3,013,279,744 | 0 | 7 |
| [P6/CopyList](lean/P6/CopyList.lean) | `bf0dd847c21` | 0 | 2.33 | 3,004,448,768 | 0 | 4 |
| [P6/Residues](lean/P6/Residues.lean) | `bf0dd847c21` | 0 | 2.72 | 3,021,881,344 | 0 | 4 |
| [P6/Slots](lean/P6/Slots.lean) | `bf0dd847c21` | 0 | 3.93 | 3,013,017,600 | 0 | 2 |
| [P6/Active](lean/P6/Active.lean) | `bf0dd847c21` | 0 | 5.68 | 3,013,361,664 | 0 | 3 |
| [P6/Copy](lean/P6/Copy.lean) | `bf0dd847c21` | 0 | 2.51 | 3,011,526,656 | 0 | 3 |
| [P6/Payload](lean/P6/Payload.lean) | `b74172db0a0` | 0 | 2.31 | 2,772,189,184 | 0 | 4 |
| [P6/Trace](lean/P6/Trace.lean) | `b74172db0a0` | 0 | 2.48 | 2,775,810,048 | 0 | 3 |
| [P6/Paths](lean/P6/Paths.lean) | `b74172db0a0` | 0 | 2.88 | 2,789,146,624 | 0 | 7 |
| [P6/Lift](lean/P6/Lift.lean) | `b74172db0a0` | 0 | 2.21 | 2,772,664,320 | 0 | 4 |
| [P6/CopyReader](lean/P6/CopyReader.lean) | `bf0dd847c21` | 0 | 3.07 | 3,014,082,560 | 0 | 2 |
| [P6/Terminal](lean/P6/Terminal.lean) | `dfc894b3ad7` | 0 | 3.06 | 3,042,312,192 | 0 | 10 |
| [P6/Layout](lean/P6/Layout.lean) | `816779bae15` | 0 | 7.63 | 3,042,738,176 | 0 | 6 |
| [P6/Minors](lean/P6/Minors.lean) | `816779bae15` | 0 | 2.64 | 3,026,862,080 | 0 | 5 |
| [P6/Free](lean/P6/Free.lean) | `4f7a0c8df12` | 0 | 2.97 | 3,019,735,040 | 0 | 5 |
| [P6/Noise](lean/P6/Noise.lean) | `4f7a0c8df12` | 0 | 8.65 | 3,851,190,272 | 0 | 4 |
| [P6/Joint](lean/P6/Joint.lean) | `dfc894b3ad7` | 0 | 3.01 | 3,029,499,904 | 0 | 8 |
| [P6/Failure](lean/P6/Failure.lean) | `77c22b3d5db` | 0 | 2.66 | 3,030,351,872 | 0 | 8 |
| [P6/Scan](lean/P6/Scan.lean) | `77c22b3d5db` | 0 | 2.24 | 2,770,354,176 | 0 | 3 |
| [P6/Circle](lean/P6/Circle.lean) | `77c22b3d5db` | 0 | 2.49 | 2,784,493,568 | 0 | 3 |
| [P6/Trial](lean/P6/Trial.lean) | `77c22b3d5db` | 0 | 2.46 | 3,018,997,760 | 0 | 5 |
| [P6/Guard](lean/P6/Guard.lean) | `4f7a0c8df12` | 0 | 2.97 | 3,150,299,136 | 0 | 5 |
| [P6/MaskMinor](lean/P6/MaskMinor.lean) | `816779bae15` | 0 | 3.00 | 3,018,801,152 | 0 | 1 |
| [P6/Samples](lean/P6/Samples.lean) | `f80e21b752a` | 0 | 2.50 | 3,021,684,736 | 0 | 5 |
| [P6/Attempts](lean/P6/Attempts.lean) | `f80e21b752a` | 0 | 2.60 | 3,022,045,184 | 0 | 4 |
| [P6/Stop](lean/P6/Stop.lean) | `f80e21b752a` | 0 | 5.66 | 3,019,816,960 | 0 | 1 |
| [P6/Words](lean/P6/Words.lean) | `6351d119b13` | 0 | 2.38 | 3,013,820,416 | 0 | 4 |
| [P6/Schedule](lean/P6/Schedule.lean) | `6351d119b13` | 0 | 2.35 | 3,018,031,104 | 0 | 3 |
| [P6/Route](lean/P6/Route.lean) | `22e0455d258` | 0 | 3.30 | 2,774,450,176 | 0 | 5 |
| [P6/Squeeze](lean/P6/Squeeze.lean) | `22e0455d258` | 0 | 28.05 | 2,684,010,496 | 0 | 4 |
| [P6/Prior](lean/P6/Prior.lean) | `f80e21b752a` | 0 | 2.20 | 2,663,956,480 | 0 | 2 |
| [P6/Forest](lean/P6/Forest.lean) | `cfc20ea85b8` | 0 | 15.12 | 2,959,622,144 | 0 | 3 |
| [P6/TreeSites](lean/P6/TreeSites.lean) | `cfc20ea85b8` | 0 | 21.89 | 2,936,274,944 | 0 | 4 |
| [P6/Pivot](lean/P6/Pivot.lean) | `80877f401ae` | 0 | 1.92 | 2,014,887,936 | 0 | 4 |
| [P6/Merkle](lean/P6/Merkle.lean) | `89c7f04ca39` | 0 | 1.85 | 2,013,134,848 | 0 | 2 |
| [P6/Project](lean/P6/Project.lean) | `89c7f04ca39` | 0 | 2.95 | 3,003,990,016 | 0 | 2 |
| [P6/Sweep](lean/P6/Sweep.lean) | `80877f401ae` | 0 | 1.93 | 2,023,292,928 | 0 | 3 |
| [P6/Run](lean/P6/Run.lean) | `80877f401ae` | 0 | 1.88 | 2,038,497,280 | 0 | 4 |
| [P6/Data](lean/P6/Data.lean) | `89c7f04ca39` | 0 | 2.43 | 3,011,411,968 | 0 | 4 |
| [P6/Win](lean/P6/Win.lean) | `89c7f04ca39` | 0 | 2.47 | 3,015,770,112 | 0 | 4 |
| [P6/Audit](lean/P6/Audit.lean) | `c389378b734` | 0 | 30.62 | 2,837,905,408 | 0 | 4 |

<details>
<summary>Prerequisites in import order</summary>

We checked 82 prerequisite modules in 208.50 summed seconds. The largest reported peak RSS was 3,045,228,544 bytes. We recorded 0 swaps and 309 axiom checks.

| Target | Source | Exit | Wall (s) | Peak RSS (bytes) | Swaps | Axiom checks |
|---|---|---:|---:|---:|---:|---:|
| [Sound/Rounds](lean/Sound/Rounds.lean) | `9523303d819` | 0 | 2.04 | 1,803,272,192 | 0 | 5 |
| [Sound/Query](lean/Sound/Query.lean) | `9523303d819` | 0 | 1.90 | 1,796,259,840 | 0 | 5 |
| [Sound/Numbers](lean/Sound/Numbers.lean) | `9523303d819` | 0 | 2.21 | 1,816,723,456 | 0 | 4 |
| [Sound/Charges](lean/Sound/Charges.lean) | `9523303d819` | 0 | 2.29 | 1,827,045,376 | 0 | 5 |
| [Sound/Campaign](lean/Sound/Campaign.lean) | `9523303d819` | 0 | 1.80 | 1,798,389,760 | 0 | 4 |
| [Sound/OOD](lean/Sound/OOD.lean) | `9523303d819` | 0 | 2.23 | 1,813,200,896 | 0 | 4 |
| [Sound/Sampler](lean/Sound/Sampler.lean) | `9523303d819` | 0 | 2.12 | 1,816,166,400 | 0 | 5 |
| [Sound/Trials](lean/Sound/Trials.lean) | `9523303d819` | 0 | 2.01 | 1,821,179,904 | 0 | 4 |
| [Sound/Proximity](lean/Sound/Proximity.lean) | `9523303d819` | 0 | 1.90 | 1,800,339,456 | 0 | 2 |
| [Sound/Opening](lean/Sound/Opening.lean) | `9523303d819` | 0 | 2.07 | 1,818,148,864 | 0 | 3 |
| [Sound/Transcript](lean/Sound/Transcript.lean) | `9523303d819` | 0 | 1.88 | 1,808,662,528 | 0 | 2 |
| [Sound/Failure](lean/Sound/Failure.lean) | `9523303d819` | 0 | 2.01 | 1,811,873,792 | 0 | 3 |
| [Sound/Johnson](lean/Sound/Johnson.lean) | `9523303d819` | 0 | 1.99 | 1,787,379,712 | 0 | 3 |
| [Sound/ListCaps](lean/Sound/ListCaps.lean) | `9523303d819` | 0 | 1.75 | 1,790,492,672 | 0 | 3 |
| [Sound/Decision](lean/Sound/Decision.lean) | `9523303d819` | 0 | 2.24 | 1,833,762,816 | 0 | 3 |
| [Sound/Reconstruction](lean/Sound/Reconstruction.lean) | `9523303d819` | 0 | 2.08 | 2,021,244,928 | 0 | 3 |
| [Sound/Support](lean/Sound/Support.lean) | `9523303d819` | 0 | 2.21 | 2,035,351,552 | 0 | 3 |
| [Sound/QueryBinding](lean/Sound/QueryBinding.lean) | `9523303d819` | 0 | 2.11 | 2,020,753,408 | 0 | 2 |
| [Sound/Product](lean/Sound/Product.lean) | `9523303d819` | 0 | 2.10 | 2,021,359,616 | 0 | 1 |
| [Sound/Binding](lean/Sound/Binding.lean) | `9523303d819` | 0 | 2.38 | 2,046,771,200 | 0 | 3 |
| [Sound/Semantic](lean/Sound/Semantic.lean) | `9523303d819` | 0 | 2.09 | 2,024,751,104 | 0 | 2 |
| [Sound/Copy](lean/Sound/Copy.lean) | `9523303d819` | 0 | 2.09 | 2,029,682,688 | 0 | 2 |
| [Sound/Core](lean/Sound/Core.lean) | `9523303d819` | 0 | 2.05 | 2,017,361,920 | 0 | 4 |
| [Sound/Extraction](lean/Sound/Extraction.lean) | `9523303d819` | 0 | 2.03 | 2,025,078,784 | 0 | 3 |
| [Sound/Count](lean/Sound/Count.lean) | `9523303d819` | 0 | 1.86 | 2,006,974,464 | 0 | 3 |
| [Sound/Field](lean/Sound/Field.lean) | `9523303d819` | 0 | 4.39 | 2,755,264,512 | 0 | 4 |
| [Sound/QuinticStep](lean/Sound/QuinticStep.lean) | `9523303d819` | 0 | 2.59 | 2,776,678,400 | 0 | 2 |
| [Sound/Powers](lean/Sound/Powers.lean) | `9523303d819` | 0 | 2.35 | 2,760,704,000 | 0 | 1 |
| [Sound/Quintic](lean/Sound/Quintic.lean) | `9523303d819` | 0 | 2.37 | 2,757,197,824 | 0 | 2 |
| [Sound/Record](lean/Sound/Record.lean) | `9523303d819` | 0 | 2.29 | 2,757,820,416 | 0 | 3 |
| [Sound/Guarantee](lean/Sound/Guarantee.lean) | `9523303d819` | 0 | 2.32 | 2,760,966,144 | 0 | 3 |
| [Sound/Prefixes](lean/Sound/Prefixes.lean) | `9523303d819` | 0 | 2.40 | 2,771,222,528 | 0 | 2 |
| [Sound/Registered](lean/Sound/Registered.lean) | `9523303d819` | 0 | 2.36 | 2,765,963,264 | 0 | 3 |
| [P4/Exact](lean/P4/Exact.lean) | `9523303d819` | 0 | 2.17 | 2,753,806,336 | 0 | 2 |
| [P4/Pencil](lean/P4/Pencil.lean) | `9523303d819` | 0 | 12.46 | 2,035,974,144 | 0 | 1 |
| [ZK/Uniform](lean/ZK/Uniform.lean) | `9523303d819` | 0 | 4.93 | 2,581,807,104 | 0 | 5 |
| [ZK/Ranks](lean/ZK/Ranks.lean) | `9523303d819` | 0 | 2.98 | 2,602,254,336 | 0 | 9 |
| [ZK/Retry](lean/ZK/Retry.lean) | `9523303d819` | 0 | 2.43 | 2,596,372,480 | 0 | 12 |
| [ZK/Sampler](lean/ZK/Sampler.lean) | `9523303d819` | 0 | 2.37 | 2,601,025,536 | 0 | 6 |
| [ZK/Composition](lean/ZK/Composition.lean) | `9523303d819` | 0 | 3.43 | 2,689,662,976 | 0 | 15 |
| [ZK/Model](lean/ZK/Model.lean) | `9523303d819` | 0 | 2.44 | 2,669,527,040 | 0 | 3 |
| [ZK/Exceptional](lean/ZK/Exceptional.lean) | `9523303d819` | 0 | 2.39 | 2,663,874,560 | 0 | 3 |
| [P4/Honest](lean/P4/Honest.lean) | `9523303d819` | 0 | 2.88 | 2,693,365,760 | 0 | 2 |
| [P5/Matrices](lean/P5/Matrices.lean) | `9523303d819` | 0 | 2.68 | 3,019,243,520 | 0 | 4 |
| [P4/Oracle](lean/P4/Oracle.lean) | `9523303d819` | 0 | 2.05 | 1,822,490,624 | 0 | 6 |
| [P4/Draw](lean/P4/Draw.lean) | `9523303d819` | 0 | 1.81 | 1,801,551,872 | 0 | 4 |
| [P4/Blocks](lean/P4/Blocks.lean) | `9523303d819` | 0 | 2.13 | 1,825,882,112 | 0 | 3 |
| [P4/Scan](lean/P4/Scan.lean) | `9523303d819` | 0 | 1.83 | 1,803,075,584 | 0 | 4 |
| [P4/Merkle](lean/P4/Merkle.lean) | `9523303d819` | 0 | 1.80 | 1,800,814,592 | 0 | 7 |
| [P4/Restoration](lean/P4/Restoration.lean) | `9523303d819` | 0 | 2.36 | 2,772,090,880 | 0 | 3 |
| [P4/Paths](lean/P4/Paths.lean) | `9523303d819` | 0 | 1.84 | 1,816,444,928 | 0 | 2 |
| [P4/Transform](lean/P4/Transform.lean) | `9523303d819` | 0 | 2.70 | 2,777,743,360 | 0 | 6 |
| [P4/Schedule](lean/P4/Schedule.lean) | `9523303d819` | 0 | 5.01 | 2,791,178,240 | 0 | 6 |
| [P5/Exchange](lean/P5/Exchange.lean) | `9523303d819` | 0 | 2.35 | 2,775,678,976 | 0 | 5 |
| [P5/Packing](lean/P5/Packing.lean) | `9523303d819` | 0 | 2.24 | 2,771,697,664 | 0 | 2 |
| [P5/Causal](lean/P5/Causal.lean) | `9523303d819` | 0 | 2.44 | 2,776,514,560 | 0 | 4 |
| [P5/Grammar](lean/P5/Grammar.lean) | `9523303d819` | 0 | 2.65 | 2,776,154,112 | 0 | 3 |
| [P5/Reserve](lean/P5/Reserve.lean) | `9523303d819` | 0 | 2.28 | 2,775,531,520 | 0 | 5 |
| [P5/Numbers](lean/P5/Numbers.lean) | `9523303d819` | 0 | 2.74 | 2,787,409,920 | 0 | 7 |
| [P5/Transport](lean/P5/Transport.lean) | `9523303d819` | 0 | 2.65 | 2,780,594,176 | 0 | 3 |
| [P5/Predecessor](lean/P5/Predecessor.lean) | `9523303d819` | 0 | 2.32 | 2,777,006,080 | 0 | 3 |
| [P5/Book](lean/P5/Book.lean) | `9523303d819` | 0 | 2.63 | 2,787,622,912 | 0 | 2 |
| [P5/Recovery](lean/P5/Recovery.lean) | `9523303d819` | 0 | 2.43 | 2,784,264,192 | 0 | 2 |
| [P5/Reader](lean/P5/Reader.lean) | `9523303d819` | 0 | 2.35 | 2,774,220,800 | 0 | 1 |
| [P5/Wire](lean/P5/Wire.lean) | `9523303d819` | 0 | 2.42 | 2,780,594,176 | 0 | 2 |
| [P5/Directions](lean/P5/Directions.lean) | `9523303d819` | 0 | 2.59 | 2,677,587,968 | 0 | 3 |
| [P4/Minors](lean/P4/Minors.lean) | `9523303d819` | 0 | 3.08 | 2,703,753,216 | 0 | 2 |
| [P5/Rate](lean/P5/Rate.lean) | `9523303d819` | 0 | 2.40 | 2,778,398,720 | 0 | 3 |
| [P5/Screen](lean/P5/Screen.lean) | `9523303d819` | 0 | 3.63 | 3,027,271,680 | 0 | 3 |
| [P5/Liveness](lean/P5/Liveness.lean) | `9523303d819` | 0 | 2.94 | 3,045,228,544 | 0 | 2 |
| [P4/Hybrid](lean/P4/Hybrid.lean) | `9523303d819` | 0 | 3.11 | 2,663,038,976 | 0 | 1 |
| [P4/Erasure](lean/P4/Erasure.lean) | `9523303d819` | 0 | 2.62 | 2,668,347,392 | 0 | 4 |
| [P4/Composition](lean/P4/Composition.lean) | `9523303d819` | 0 | 2.28 | 2,674,835,456 | 0 | 4 |
| [P5/Rows](lean/P5/Rows.lean) | `9523303d819` | 0 | 2.58 | 2,676,391,936 | 0 | 7 |
| [P5/Lazy](lean/P5/Lazy.lean) | `9523303d819` | 0 | 2.31 | 2,668,593,152 | 0 | 1 |
| [P5/Session](lean/P5/Session.lean) | `9523303d819` | 0 | 2.88 | 2,691,989,504 | 0 | 3 |
| [P5/Privacy](lean/P5/Privacy.lean) | `9523303d819` | 0 | 2.63 | 2,676,637,696 | 0 | 5 |
| [P5/RawRows](lean/P5/RawRows.lean) | `9523303d819` | 0 | 2.47 | 2,678,030,336 | 0 | 5 |
| [P5/Eliminate](lean/P5/Eliminate.lean) | `9523303d819` | 0 | 2.22 | 1,644,150,784 | 0 | 7 |
| [P5/Dense](lean/P5/Dense.lean) | `9523303d819` | 0 | 2.07 | 2,084,372,480 | 0 | 6 |
| [P5/Lookup](lean/P5/Lookup.lean) | `9523303d819` | 0 | 1.88 | 1,803,747,328 | 0 | 5 |
| [P5/Extract](lean/P5/Extract.lean) | `9523303d819` | 0 | 2.11 | 2,041,004,032 | 0 | 5 |

</details>

### Axioms and full statements

We recorded all 184 public theorem statements from `#check @` in [Audit](lean/P6/Audit.lean). Lean suppresses the terms witnessing two index inequalities with `⋯`. The source files contain the definitions and proofs. The 258 private lemmas comprise 256 counts on blocks of sixteen and two coordinate lemmas. Their applications occur in the audited proofs. We introduced no axioms or proof placeholders.

Across pass 6 the results of `#print axioms` were as follows.

- 159 with `[propext, Classical.choice, Quot.sound]`.
- 14 with `[propext, Quot.sound]` for `V2.Dense.Metered.filterSpec`, `V2.Sound.IOP.Payment.involution`, `V2.Sound.IOP.Payment.swap`, `V2.Sound.RO.Exchange.Payload.lastByte`, `V2.Sound.RO.Exchange.dropPrefix`, `V2.Sound.RO.Exchange.lastRead`, `V2.Sound.RO.Exchange.prefix_step`, `V2.ZK.Concrete.column_spec`, `V2.ZK.Concrete.includes`, `V2.ZK.Concrete.member`, `V2.ZK.Concrete.unique`, `V2.ZK.Concrete.unselected`, `V2.ZK.Concrete.widthCap`, `V2.ZK.Hybrid.Lazy.Forest.address`.
- 10 with `[propext]` for `V2.Sound.IOP.Payment.used`, `V2.Sound.IOP.Payment.usedSide`, `V2.ZK.Concrete.activeSize`, `V2.ZK.Concrete.block`, `V2.ZK.Concrete.commonSize`, `V2.ZK.Concrete.inactiveSize`, `V2.ZK.Concrete.join`, `V2.ZK.Concrete.localCount`, `V2.ZK.Concrete.spareSize`, `V2.ZK.Concrete.splitCount`.
- 3 with `[]` for `V2.Sound.IOP.Payment.length_edges`, `V2.Sound.IOP.Payment.widths`, `V2.ZK.Concrete.sizes`.

We also checked the definitions `V2.Sound.IOP.Payment.lanes`, `V2.Sound.IOP.Payment.poseidon`. All prerequisite checks used subsets of the same three standard axioms.

<details>
<summary>Active</summary>

```lean
V2.Sound.IOP.Payment.sumSlots : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (z : V2.Sound.F × V2.Sound.F) {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  V2.Sound.IOP.Payment.Side f →
    ∀ (j : ℕ),
      ∑ i, V2.Sound.IOP.Payment.cut (fun r => V2.Sound.IOP.Payment.share s a z (V2.Sound.IOP.Payment.readRow r) f j) i =
        ∑ k, if (f (V2.Sound.IOP.Payment.edge k)).slot = j then V2.Sound.IOP.Payment.term s a z k f else 0
V2.Sound.IOP.Payment.sumPair : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (z : V2.Sound.F × V2.Sound.F) {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  V2.Sound.IOP.Payment.Side f →
    ∑ i, V2.Sound.IOP.Payment.cut (V2.Sound.IOP.Payment.pair s a z f) i = ∑ k, V2.Sound.IOP.Payment.term s a z k f
V2.Sound.IOP.Payment.summed : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (z : V2.Sound.F × V2.Sound.F),
  Polynomial.eval z.2 ((V2.Sound.IOP.Payment.links s a).guard z.1) ≠ 0 →
    ∀ (u : V2.Sound.IOP.Row → V2.Sound.F),
      (∀ (i : V2.Sound.IOP.Row),
          V2.ZK.Concrete.inactive ↑(V2.Sound.IOP.Payment.number i) = false →
            V2.Sound.IOP.Payment.copyLane s a (V2.Sound.IOP.Payment.readRow i) z (u i) = 0) →
        ∑ i, V2.Sound.IOP.Payment.cut u i =
          V2.Sound.IOP.Payment.reciprocal (V2.Sound.IOP.Payment.links s a) z (V2.Sound.IOP.Payment.links s a).src -
            V2.Sound.IOP.Payment.reciprocal (V2.Sound.IOP.Payment.links s a) z (V2.Sound.IOP.Payment.links s a).dst
```

</details>

<details>
<summary>Attempts</summary>

```lean
@V2.ZK.Hybrid.Lazy.PrivateDraws.constant : ∀ {W A : Type} [Fintype A] (p : PMF A) (k l : A → PMF W) {d : ℝ},
  (∀ (x : A), V2.ZK.Close (k x) (l x) d) → V2.ZK.Close (p.bind k) (p.bind l) d
@V2.ZK.Hybrid.Lazy.PrivateDraws.fixtureLaw : ∀ {W : Type} (U : ℕ) [inst : NeZero U] (fail next : PMF W),
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.fixture U fail next) next (1 / ↑U)
@V2.ZK.Hybrid.Lazy.PrivateDraws.stageLaw : ∀ {F W : Type} [inst : Field F] [inst_1 : Fintype F] {f : ℕ}
  [inst_2 : NeZero f] (e : Fin f ≃ F) (U : ℕ) [inst_3 : NeZero U] (fail : PMF W)
  (k : V2.ZK.V V2.Sound.M 8250 → V2.ZK.V F 3072 → PMF W),
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.stage e U fail k)
    ((PMF.uniformOfFintype (V2.ZK.V V2.Sound.M 8250)).bind fun x => (PMF.uniformOfFintype (V2.ZK.V F 3072)).bind (k x))
    (V2.ZK.Hybrid.Lazy.PrivateDraws.charge U f)
@V2.ZK.Hybrid.Lazy.PrivateDraws.coinsLaw : ∀ {F : Type} [inst : Field F] [inst_1 : Fintype F]
  (P : V2.ZK.Public V2.Sound.M F),
  PMF.map (⇑(V2.ZK.Hybrid.Lazy.PrivateDraws.coins P)) (PMF.uniformOfFintype (V2.ZK.V F 3072)) =
    PMF.uniformOfFintype ↥(V2.ZK.Hybrid.Lazy.Balanced P)
```

</details>

<details>
<summary>Circle</summary>

```lean
@V2.Sound.RO.outside_abort : ∀ {X Y : Type} [inst : Fintype X] [Nonempty X] (m : Finset Y) (g : X → Y),
  (∀ (y : Y), V2.Sound.prob (V2.Sound.event fun x => g x = y) ≤ V2.Sound.atom) →
    ↑m.card = V2.Sound.base →
      ∀ (n : ℕ),
        V2.Sound.prob (V2.Sound.event fun x => V2.Sound.RO.outsideDraw m g n x = none) ≤
          (V2.Sound.base * V2.Sound.atom) ^ n
@V2.Sound.RO.triple_abort : ∀ {X Y : Type} [inst : Fintype X] [Nonempty X] (g : X → Option Y) {a b : ℚ},
  V2.Sound.prob (V2.Sound.event fun x => g x = none) ≤ a →
    (∀ (y : Y), V2.Sound.prob (V2.Sound.event fun x => g x = some y) ≤ b) →
      0 ≤ b → V2.Sound.prob (V2.Sound.event fun x => V2.Sound.RO.triple g x = none) ≤ 3 * a + 3 * b
V2.Sound.RO.circle_abort : ∀ (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F),
  V2.Sound.prob (V2.Sound.event fun x => V2.Sound.RO.circles e x = none) ≤ V2.Sound.RO.Rate.circle
```

</details>

<details>
<summary>Copy</summary>

```lean
V2.Sound.IOP.Payment.activeSum : ∀ (h : V2.Sound.IOP.Row → V2.Sound.F),
  (∑ i, h i - ∑ i, if V2.ZK.Concrete.inactive ↑(V2.Sound.IOP.Payment.number i) = true then h i else 0) =
    ∑ i, V2.Sound.IOP.Payment.cut h i
V2.Sound.IOP.Payment.logUp : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (opening : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (v : V2.Sound.IOP.Tuple V2.Sound.F),
  have z := w V2.Sound.Test.copy;
  have L := V2.Sound.IOP.Payment.links s (V2.Sound.IOP.trace D v);
  V2.Sound.IOP.LogUp D (V2.Sound.IOP.Payment.air s opening) V2.Sound.Record.excluded w L z.1 31 0 1 v ∧
    V2.Sound.IOP.LogUp D (V2.Sound.IOP.Payment.air s opening) V2.Sound.Record.excluded w L z.2 32 2 3 v
V2.Sound.IOP.Payment.copyTests : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (opening : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (C : V2.Sound.IOP.Codes D)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G)
  (p : V2.Sound.Strategy (V2.Sound.IOP.Game D V2.Sound.Record.excluded)),
  V2.Sound.IOP.msg D V2.Sound.Record.excluded w p V2.Sound.Test.copy = V2.Sound.IOP.Payment.copies s D C T.base →
    V2.Sound.IOP.CopyTests D (V2.Sound.IOP.Payment.air s opening) V2.Sound.Record.excluded T w p
      (V2.Sound.IOP.Payment.links s)
```

</details>

<details>
<summary>CopyDegree</summary>

```lean
V2.Sound.IOP.Payment.widths : ∀ (i : V2.Sound.IOP.Link),
  (V2.Sound.IOP.Payment.edge i).src.width ≤ 24 ∧ (V2.Sound.IOP.Payment.edge i).dst.width ≤ 24
V2.Sound.IOP.Payment.compareBound : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (i : V2.Sound.IOP.Link), ((V2.Sound.IOP.Payment.links s a).compare i).natDegree ≤ 3192
V2.Sound.IOP.Payment.rootsBound : ∀ (v : Finset V2.Sound.F), (V2.Sound.IOP.Links.roots v).natDegree ≤ v.card
V2.Sound.IOP.Payment.valuesBound : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (x : V2.Sound.F)
  (v : V2.Sound.IOP.Link → Polynomial V2.Sound.F), (L.values x v).card ≤ 133
V2.Sound.IOP.Payment.residuesBound : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (x : V2.Sound.F)
  (v : V2.Sound.IOP.Link → Polynomial V2.Sound.F), (L.residues x v).natDegree ≤ 132
V2.Sound.IOP.Payment.numeratorBound : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (x : V2.Sound.F),
  (L.guard x * L.numerator x).natDegree ≤ 532
V2.Sound.IOP.Payment.trial : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (i : V2.Sound.IOP.Link), (V2.Sound.IOP.Payment.links s a).Trial i (V2.Sound.IOP.Payment.test s a i)
```

</details>

<details>
<summary>CopyList</summary>

```lean
@V2.Sound.IOP.Payment.cover : ∀ {Y : Type} [Nonempty Y] {P : Y → Prop} {n : ℕ},
  (∃ s, (∀ (y : Y), y ∈ s ↔ P y) ∧ s.card ≤ n) → ∃ f, ∀ (y : Y), P y → ∃ j, f j = y
V2.Sound.IOP.Payment.projected : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G),
  V2.Sound.IOP.Codes D →
    ∀ (t : V2.Sound.Circle → Fin 27 → V2.Sound.M),
      ∃ f,
        ∀ (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G),
          T.base = t → ∀ (y : Fin 27 → Polynomial V2.Sound.F), V2.Sound.IOP.projectedList D T y → ∃ j, f j = y
V2.Sound.IOP.Payment.chosen : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (h : ∃ i, (V2.Sound.IOP.Payment.links s a).broken i),
  (V2.Sound.IOP.Payment.links s a).Trial h.choose (V2.Sound.IOP.Payment.chooseTest s a)
V2.Sound.IOP.Payment.captures : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (C : V2.Sound.IOP.Codes D)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (u : V2.Sound.IOP.Payment.ListWord),
  V2.Sound.IOP.projectedList D T u →
    have L := V2.Sound.IOP.Payment.links s fun j => D.read (u j);
    (∃ i, L.broken i) →
      ∃ i,
        L.broken i ∧
          ∃ j,
            have pair := V2.Sound.IOP.Payment.copies s D C T.base j;
            L.Trial i pair.1 ∧ L.Trial i pair.2
```

</details>

<details>
<summary>CopyReader</summary>

```lean
@V2.Sound.RO.Exchange.readCopy : ∀ {X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (C : V2.Sound.IOP.Codes D) (s : V2.Sound.IOP.Payment.Statement)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (pick : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X)
  (rest : V2.Sound.RO.Exchange.Auxiliary D X) (b : V2.Sound.RO.Exchange.PathData X)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded),
  V2.Sound.IOP.msg D V2.Sound.Record.excluded w
      (V2.Sound.RO.Exchange.combine D
        (V2.Sound.RO.Exchange.readPrefix D layout pick V2.Sound.RO.Exchange.Payload.decode
          (V2.Sound.RO.Exchange.copyAux D C s layout rest))
        b)
      V2.Sound.Test.copy =
    V2.Sound.IOP.Payment.copies s D C fun x =>
      (layout.c1
          (V2.Sound.RO.read (b V2.Sound.Test.copy 0).pre (b V2.Sound.Test.copy 0).root (layout.path x.1) layout.zero)
          x.2).1
@V2.Sound.RO.Exchange.atCopy : ∀ {X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (C : V2.Sound.IOP.Codes D) (s : V2.Sound.IOP.Payment.Statement)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (pick : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X)
  (rest : V2.Sound.RO.Exchange.Auxiliary D X) (u : V2.Sound.RO.Submission D V2.Sound.RO.Exchange.Bytes X)
  (b : V2.Sound.RO.Exchange.PathData X),
  (b V2.Sound.Test.copy 0).pre = u.roots.first.pre →
    (b V2.Sound.Test.copy 0).root = u.roots.first.digest →
      ∀ (opening : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G),
        V2.Sound.IOP.CopyTests D (V2.Sound.IOP.Payment.air s opening) V2.Sound.Record.excluded
          (V2.Sound.RO.Exchange.completed D layout u) u.w
          (V2.Sound.RO.Exchange.combine D
            (V2.Sound.RO.Exchange.readPrefix D layout pick V2.Sound.RO.Exchange.Payload.decode
              (V2.Sound.RO.Exchange.copyAux D C s layout rest))
            b)
          (V2.Sound.IOP.Payment.links s)
```

</details>

<details>
<summary>Data</summary>

```lean
@V2.Dense.Metered.noFailures : ∀ {I : Type} [inst : Fintype I] (p : I → Bool),
  V2.Dense.Metered.failures p = 0 ↔ ∀ (i : I), p i = true
@V2.Dense.Metered.valid : ∀ {B E : Type} [inst : Field E] [inst_1 : DecidableEq E] [inst_2 : DecidableEq (Polynomial E)]
  (R : V2.Sound.IOP.Relation B E) (a : V2.Sound.IOP.Witness B),
  V2.Dense.Metered.inspect 0 R a = 0 ↔ V2.Sound.IOP.Valid R a
V2.Dense.Metered.size : Fintype.card (V2.Sound.IOP.Row × Fin 31) + Fintype.card V2.Sound.IOP.Link = 31877
V2.Dense.Metered.agreement : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (T : V2.Sound.IOP.Messages V2.Sound.M V2.Sound.F V2.Sound.G) (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded)
  (perm : V2.Sound.IOP.Row ≃ V2.Sound.IOP.Row) (R : V2.Sound.IOP.Relation V2.Sound.M V2.Sound.F),
  V2.Dense.Agreement D V2.Sound.Record.excluded T w perm R (V2.Dense.Metered.data D T w perm R)
```

</details>

<details>
<summary>Endpoints</summary>

```lean
V2.Sound.IOP.Payment.used : ∀ (i : V2.Sound.IOP.Link),
  V2.Sound.IOP.Payment.occupied (V2.Sound.IOP.Payment.edge i).src ∧
    V2.Sound.IOP.Payment.occupied (V2.Sound.IOP.Payment.edge i).dst
V2.Sound.IOP.Payment.distinctSlots : ∀ (l : List ℕ),
  List.IsChain (fun x1 x2 => x1 < x2) (V2.Sound.IOP.Payment.sorted l) → l.Nodup
V2.Sound.IOP.Payment.srcSlots : (List.map (V2.Sound.IOP.Payment.address ∘ V2.Sound.IOP.Payment.Edge.src)
    V2.Sound.IOP.Payment.edges).Nodup
V2.Sound.IOP.Payment.dstSlots : (List.map (V2.Sound.IOP.Payment.address ∘ V2.Sound.IOP.Payment.Edge.dst)
    V2.Sound.IOP.Payment.edges).Nodup
@V2.Sound.IOP.Payment.usedSide : ∀ {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  V2.Sound.IOP.Payment.Side f →
    ∀ (i : V2.Sound.IOP.Link), V2.Sound.IOP.Payment.occupied (f (V2.Sound.IOP.Payment.edge i))
@V2.Sound.IOP.Payment.unique : ∀ {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  V2.Sound.IOP.Payment.Side f →
    ∀ {i j : V2.Sound.IOP.Link},
      (f (V2.Sound.IOP.Payment.edge i)).r = (f (V2.Sound.IOP.Payment.edge j)).r →
        (f (V2.Sound.IOP.Payment.edge i)).slot = (f (V2.Sound.IOP.Payment.edge j)).slot → i = j
```

</details>

<details>
<summary>Failure</summary>

```lean
@V2.ZK.Honest.Chain.zero : ∀ {A K E : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {s : V2.ZK.Honest.Screen p K E n d a} (x : A) (j : Fin n), s.test j (s.other j x) = 0 → V2.ZK.Honest.Chain.fails s x
@V2.ZK.Honest.Chain.survives : ∀ {A K E : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {s : V2.ZK.Honest.Screen p K E n d a} (c : V2.ZK.Honest.Chain s) (x : A),
  ¬V2.ZK.Honest.Screen.fails p s x → ∀ (i : Fin (n + 1)), c.state i x ≠ 0
@V2.ZK.Honest.Chain.firstRoot : ∀ {A K E : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {s : V2.ZK.Honest.Screen p K E n d a} (c : V2.ZK.Honest.Chain s) (x : A),
  V2.ZK.Honest.Chain.fails s x ↔ V2.ZK.Honest.Screen.fails p s x
@V2.ZK.Honest.Chain.bound : ∀ {A K E : Type} [inst : Fintype A] [inst_1 : Field K] {p : PMF A} {n d : ℕ} {a : ℝ}
  {s : V2.ZK.Honest.Screen p K E n d a} (c : V2.ZK.Honest.Chain s),
  0 ≤ a → V2.ZK.Honest.chance p (V2.ZK.Honest.Chain.fails s) ≤ ↑d * a
@V2.ZK.Honest.recurrence : ∀ {A : Type} [inst : Fintype A] {R : Type} (p : PMF A) (g : A → R ⊕ Option A) (k : ℕ)
  (rs : List R),
  V2.ZK.yes (V2.ZK.retry p g V2.ZK.Honest.noPublication (k + 1) rs) =
    V2.ZK.rejectRate p g * V2.ZK.yes (V2.ZK.retry p g V2.ZK.Honest.noPublication k []) +
      V2.ZK.Honest.chance p fun x => g x = Sum.inr none
@V2.ZK.Honest.allErrors : ∀ {A : Type} [inst : Fintype A] {R : Type} (p : PMF A) (g : A → R ⊕ Option A) (k : ℕ)
  (rs : List R) {b e : ℝ},
  0 ≤ b →
    b ≤ 1 →
      0 ≤ e →
        V2.ZK.rejectRate p g ≤ b →
          (V2.ZK.Honest.chance p fun x => g x = Sum.inr none) ≤ e →
            V2.ZK.yes (V2.ZK.retry p g V2.ZK.Honest.noPublication k rs) ≤ b ^ k + ↑k * e
@V2.ZK.Honest.early : ∀ {A K : Type} [inst : Field K] {L : Type} [inst_1 : Field L] {m : Finset L}
  (draw : A → V2.ZK.Honest.Tape K L m) (x : A), V2.ZK.Honest.guard draw x = Sum.inr none → (draw x).scan = none
@V2.ZK.Honest.eightErrors : ∀ {A K : Type} [inst : Fintype A] [inst_1 : Field K] (p : PMF A) {L : Type}
  [inst_2 : Field L] {m : Finset L} (draw : A → V2.ZK.Honest.Tape K L m),
  V2.ZK.Honest.chance p (V2.ZK.Honest.missed draw) ≤ ↑V2.Sound.RO.Rate.failure →
    (V2.ZK.Honest.chance p fun x => (draw x).scan = none) ≤ ↑V2.Sound.RO.Rate.scan →
      V2.ZK.yes (V2.ZK.retry p (V2.ZK.Honest.guard draw) V2.ZK.Honest.noPublication 8 []) < 1992 / 10 ^ 13
```

</details>

<details>
<summary>Forest</summary>

```lean
V2.ZK.Hybrid.Lazy.Forest.recover : ∀ (a b : V2.Sound.RO.Exchange.Bytes) (d : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.digest (a ++ V2.Sound.RO.Exchange.octets d ++ b) (List.length a) = d
V2.ZK.Hybrid.Lazy.Forest.protects : ∀ (x : V2.ZK.Hybrid.Lazy.Forest.Label → V2.Sound.RO.Digest)
  (p : V2.ZK.Hybrid.Lazy.Forest.Payload) (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  V2.ZK.Hybrid.Lazy.Forest.field (V2.ZK.Hybrid.Lazy.Forest.key x p i) = x (V2.ZK.Hybrid.Lazy.Forest.pin i)
@V2.ZK.Hybrid.Lazy.Forest.address : ∀ {i j : V2.ZK.Hybrid.Lazy.Forest.Leaf},
  V2.Sound.RO.Exchange.le32 ↑i = V2.Sound.RO.Exchange.le32 ↑j → i = j
```

</details>

<details>
<summary>Free</summary>

```lean
V2.ZK.Concrete.total : ∀ (b : Fin 64),
  ∑ i, V2.ZK.Concrete.width ↑b ↑i = if ↑b < 57 then 108 else if ↑b < 63 then 308 else 246
V2.ZK.Concrete.sizeFree : Fintype.card V2.ZK.Concrete.Free = 8250
V2.ZK.Concrete.widthCap : ∀ (b i : ℕ), V2.ZK.Concrete.width b i ≤ 27
V2.ZK.Concrete.independent : Function.Injective fun x => (V2.ZK.Concrete.col x, V2.ZK.Concrete.coeff x)
V2.ZK.Concrete.includes : ∀ (j : Fin 1024),
  V2.ZK.Concrete.common ↑j = true → V2.ZK.Concrete.width (V2.ZK.Concrete.row ↑j / 16) (V2.ZK.Concrete.row ↑j % 16) = 27
```

</details>

<details>
<summary>Guard</summary>

```lean
V2.ZK.Concrete.commonColumn : ∀ (p : V2.ZK.Concrete.Points) (c : Fin 27) (k : Fin 221),
  Pi.single c ((V2.ZK.Concrete.traceMatrix p).col k) ∈ (V2.ZK.Concrete.full p ∘ₗ V2.ZK.Concrete.freeMap).range
V2.ZK.Concrete.commonRange : ∀ (p : V2.ZK.Concrete.Points) (x : Fin 27 → V2.ZK.V V2.Sound.M 221),
  (fun c => (V2.ZK.Concrete.traceMatrix p).mulVecLin (x c)) ∈ (V2.ZK.Concrete.full p ∘ₗ V2.ZK.Concrete.freeMap).range
V2.ZK.Concrete.tracePass : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.traceMatrix p).rank = 119 →
    (V2.ZK.Concrete.full p ∘ₗ V2.ZK.Concrete.freeMap).range = (V2.ZK.Concrete.full p).range
V2.ZK.Concrete.traceDim : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.traceMatrix p).rank = 119 →
    Module.finrank V2.Sound.M ↥(V2.ZK.Concrete.full p ∘ₗ V2.ZK.Concrete.freeMap).range =
      Module.finrank V2.Sound.M ↥(V2.ZK.Concrete.full p).range
V2.ZK.Concrete.publish : ∀ (p : V2.ZK.Concrete.Points) {c : Option (Fin 3 ↪ V2.Sound.Outside V2.Sound.Record.excluded)}
  {s : Option V2.Sound.Sample},
  c ≠ none →
    s ≠ none →
      (V2.ZK.Concrete.traceMatrix p).rank = 119 →
        509 ≤ Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).spare.range →
          (V2.ZK.Concrete.jointMatrix p).rank ≤ 510 → V2.ZK.Honest.Tape.ready (V2.ZK.Concrete.attempt p c s)
```

</details>

<details>
<summary>Joint</summary>

```lean
V2.ZK.Concrete.terminal_entry : ∀ (p : V2.ZK.Concrete.Points) (k : Fin 3072),
  V2.ZK.Concrete.terminal ((V2.ZK.Concrete.jointMatrix p).col k) =
    if 2048 ≤ ↑k then V2.ZK.Concrete.W p 4 (↑k % 1024) else 0
V2.ZK.Concrete.helper_zero : ∀ (p : V2.ZK.Concrete.Points) (k : Fin 3072),
  ↑k < 2048 → V2.ZK.Concrete.terminal ((V2.ZK.Concrete.jointMatrix p).col k) = 0
V2.ZK.Concrete.spare_zero : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.blocks p).spare.range ≤ V2.ZK.Concrete.terminal.ker
V2.ZK.Concrete.active_zero : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.blocks p).active.range ≤ V2.ZK.Concrete.terminal.ker
V2.ZK.Concrete.constant_unit : ∀ (p : V2.ZK.Concrete.Points),
  ∃ z, V2.ZK.Honest.positive z = 0 ∧ V2.ZK.Concrete.terminal ((V2.ZK.Concrete.blocks p).selected z) = 1
V2.ZK.Concrete.joint_strict : ∀ (p : V2.ZK.Concrete.Points),
  Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).spare.range <
    Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).random.range
V2.ZK.Concrete.whole_sub : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.blocks p).whole.range ≤ (V2.ZK.Concrete.jointMatrix p).mulVecLin.range
V2.ZK.Concrete.joint_pass : ∀ (p : V2.ZK.Concrete.Points),
  509 ≤ Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.blocks p).spare.range →
    Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.jointMatrix p).mulVecLin.range ≤ 510 → (V2.ZK.Concrete.blocks p).Pass
```

</details>

<details>
<summary>Lanes</summary>

```lean
```

</details>

<details>
<summary>Layout</summary>

```lean
V2.ZK.Concrete.join : ∀ (f : ℕ → Bool) (s n : ℕ),
  V2.ZK.Concrete.count f s (n + n) = V2.ZK.Concrete.count f s n + V2.ZK.Concrete.count f (s + n) n
V2.ZK.Concrete.sizes : ∀ (f : ℕ → Bool) (n : ℕ),
  V2.ZK.Concrete.count f 0 (512 + 512) = n → (List.filter f (List.range 1024)).length = n
V2.ZK.Concrete.localCount : V2.ZK.Concrete.count V2.ZK.Concrete.inactive 32 16 = 3 ∧
  V2.ZK.Concrete.count V2.ZK.Concrete.common 32 16 = 2 ∧
    V2.ZK.Concrete.count (fun j => !V2.ZK.Concrete.selected j) 32 16 = 16
V2.ZK.Concrete.splitCount : ∀ (f : ℕ → Bool) (s n a b : ℕ),
  V2.ZK.Concrete.count f s n = a → V2.ZK.Concrete.count f (s + n) n = b → V2.ZK.Concrete.count f s (n + n) = a + b
V2.ZK.Concrete.inactiveSize : (List.filter V2.ZK.Concrete.inactive (List.range 1024)).length = 817
V2.ZK.Concrete.commonSize : (List.filter V2.ZK.Concrete.common (List.range 1024)).length = 221
V2.ZK.Concrete.spareSize : (List.filter (fun j => !V2.ZK.Concrete.selected j) (List.range 1024)).length = 744
V2.ZK.Concrete.activeSize : (List.filter (fun j => !V2.ZK.Concrete.inactive j) (List.range 1024)).length = 207
@V2.ZK.Concrete.member : ∀ {f : ℕ → Bool} {n j : ℕ},
  (List.filter f (List.range 1024)).length = n → j < 1024 → f j = true → ∃ k, V2.ZK.Concrete.column f ↑k = j
```

</details>

<details>
<summary>Lift</summary>

```lean
@V2.Sound.RO.Exchange.absorb : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {i : V2.Sound.Test} {r : V2.Sound.RO.Exchange.RecordBytes},
  V2.Sound.RO.Exchange.acceptedRecord t i r →
    ∃ root, root.absorbed l i ∧ root.digest = r.root ∧ root.payload = r.data ∧ root.state = r.state
@V2.Sound.RO.Exchange.bytePaths : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G V2.Sound.RO.Exchange.Bytes)
  (w : V2.Sound.IOP.Coins D V2.Sound.Record.excluded) (leaves : V2.Sound.RO.Leaves V2.Sound.RO.Exchange.Bytes)
  (a b c : V2.Sound.RO.Exchange.RecordBytes),
  V2.Sound.RO.Exchange.acceptedRecord t V2.Sound.Test.copy a →
    V2.Sound.RO.Exchange.acceptedRecord t V2.Sound.Test.theta b →
      V2.Sound.RO.Exchange.acceptedRecord t V2.Sound.Test.fold₁ c →
        (∀ (j : Fin 21),
            have i := V2.Sound.IOP.index D V2.Sound.Record.excluded w j;
            V2.Sound.RO.Exchange.Checked t a.root (layout.path i) (leaves.first i) ∧
              V2.Sound.RO.Exchange.Checked t b.root (layout.path i) (leaves.second i) ∧
                V2.Sound.RO.Exchange.Checked t c.root (layout.foldedPath i.1) (leaves.folded i.1)) →
          ∃ roots,
            V2.Sound.RO.Paths D V2.Sound.Record.excluded w layout roots leaves l ∧
              roots.first.payload = a.data ∧ roots.second.payload = b.data ∧ roots.folded.payload = c.data
@V2.Sound.RO.Exchange.reservedWord : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q) (r : V2.Sound.RO.Exchange.Reservoir e Q),
  V2.Sound.RO.Exchange.reserved e u v.offers i = some r →
    r.1 < i ∧ v.offers i = (V2.Sound.RO.Exchange.bundle e) ((v.calls r.1).2, v.noise r.1) r.2
@V2.Sound.RO.Exchange.assigned : ∀ {Q : ℕ} {J : Type} (g : V2.Sound.RO.Exchange.Route Q J)
  (x : V2.Sound.RO.Exchange.Words Q) (k : J),
  (∃ i, g i (V2.Sound.RO.Exchange.past i x) = some k) →
    ∃! i, V2.Sound.RO.Exchange.once g i (V2.Sound.RO.Exchange.past i x) = some k
```

</details>

<details>
<summary>MaskMinor</summary>

```lean
V2.ZK.Concrete.mask_minor : ∀ (p : V2.ZK.Concrete.Points),
  p.alpha ≠ 0 → p.beta ≠ 0 → 64 ≤ (V2.ZK.Concrete.maskMatrix p).rank
```

</details>

<details>
<summary>Merkle</summary>

```lean
@V2.Sound.RO.Metered.count : ∀ {P X B E K : Type} (layout : V2.Sound.RO.Layout B E K P) (roots : V2.Sound.RO.Roots P X),
  (V2.Sound.RO.Metered.collect layout roots).2 ≤ V2.Sound.RO.Metered.comparisons roots
@V2.Sound.RO.Metered.collects : ∀ {P X B E K : Type} (layout : V2.Sound.RO.Layout B E K P)
  (roots : V2.Sound.RO.Roots P X) [inst : Field B] [inst_1 : Field E] [inst_2 : Field K]
  (D : V2.Sound.IOP.Geometry B E K) (m : Finset E) [inst_3 : Nonempty (V2.Sound.Outside m)] [inst_4 : Fintype E]
  [inst_5 : Fintype K] (w : V2.Sound.IOP.Coins D m) {l : V2.Sound.RO.Log P X} {bad : V2.Sound.RO.Fault P X},
  V2.Sound.RO.Clean bad l →
    ∀ {leaves : V2.Sound.RO.Leaves P},
      V2.Sound.RO.Paths D m w layout roots leaves l →
        (V2.Sound.RO.Metered.collect layout roots).1 = V2.Sound.RO.complete layout roots
```

</details>

<details>
<summary>Minors</summary>

```lean
@V2.ZK.Concrete.diagonal : ∀ {K : Type} [inst : Field K] {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
  (rows : Fin r → Fin m) (cols : Fin r → Fin n),
  (∀ (i : Fin r), A (rows i) (cols i) ≠ 0) → (∀ (i j : Fin r), i ≠ j → A (rows i) (cols j) = 0) → r ≤ A.rank
V2.ZK.Concrete.block : ∀ (i : Fin 64),
  V2.ZK.Concrete.offset i < 16 ∧ V2.ZK.Concrete.inactive (16 * ↑i + V2.ZK.Concrete.offset i) = true
V2.ZK.Concrete.fold_entry : ∀ (p : V2.ZK.Concrete.Points) (j : ℕ) (i : Fin 64),
  V2.ZK.Concrete.L p (↑i) j = if j / 16 = ↑i then p.alpha ^ (j % 4) * p.beta ^ (j / 4 % 4) else 0
V2.ZK.Concrete.helper_minor : ∀ (p : V2.ZK.Concrete.Points),
  p.alpha ≠ 0 → p.beta ≠ 0 → 64 ≤ (V2.ZK.Concrete.helperMatrix p).rank
V2.ZK.Concrete.trace_minor : ∀ (p : V2.ZK.Concrete.Points),
  V2.ZK.Concrete.line (p.node 0) 240 8 ≠ 0 → 3 ≤ (V2.ZK.Concrete.traceMatrix p).rank
```

</details>

<details>
<summary>Noise</summary>

```lean
V2.ZK.Concrete.freeCommon : ∀ (c : Fin 27) (k : Fin 221),
  ∃ x, V2.ZK.Concrete.col x = c ∧ ↑(V2.ZK.Concrete.coeff x) = V2.ZK.Concrete.column V2.ZK.Concrete.common ↑k
V2.ZK.Concrete.basisFree : ∀ (x : V2.ZK.Concrete.Free),
  V2.ZK.Concrete.freeMap (Pi.single (V2.ZK.Concrete.source x) 1) = V2.ZK.Concrete.dir x
V2.ZK.Concrete.observed : ∀ (f : Fin 1024 → V2.Sound.M) (c d : Fin 27) (j : Fin 1024),
  (V2.ZK.Concrete.observe f) (V2.ZK.Concrete.unit c j) d = if d = c then f j else 0
V2.ZK.Concrete.balanced : ∀ (x : V2.ZK.V V2.Sound.M 8250),
  (V2.ZK.Concrete.observe fun j => if V2.ZK.Concrete.inactive ↑j = true then 1 else 0) (V2.ZK.Concrete.freeMap x) = 0
```

</details>

<details>
<summary>Parameters</summary>

```lean
V2.Sound.IOP.Payment.length_edges : V2.Sound.IOP.Payment.edges.length = 133
```

</details>

<details>
<summary>Paths</summary>

```lean
@V2.Sound.RO.Exchange.firstOffer : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {x : V2.Sound.RO.Exchange.Bytes} {y : V2.Sound.RO.Digest},
  (x, y) ∈ t →
    ∃ i, V2.Sound.RO.Exchange.Initial u v.offers i ∧ V2.Sound.RO.Exchange.keyAt u v.offers i = x ∧ v.offers i = y
@V2.Sound.RO.Exchange.longSlot : ∀ {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} (r a : ℕ) (x : V2.Sound.RO.Exchange.Bytes),
  36 ≤ List.length x → V2.Sound.RO.Exchange.slot e r (List.drop 32 x) a = none
@V2.Sound.RO.Exchange.plain : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q),
  36 ≤ List.length (V2.Sound.RO.Exchange.keyAt u v.offers i) → v.offers i = (v.calls i).1
@V2.Sound.RO.Exchange.ordinary : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {x : V2.Sound.RO.Exchange.Bytes} {y : V2.Sound.RO.Digest},
  (x, y) ∈ t → 36 ≤ List.length x → ∃ pre z, V2.Sound.RO.At l pre (V2.Sound.RO.Exchange.parse x) (y, z)
V2.Sound.RO.Exchange.leafParsed : ∀ (x : V2.Sound.RO.Exchange.Bytes),
  V2.Sound.RO.Exchange.leaf x → V2.Sound.RO.Exchange.parse x = V2.Sound.RO.Key.leaf x ∧ 36 ≤ List.length x
V2.Sound.RO.Exchange.pieces : ∀ (a b : V2.Sound.RO.Digest),
  V2.Sound.RO.Exchange.digest (V2.Sound.RO.Exchange.branch a b) 2 = a ∧
    V2.Sound.RO.Exchange.digest (V2.Sound.RO.Exchange.branch a b) 34 = b
@V2.Sound.RO.Exchange.path : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {t : V2.Sound.RO.Exchange.Trace} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {d : V2.Sound.RO.Digest} {bs : List Bool} {x : V2.Sound.RO.Exchange.Bytes},
  V2.Sound.RO.Exchange.Checked t d bs x → V2.Sound.RO.Opens l d bs x
```

</details>

<details>
<summary>Payload</summary>

```lean
V2.Sound.RO.Exchange.Payload.lastByte : ∀ (i : V2.Sound.IOP.Tail) (j : Fin 2) (k : Fin 5),
  V2.Sound.RO.Exchange.Payload.offset i j k + 3 < 2560
V2.Sound.RO.Exchange.Payload.wordSpec : ∀ (x : V2.Sound.RO.Exchange.Bytes),
  V2.Sound.RO.Exchange.Payload.canonical x →
    ∀ (i : V2.Sound.IOP.Tail) (j : Fin 2) (k : Fin 5),
      ZMod.val (V2.Sound.RO.Exchange.Payload.limbs (V2.Sound.RO.Exchange.Payload.decode x i) j k) =
        V2.Sound.RO.Exchange.Payload.word x (V2.Sound.RO.Exchange.Payload.offset i j k)
V2.Sound.RO.Exchange.Payload.exactPayload : ∀ (x : V2.Sound.RO.Exchange.Bytes) (y : V2.Sound.IOP.Tail → V2.Sound.G),
  V2.Sound.RO.Exchange.Payload.parseFinal x = some y ↔
    List.length x = 2560 ∧
      ∀ (i : V2.Sound.IOP.Tail) (j : Fin 2) (k : Fin 5),
        V2.Sound.RO.Exchange.Payload.word x (V2.Sound.RO.Exchange.Payload.offset i j k) =
          ZMod.val (V2.Sound.RO.Exchange.Payload.limbs (y i) j k)
@V2.Sound.RO.Exchange.Payload.coeffs : ∀ {x : V2.Sound.RO.Exchange.Bytes} {y : V2.Sound.IOP.Tail → V2.Sound.G},
  V2.Sound.RO.Exchange.Payload.parseFinal x = some y → V2.Sound.RO.Exchange.Payload.decode x = y
```

</details>

<details>
<summary>Payment</summary>

```lean
V2.Sound.IOP.Payment.distinct : Function.Injective V2.Sound.IOP.Payment.tag
V2.Sound.IOP.Payment.constant : ∀ (a : V2.Sound.IOP.Payment.BaseTrace) (i : V2.Sound.IOP.Link)
  (e : V2.Sound.IOP.Payment.Endpoint), (V2.Sound.IOP.Payment.pattern a i e).coeff 0 = V2.Sound.IOP.Payment.tag i
V2.Sound.IOP.Payment.order : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (a : V2.Sound.IOP.Witness V2.Sound.M),
  V2.Sound.IOP.Payment.ordered D (V2.Sound.IOP.unpermute V2.Sound.IOP.Payment.perm a) = V2.Sound.IOP.liftTrace D a
V2.Sound.IOP.Payment.layout : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (opening : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G),
  V2.Sound.IOP.RowLayout D (V2.Sound.IOP.Payment.air s opening) V2.Sound.IOP.Payment.perm
    (V2.Sound.IOP.Payment.relation s D)
V2.Sound.IOP.Payment.copy_identity : ∀ (s : V2.Sound.IOP.Payment.Statement)
  (opening : V2.Sound.IOP.Air V2.Sound.F V2.Sound.G) (a : V2.Sound.IOP.Payment.BaseTrace) (i : V2.Sound.IOP.Link),
  (V2.Sound.IOP.Payment.air s opening).link a i =
    if i ∈ (V2.Sound.IOP.Payment.links s a).enabled then
      (V2.Sound.IOP.Payment.links s a).src i - (V2.Sound.IOP.Payment.links s a).dst i
    else 0
V2.Sound.IOP.Payment.characteristic : ∀ (n : ℕ), 0 < n → n ≤ 133 → ↑n ≠ 0
V2.Sound.IOP.Payment.link_degree : ∀ (i : V2.Sound.IOP.Link) (a : V2.Sound.IOP.Payment.BaseTrace)
  (e : V2.Sound.IOP.Payment.Endpoint), (V2.Sound.IOP.Payment.pattern a i e).natDegree ≤ e.width
```

</details>

<details>
<summary>Pivot</summary>

```lean
@V2.Dense.Metered.tabSpec : ∀ {α : Type} {n : ℕ} (f : Fin n → α × ℕ),
  V2.Dense.Metered.tab f = (fun i => (f i).1, ∑ i, (f i).2)
@V2.Dense.Metered.gridSpec : ∀ {α : Type} {n m : ℕ} (f : Fin n × Fin m → α × ℕ),
  V2.Dense.Metered.grid f = (fun i => (f i).1, ∑ i, (f i).2)
@V2.Dense.Metered.rowSpec : ∀ {K : Type} (f : V2.Sound.IOP.Mid ⊕ V2.Dense.Channel → K) (c : ℕ),
  (V2.Dense.Metered.row fun j => (f j, c)) = (f, 364 * c)
@V2.Dense.Metered.stepSpec : ∀ {K : Type} [inst : Field K] (A : V2.Dense.Aug K) (i k : V2.Sound.IOP.Mid),
  V2.Dense.Metered.step A i k = (V2.Eliminate.pivot A i k, 186005)
```

</details>

<details>
<summary>Poseidon</summary>

```lean
V2.Sound.IOP.Payment.swap : ∀ (a b c d e : ℕ),
  a < 4 →
    b < 4 →
      c < 4 →
        d < 4 →
          e < 4 → V2.ZK.Concrete.row (V2.Sound.IOP.Payment.digits a b c d e) = V2.Sound.IOP.Payment.digits d e c a b
V2.Sound.IOP.Payment.involution : Function.Involutive V2.Sound.IOP.Payment.swapDigits
V2.Sound.IOP.Payment.index : ∀ (i : V2.Sound.IOP.Row),
  ↑(V2.Sound.IOP.Payment.number (V2.Sound.IOP.Payment.perm i)) = V2.ZK.Concrete.row ↑(V2.Sound.IOP.Payment.number i)
```

</details>

<details>
<summary>Prior</summary>

```lean
@V2.ZK.Hybrid.Lazy.fetched : ∀ {K : Type} {U a : ℕ} (h : V2.ZK.Hybrid.Lazy.History K U a) (k : K),
  (V2.ZK.Hybrid.Lazy.prefetch h k).1 = h.base k ∧
    V2.ZK.Hybrid.Lazy.initial (V2.ZK.Hybrid.Lazy.prefetch h k).2 =
      Function.update (V2.ZK.Hybrid.Lazy.initial h) k (some (h.base k))
@V2.ZK.Hybrid.Lazy.publicDigest : ∀ {K S V B Z : Type} {U a n m q : ℕ} (h : V2.ZK.Hybrid.Lazy.History K U a)
  [inst : NeZero U] [inst_1 : Fintype B] [inst_2 : Nonempty B] (k : K)
  (build : Fin U → V2.ZK.Hybrid.Lazy.Circuit K S V B Z U n m q)
  (d : (b : B) → V2.ZK.Hybrid.Lazy.Wiring (build (h.base k)) b),
  V2.ZK.Close
    (V2.ZK.Hybrid.experiment
      (V2.ZK.Hybrid.Lazy.execute (V2.ZK.Hybrid.Lazy.prefetch h k).2 (build (V2.ZK.Hybrid.Lazy.prefetch h k).1)))
    ((PMF.map (build (h.base k)).observe (PMF.uniformOfFintype B)).bind
      (V2.ZK.Hybrid.Lazy.applyPublic (V2.ZK.Hybrid.Lazy.prefetch h k).2 (build (h.base k)).publicView))
    (↑(V2.ZK.Hybrid.Lazy.cost n m (a + 1) q) / ↑U)
```

</details>

<details>
<summary>Project</summary>

```lean
@V2.Dense.Metered.baseCoord : ∀ {K : Type} [inst : Field K] {f : Polynomial K} (h : f ≠ 0),
  0 < f.natDegree → ∀ (x : K), V2.ZK.Concrete.coord h ((algebraMap K (AdjoinRoot f)) x) 0 = x
V2.Dense.Metered.projected : ∀ (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G) (x : V2.Sound.M),
  V2.Dense.Metered.project (D.e (D.b x)) = x
```

</details>

<details>
<summary>Residues</summary>

```lean
@V2.Sound.IOP.Payment.safeAux : ∀ {K : Type} [inst : Field K] (L : V2.Sound.IOP.Links K) (z : K × K)
  (s : Finset V2.Sound.IOP.Link),
  Polynomial.eval z.2 (Polynomial.X * ∏ j ∈ s, L.factor z.1 j) ≠ 0 →
    z.2 ≠ 0 ∧ ∀ i ∈ s, z.2 - Polynomial.eval z.1 (L.src i) ≠ 0 ∧ z.2 - Polynomial.eval z.1 (L.dst i) ≠ 0
V2.Sound.IOP.Payment.safe : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (z : V2.Sound.F × V2.Sound.F),
  Polynomial.eval z.2 (L.guard z.1) ≠ 0 →
    z.2 ≠ 0 ∧
      ∀ (i : V2.Sound.IOP.Link), z.2 - Polynomial.eval z.1 (L.src i) ≠ 0 ∧ z.2 - Polynomial.eval z.1 (L.dst i) ≠ 0
V2.Sound.IOP.Payment.residues : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (z : V2.Sound.F × V2.Sound.F)
  (v : V2.Sound.IOP.Link → Polynomial V2.Sound.F),
  (∀ (i : V2.Sound.IOP.Link), z.2 - Polynomial.eval z.1 (v i) ≠ 0) →
    Polynomial.eval z.2 (L.residues z.1 v) =
      Polynomial.eval z.2 (V2.Sound.IOP.Links.roots (L.values z.1 v)) * V2.Sound.IOP.Payment.reciprocal L z v
V2.Sound.IOP.Payment.quotient : ∀ (L : V2.Sound.IOP.Links V2.Sound.F) (z : V2.Sound.F × V2.Sound.F),
  Polynomial.eval z.2 (L.guard z.1) ≠ 0 →
    Polynomial.eval z.2 (L.numerator z.1) =
      Polynomial.eval z.2 (L.reduced z.1) *
        (V2.Sound.IOP.Payment.reciprocal L z L.src - V2.Sound.IOP.Payment.reciprocal L z L.dst)
```

</details>

<details>
<summary>Route</summary>

```lean
@V2.Sound.RO.Exchange.dropPrefix : ∀ {Q : ℕ} (u : V2.Sound.RO.Exchange.User) (w : V2.Sound.RO.Exchange.Words Q)
  (n k : ℕ) (h : n + k ≤ Q),
  List.drop k (V2.Sound.RO.Exchange.prefixLog u w (n + k) h) = V2.Sound.RO.Exchange.prefixLog u w n ⋯
@V2.Sound.RO.Exchange.rebuildLog : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {t : V2.Sound.RO.Exchange.Trace}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (n : ℕ) (h : n ≤ Q),
  List.drop (Q - n) t = V2.Sound.RO.Exchange.prefixLog u v.offers n h
@V2.Sound.RO.Exchange.records : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {t : V2.Sound.RO.Exchange.Trace}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q),
  ∃ y,
    V2.Sound.RO.Exchange.entry t i = some (V2.Sound.RO.Exchange.keyAt u v.offers i, y) ∧
      y =
        (List.lookup (V2.Sound.RO.Exchange.keyAt u v.offers i) (V2.Sound.RO.Exchange.beforeRead t i)).getD (v.offers i)
@V2.Sound.RO.Exchange.routes : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {t : V2.Sound.RO.Exchange.Trace}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q),
  V2.Sound.RO.Exchange.route e t i = V2.Sound.RO.Exchange.proposed e u i (V2.Sound.RO.Exchange.past i v.offers)
@V2.Sound.RO.Exchange.assignedAt : ∀ {Q : ℕ} {u : V2.Sound.RO.Exchange.User} {t : V2.Sound.RO.Exchange.Trace}
  {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F}
  {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) (i : Fin Q),
  V2.Sound.RO.Exchange.assignment e t i = V2.Sound.RO.Exchange.reserved e u v.offers i
```

</details>

<details>
<summary>Run</summary>

```lean
V2.Dense.Metered.filterSpec : ∀ (p : V2.Sound.Line₁ → Bool) (l acc : List V2.Sound.Line₁) (n : ℕ),
  V2.Dense.Metered.filter p l acc n = (acc.reverse ++ List.filter p l, n + l.length)
@V2.Dense.Metered.assembly : ∀ {B K : Type} (d : V2.Dense.Data B K) (idx : V2.Sound.IOP.Mid → V2.Sound.Line₁),
  V2.Dense.Metered.assemble d idx = (V2.Dense.system d idx, 93184)
@V2.Dense.Metered.decoded : ∀ {B K : Type} (d : V2.Dense.Data B K) (A : V2.Dense.Aug K),
  V2.Dense.Metered.decode d A = (V2.Dense.read d A, 27648)
@V2.Dense.Metered.runSpec : ∀ {B K : Type} (d : V2.Dense.Data B K) [inst : Field K] [inst_1 : DecidableEq K]
  (s : V2.Sound.IOP.Scan), (V2.Dense.Metered.run d s).1 = (V2.Dense.run d s).1 ∧ (V2.Dense.Metered.run d s).2.bounded
```

</details>

<details>
<summary>Samples</summary>

```lean
@V2.ZK.Hybrid.Lazy.PrivateDraws.law : ∀ {f U : ℕ} [inst : NeZero f] [inst_1 : NeZero U] {K : Type} [inst_2 : Fintype K]
  [inst_3 : Nonempty K] (e : Fin f ≃ K) (k : Option K → PMF Bool) (n : ℕ),
  V2.ZK.yes ((V2.ZK.Hybrid.Lazy.PrivateDraws.limited e U n).bind k) =
    (1 - V2.ZK.rejected U f ^ n) * V2.ZK.yes ((PMF.uniformOfFintype K).bind fun y => k (some y)) +
      V2.ZK.rejected U f ^ n * V2.ZK.yes (k none)
@V2.ZK.Hybrid.Lazy.PrivateDraws.close : ∀ {f U : ℕ} [inst : NeZero f] [inst_1 : NeZero U] {K : Type}
  [inst_2 : Fintype K] [inst_3 : Nonempty K] (e : Fin f ≃ K) (n : ℕ),
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.limited e U n) (PMF.map some (PMF.uniformOfFintype K))
    (V2.ZK.rejected U f ^ n)
@V2.ZK.Hybrid.Lazy.PrivateDraws.collectLaw : ∀ {K W : Type} [inst : Fintype K] [inst_1 : Nonempty K]
  (p : PMF (Option K)) {d : ℝ},
  V2.ZK.Close p (PMF.map some (PMF.uniformOfFintype K)) d →
    ∀ (k : List (Option K) → PMF W) (n : ℕ) (xs : List (Option K)),
      V2.ZK.Close (V2.ZK.rows p k n xs) (V2.ZK.rows (PMF.map some (PMF.uniformOfFintype K)) k n xs) (↑n * d)
@V2.ZK.Hybrid.Lazy.PrivateDraws.vectorLaw : ∀ {K W : Type} [inst : Fintype K] [inst_1 : Nonempty K] [Field K]
  (p : PMF (Option K)) {d : ℝ},
  V2.ZK.Close p (PMF.map some (PMF.uniformOfFintype K)) d →
    ∀ (n : ℕ) (fail : PMF W) (k : V2.ZK.V K n → PMF W),
      V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.vector p n fail k) ((PMF.uniformOfFintype (V2.ZK.V K n)).bind k)
        (↑n * d)
@V2.ZK.Hybrid.Lazy.PrivateDraws.baseLaw : ∀ {W : Type} (n : ℕ) (fail : PMF W) (k : V2.ZK.V V2.Sound.M n → PMF W),
  V2.ZK.Close
    (V2.ZK.Hybrid.Lazy.PrivateDraws.vector
      (V2.ZK.Hybrid.Lazy.PrivateDraws.limited V2.ZK.Hybrid.Lazy.PrivateDraws.baseEquiv (2 ^ 31) 16) n fail k)
    ((PMF.uniformOfFintype (V2.ZK.V V2.Sound.M n)).bind k) (↑n / 2 ^ 496)
```

</details>

<details>
<summary>Scan</summary>

```lean
@V2.Sound.RO.short_collect : ∀ {I : Type} (n : ℕ) (x : Fin n → I) (s : Finset I),
  s.card ≤ 21 →
    (V2.Sound.RO.collect n x s).card ≠ 21 →
      (V2.Sound.RO.collect n x s).card ≤ 20 ∧
        s ⊆ V2.Sound.RO.collect n x s ∧ ∀ (i : Fin n), x i ∈ V2.Sound.RO.collect n x s
@V2.Sound.RO.short_scan : ∀ {I : Type} [inst : Fintype I],
  20 ≤ Fintype.card I →
    V2.Sound.prob (V2.Sound.event fun x => V2.Sound.RO.chooseSet x = none) ≤
      ↑((Fintype.card I).choose 20) * (20 / ↑(Fintype.card I)) ^ 64
V2.Sound.RO.scan_abort : V2.Sound.prob (V2.Sound.event fun x => V2.Sound.RO.chooseSet x = none) ≤ V2.Sound.RO.Rate.scan
```

</details>

<details>
<summary>Schedule</summary>

```lean
@V2.ZK.Hybrid.Lazy.PrivateDraws.fromLaw : ∀ {W X K : Type} [inst : Fintype X] [inst_1 : Nonempty X] [inst_2 : Fintype K]
  [Nonempty K] (read : X → Option K) (q : PMF (Option K)),
  (∀ (k : Option K → PMF W), q.bind k = (PMF.uniformOfFintype X).bind fun x => k (read x)) →
    ∀ (n : ℕ) (fail : PMF W) (next : V2.ZK.V K n → PMF W),
      V2.ZK.Hybrid.Lazy.PrivateDraws.fromBlocks read n fail next = V2.ZK.Hybrid.Lazy.PrivateDraws.vector q n fail next
@V2.ZK.Hybrid.Lazy.PrivateDraws.schedule : ∀ {F W A R T : Type} [inst : Field F] [inst_1 : Fintype F] {f : ℕ}
  [inst_2 : NeZero f] (e : Fin f ≃ F) (pub : T → V2.ZK.Public V2.Sound.M F) (priv : (i : T) → V2.ZK.Private (pub i))
  (encode : List R → T → V2.ZK.Decode V2.Sound.M F W) (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T) (n : ℕ) (rs : List R),
  V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e pub priv encode error failure p g n rs =
    V2.ZK.Hybrid.Lazy.PrivateDraws.raw e V2.Sound.RO.radix pub priv encode error failure p g n rs
@V2.ZK.Hybrid.Lazy.PrivateDraws.independentBlocks : ∀ {F W A R T : Type} [inst : Field F] [inst_1 : Fintype F] {f : ℕ}
  [inst_2 : NeZero f] (e : Fin f ≃ F) (pub : T → V2.ZK.Public V2.Sound.M F) (priv : (i : T) → V2.ZK.Private (pub i))
  (encode : List R → T → V2.ZK.Decode V2.Sound.M F W) (error : List R → Bool → PMF W) (failure : List R → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T) [Fintype A],
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.hashed e pub priv encode error failure p g 8 [])
    (V2.ZK.retry p g (V2.ZK.actual pub priv encode error) 8 [])
    (V2.ZK.tail V2.Sound.RO.radix + 8 * 3072 * V2.ZK.rejected V2.Sound.RO.radix f ^ 2)
```

</details>

<details>
<summary>Slots</summary>

```lean
V2.Sound.IOP.Payment.slotLaw : ∀ (s : V2.Sound.IOP.Payment.Statement) (a : V2.Sound.IOP.Payment.BaseTrace)
  (z : V2.Sound.F × V2.Sound.F) {f : V2.Sound.IOP.Payment.Edge → V2.Sound.IOP.Payment.Endpoint},
  Polynomial.eval z.2 ((V2.Sound.IOP.Payment.links s a).guard z.1) ≠ 0 →
    V2.Sound.IOP.Payment.Side f →
      ∀ (r j : ℕ),
        (V2.Sound.IOP.Payment.slots s a r f j z).1 ≠ 0 ∧
          (V2.Sound.IOP.Payment.slots s a r f j z).2 =
            V2.Sound.IOP.Payment.share s a z r f j * (V2.Sound.IOP.Payment.slots s a r f j z).1
@V2.Sound.IOP.Payment.cleared : ∀ {K : Type} [inst : Field K] {u v x y : K × K} {a b c d h : K},
  u.1 ≠ 0 ∧ u.2 = a * u.1 →
    v.1 ≠ 0 ∧ v.2 = b * v.1 →
      x.1 ≠ 0 ∧ x.2 = c * x.1 →
        y.1 ≠ 0 ∧ y.2 = d * y.1 →
          u.1 * v.1 * (x.1 * y.1) *
                (u.1 * v.1 * (h * (x.1 * y.1) + (x.2 * y.1 + y.2 * x.1)) - x.1 * y.1 * (u.2 * v.1 + v.2 * u.1)) =
              0 →
            h = a + b - (c + d)
```

</details>

<details>
<summary>Squeeze</summary>

```lean
@V2.Sound.RO.Exchange.unmatched : ∀ {Q : ℕ} (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (t : V2.Sound.RO.Exchange.Trace)
  (x : V2.Sound.RO.Exchange.Bytes) (r : V2.Sound.RO.Exchange.Reservoir e Q),
  V2.Sound.RO.Exchange.squeeze e t x r = none ↔ ¬∃ y i, V2.Sound.RO.Exchange.issue e t x i r y
@V2.Sound.RO.Exchange.issued : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {u : V2.Sound.RO.Exchange.User} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {x : V2.Sound.RO.Exchange.Bytes} {i : Fin Q}
  {r : V2.Sound.RO.Exchange.Reservoir e Q} {y : V2.Sound.RO.Digest},
  V2.Sound.RO.Exchange.issue e t x i r y →
    r.1 < i ∧ y = (V2.Sound.RO.Exchange.bundle e) ((v.calls r.1).2, v.noise r.1) r.2
@V2.Sound.RO.Exchange.squeezeLaw : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {u : V2.Sound.RO.Exchange.User} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {x : V2.Sound.RO.Exchange.Bytes} {r : V2.Sound.RO.Exchange.Reservoir e Q}
  {y : V2.Sound.RO.Digest}, V2.Sound.RO.Exchange.squeeze e t x r = some y ↔ ∃ i, V2.Sound.RO.Exchange.issue e t x i r y
@V2.Sound.RO.Exchange.noFallback : ∀ {Q : ℕ} {e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F} {t : V2.Sound.RO.Exchange.Trace}
  {u : V2.Sound.RO.Exchange.User} {l : V2.Sound.RO.Log V2.Sound.RO.Exchange.Bytes (V2.Sound.RO.Raw (V2.Sound.RO.v2 e))}
  (v : V2.Sound.RO.Exchange.Lift e u Q t l) {x : V2.Sound.RO.Exchange.Bytes} {r : V2.Sound.RO.Exchange.Reservoir e Q}
  {y : V2.Sound.RO.Digest},
  V2.Sound.RO.Exchange.squeeze e t x r = some y → y = (V2.Sound.RO.Exchange.bundle e) ((v.calls r.1).2, v.noise r.1) r.2
```

</details>

<details>
<summary>Stop</summary>

```lean
@V2.ZK.Hybrid.Lazy.PrivateDraws.lawStop : ∀ {F W A R T : Type} [inst : Field F] [inst_1 : Fintype F] {f : ℕ}
  [inst_2 : NeZero f] (e : Fin f ≃ F) (U : ℕ) [inst_3 : NeZero U] (pub : T → V2.ZK.Public V2.Sound.M F)
  (priv : (i : T) → V2.ZK.Private (pub i)) (encode : List R → T → V2.ZK.Decode V2.Sound.M F W)
  (error : List R → Bool → PMF W) (failure : List R → PMF W) (p : PMF A) (g : A → R ⊕ Option T) [Fintype A] (n : ℕ)
  (rs : List R),
  V2.ZK.Close (V2.ZK.Hybrid.Lazy.PrivateDraws.raw e U pub priv encode error failure p g n rs)
    (V2.ZK.retry p g (V2.ZK.actual pub priv encode error) n rs) (↑n * V2.ZK.Hybrid.Lazy.PrivateDraws.charge U f)
```

</details>

<details>
<summary>Sweep</summary>

```lean
V2.Dense.Metered.searchSpec : ∀ (p : V2.Sound.IOP.Mid → Bool) (l : List V2.Sound.IOP.Mid),
  (V2.Dense.Metered.search p l).1 = List.find? p l ∧ (V2.Dense.Metered.search p l).2 ≤ l.length
@V2.Dense.Metered.solveSpec : ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (A : V2.Dense.Aug K)
  (l : List V2.Sound.IOP.Mid),
  (V2.Dense.Metered.solve A l).1 = V2.Eliminate.sweep A l ∧
    (V2.Dense.Metered.solve A l).2.1 ≤ l.length * 186005 ∧
      2 * (V2.Dense.Metered.solve A l).2.2 ≤ l.length * (l.length + 1)
@V2.Dense.Metered.allSpec : ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K] (A : V2.Dense.Aug K),
  (V2.Dense.Metered.solve A V2.Dense.order).1 = (V2.Dense.calculate A).1 ∧
    (V2.Dense.Metered.solve A V2.Dense.order).2.1 ≤ 47617280 ∧ (V2.Dense.Metered.solve A V2.Dense.order).2.2 ≤ 32896
```

</details>

<details>
<summary>Terminal</summary>

```lean
V2.ZK.Concrete.column_spec : ∀ (keep : ℕ → Bool) (i : ℕ),
  V2.ZK.Concrete.column keep i < 1024 ∧ (V2.ZK.Concrete.column keep i = 0 ∨ keep (V2.ZK.Concrete.column keep i) = true)
V2.ZK.Concrete.position : ∀ (i : Fin 10) (j : Fin 28),
  V2.ZK.Concrete.selected (V2.ZK.Concrete.maskIndex ↑i ↑j) = true ∧ V2.ZK.Concrete.maskIndex ↑i ↑j < 1024
V2.ZK.Concrete.unique : ∀ (i k : Fin 10) (j l : Fin 28),
  V2.ZK.Concrete.maskIndex ↑i ↑j = V2.ZK.Concrete.maskIndex ↑k ↑l → i = k ∧ j = l
V2.ZK.Concrete.unselected : ∀ (k : Fin 744), V2.ZK.Concrete.selected ↑(V2.ZK.Concrete.spareIndex k) = false
V2.ZK.Concrete.zeroWeight : ∀ (p : V2.ZK.Concrete.Points) (k : Fin 744),
  V2.ZK.Concrete.W p 4 ↑(V2.ZK.Concrete.spareIndex k) = 0
V2.ZK.Concrete.onMask : ∀ (p : V2.ZK.Concrete.Points) (i : Fin 10) (j : Fin 28),
  V2.ZK.Concrete.W p 4 (V2.ZK.Concrete.maskIndex ↑i ↑j) = p.x i ^ ↑j
V2.ZK.Concrete.mask_sub : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.maskMatrix p).mulVecLin.range ≤ (V2.ZK.Concrete.allMask p).mulVecLin.range
V2.ZK.Concrete.mask_zero : ∀ (p : V2.ZK.Concrete.Points),
  (V2.ZK.Concrete.maskMatrix p).mulVecLin.range ≤ V2.ZK.Concrete.T.ker
V2.ZK.Concrete.mask_unit : ∀ (p : V2.ZK.Concrete.Points),
  ∃ y ∈ (V2.ZK.Concrete.allMask p).mulVecLin.range, V2.ZK.Concrete.T y ≠ 0
V2.ZK.Concrete.mask_strict : ∀ (p : V2.ZK.Concrete.Points),
  Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.maskMatrix p).mulVecLin.range <
    Module.finrank V2.Sound.F ↥(V2.ZK.Concrete.allMask p).mulVecLin.range
```

</details>

<details>
<summary>Trace</summary>

```lean
V2.Sound.RO.Exchange.lastRead : ∀ (u : V2.Sound.RO.Exchange.User) (n : ℕ) (v : V2.Sound.RO.Exchange.Words (n + 1))
  (l : V2.Sound.RO.Exchange.Trace),
  have old := V2.Sound.RO.Exchange.byteRun (fun k => u (1 + k)) n l fun i => v i.castSucc;
  have k := u 0 old;
  V2.Sound.RO.Exchange.byteRun u (n + 1) l v = (k, (List.lookup k old).getD (v (Fin.last n))) :: old
@V2.Sound.RO.Exchange.prefix_step : ∀ {Q : ℕ} (u : V2.Sound.RO.Exchange.User) (w : V2.Sound.RO.Exchange.Words Q) (n : ℕ)
  (h : n < Q),
  have l := V2.Sound.RO.Exchange.prefixLog u w n ⋯;
  have k := V2.Sound.RO.Exchange.keyAt u w ⟨n, h⟩;
  V2.Sound.RO.Exchange.prefixLog u w (n + 1) h = (k, (List.lookup k l).getD (w ⟨n, h⟩)) :: l
@V2.Sound.RO.Exchange.observed : ∀ {Q : ℕ} (u : V2.Sound.RO.Exchange.User) (w : V2.Sound.RO.Exchange.Words Q) (n : ℕ)
  (h : n ≤ Q) (x : V2.Sound.RO.Exchange.Bytes) (y : V2.Sound.RO.Digest),
  (x, y) ∈ V2.Sound.RO.Exchange.prefixLog u w n h →
    ∃ i, ↑i < n ∧ V2.Sound.RO.Exchange.Initial u w i ∧ V2.Sound.RO.Exchange.keyAt u w i = x ∧ w i = y
```

</details>

<details>
<summary>TreeSites</summary>

```lean
V2.ZK.Hybrid.Lazy.Forest.separate : ∀ (x : V2.ZK.Hybrid.Lazy.Forest.Label → V2.Sound.RO.Digest)
  (p : V2.ZK.Hybrid.Lazy.Forest.Payload), Function.Injective x → Function.Injective (V2.ZK.Hybrid.Lazy.Forest.key x p)
V2.ZK.Hybrid.Lazy.Forest.sizesFor : ∀ (n : ℕ),
  Fintype.card (V2.ZK.Hybrid.Lazy.Forest.Tree × (Fin n ⊕ Fin n ⊕ Fin (n - 1))) = 24 * (n + (n + (n - 1))) ∧
    Fintype.card (V2.ZK.Hybrid.Lazy.Forest.Tree × (Unit ⊕ Fin n ⊕ Fin (2 * n - 1))) = 24 * (1 + (n + (2 * n - 1)))
V2.ZK.Hybrid.Lazy.Forest.sizes : Fintype.card V2.ZK.Hybrid.Lazy.Forest.Site = 150994920 ∧
  Fintype.card V2.ZK.Hybrid.Lazy.Forest.Label = 150994944
V2.ZK.Hybrid.Lazy.Forest.hidden : ∀ (opened : V2.ZK.Hybrid.Lazy.Forest.Tree → V2.ZK.Hybrid.Lazy.Forest.Leaf → Prop)
  (through : V2.ZK.Hybrid.Lazy.Forest.Tree → V2.ZK.Hybrid.Lazy.Forest.Parent → Prop)
  (i : V2.ZK.Hybrid.Lazy.Forest.Site),
  ¬V2.ZK.Hybrid.Lazy.Forest.publish opened through i →
    ¬V2.ZK.Hybrid.Lazy.Forest.visible opened through (V2.ZK.Hybrid.Lazy.Forest.pin i)
```

</details>

<details>
<summary>Trial</summary>

```lean
@V2.ZK.Honest.Trial.marginal : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Nonempty Y]
  (P : X → Prop) (f : Y → X) {c : ℚ},
  V2.Sound.prob (V2.Sound.event P) ≤ c →
    V2.Sound.prob (V2.Sound.event (P ∘ f)) = V2.Sound.prob (V2.Sound.event P) →
      V2.ZK.Honest.chance (PMF.uniformOfFintype Y) (P ∘ f) ≤ ↑c
@V2.ZK.Honest.Trial.fst : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] [Nonempty Y] (P : X → Prop),
  V2.Sound.prob (V2.Sound.event fun z => P z.1) = V2.Sound.prob (V2.Sound.event P)
@V2.ZK.Honest.Trial.scan : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nonempty X]
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (maps : V2.ZK.Honest.Trial.Words X → V2.ZK.Honest.Trial.Attempt),
  (V2.ZK.Honest.chance (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) fun x =>
      (V2.ZK.Honest.Trial.trial e maps x).scan = none) ≤
    ↑V2.Sound.RO.Rate.scan
@V2.ZK.Honest.Trial.circle : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nonempty X]
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (maps : V2.ZK.Honest.Trial.Words X → V2.ZK.Honest.Trial.Attempt),
  (V2.ZK.Honest.chance (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) fun x =>
      (V2.ZK.Honest.Trial.trial e maps x).circle = none) ≤
    ↑V2.Sound.RO.Rate.circle
@V2.ZK.Honest.Trial.publication : ∀ {X : Type} [inst : Fintype X] [inst_1 : Nonempty X]
  (e : Fin V2.Sound.RO.orderF ≃ V2.Sound.F) (maps : V2.ZK.Honest.Trial.Words X → V2.ZK.Honest.Trial.Attempt) {E : Type}
  (lines :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) V2.Sound.M E 21 128520 (1 / (2097152 - 20)))
  (trace :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) V2.Sound.M E 65 15870
      (↑V2.Sound.RO.Rate.density / ↑V2.Sound.base))
  (helper :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) V2.Sound.F E 18 47770 ↑V2.Sound.accepted)
  (mask :
    V2.ZK.Honest.Screen (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) V2.Sound.F E 18 70386 ↑V2.Sound.accepted)
  (hl : V2.ZK.Honest.Chain lines) (ht : V2.ZK.Honest.Chain trace) (hh : V2.ZK.Honest.Chain helper)
  (hm : V2.ZK.Honest.Chain mask)
  (vectors : V2.ZK.Honest.Helpers (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) V2.Sound.F ↑V2.Sound.atom)
  (minors :
    (i : V2.ZK.Honest.Trial.Words X) →
      (V2.ZK.Honest.Trial.trial e maps i).circle ≠ none →
        (V2.ZK.Honest.Trial.trial e maps i).scan ≠ none →
          ¬V2.ZK.Honest.Chain.fails lines i →
            ¬V2.ZK.Honest.Chain.fails trace i →
              ¬V2.ZK.Honest.Chain.fails helper i →
                ¬V2.ZK.Honest.Chain.fails mask i →
                  ¬V2.ZK.Honest.Helpers.singular (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) vectors i →
                    V2.ZK.Honest.Minors (V2.ZK.Honest.Trial.trial e maps i) V2.Sound.G),
  (9387089 / 10000000 <
      V2.ZK.Honest.chance (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X)) fun i =>
        V2.ZK.Honest.guard (V2.ZK.Honest.Trial.trial e maps) i = Sum.inr (some i)) ∧
    V2.ZK.yes
        (V2.ZK.retry (PMF.uniformOfFintype (V2.ZK.Honest.Trial.Words X))
          (V2.ZK.Honest.guard (V2.ZK.Honest.Trial.trial e maps)) V2.ZK.Honest.noPublication 8 []) <
      1992 / 10 ^ 13
```

</details>

<details>
<summary>Win</summary>

```lean
@V2.Sound.RO.Metered.counts : ∀ {P X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G P) (scan : V2.Sound.IOP.Scan)
  (u : V2.Sound.RO.Submission D P X),
  (V2.Sound.RO.Metered.recover D layout scan u).2.1.bounded ∧
    (V2.Sound.RO.Metered.recover D layout scan u).2.2 ≤ V2.Sound.RO.Metered.comparisons u.roots
@V2.Sound.RO.Metered.same : ∀ {P X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G P) (scan : V2.Sound.IOP.Scan)
  (submit : V2.Sound.RO.Log P X → V2.Sound.RO.Submission D P X → Prop)
  (sample : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X)
  (book : V2.Sound.RO.Book (V2.Sound.IOP.Game D V2.Sound.Record.excluded) P X) (C : V2.Sound.IOP.Codes D),
  V2.Sound.RO.Restoration D layout submit sample book C →
    ∀ (l : V2.Sound.RO.Log P X),
      V2.Sound.RO.Clean (V2.Sound.RO.fault (V2.Sound.IOP.Game D V2.Sound.Record.excluded) sample book) l →
        ∀ (u : V2.Sound.RO.Submission D P X),
          submit l u →
            V2.Sound.RO.Paths D V2.Sound.Record.excluded u.w layout u.roots u.leaves l →
              V2.Sound.IOP.Accept D u.A V2.Sound.Record.excluded (V2.Sound.RO.fill layout u.messages u.leaves) u.w →
                ∃ a,
                  (V2.Sound.RO.Metered.recover D layout scan u).1 = some a ∧
                    V2.Sound.IOP.Valid u.air a ∧
                      V2.Sound.IOP.extract D V2.Sound.Record.excluded
                          (V2.Sound.RO.fill layout u.messages (V2.Sound.RO.complete layout u.roots)) u.w scan u.perm
                          u.air =
                        some a
@V2.Sound.RO.Metered.excluded : ∀ {P X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G P) (scan : V2.Sound.IOP.Scan)
  (submit : V2.Sound.RO.Log P X → V2.Sound.RO.Submission D P X → Prop)
  (sample : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X)
  (book : V2.Sound.RO.Book (V2.Sound.IOP.Game D V2.Sound.Record.excluded) P X) (C : V2.Sound.IOP.Codes D),
  V2.Sound.RO.Restoration D layout submit sample book C →
    ∀ (l : V2.Sound.RO.Log P X),
      V2.Sound.RO.Clean (V2.Sound.RO.fault (V2.Sound.IOP.Game D V2.Sound.Record.excluded) sample book) l →
        ¬(V2.Sound.RO.win D layout scan submit l ∨ V2.Sound.RO.Metered.win D layout scan submit l)
@V2.Sound.RO.Metered.transform : ∀ {P X : Type} (D : V2.Sound.IOP.Geometry V2.Sound.M V2.Sound.F V2.Sound.G)
  (layout : V2.Sound.RO.Layout V2.Sound.M V2.Sound.F V2.Sound.G P) (scan : V2.Sound.IOP.Scan)
  (submit : V2.Sound.RO.Log P X → V2.Sound.RO.Submission D P X → Prop)
  (sample : V2.Sound.RO.Sampler (V2.Sound.IOP.Game D V2.Sound.Record.excluded) X)
  (book : V2.Sound.RO.Book (V2.Sound.IOP.Game D V2.Sound.Record.excluded) P X) [inst : Fintype X] [Nonempty X]
  (C : V2.Sound.IOP.Codes D),
  V2.Sound.RO.Restoration D layout submit sample book C →
    V2.Sound.BCH25_Theorem_4_6 V2.Sound.G →
      ∀ (b : V2.Sound.Test → ℚ),
        (∀ (i : V2.Sound.Test), 0 ≤ b i) →
          (∀ (i : V2.Sound.Test), V2.Sound.RO.Density (sample i) (b i)) →
            ∀ {ε : ℚ},
              (∀ (i : V2.Sound.Test), b i * V2.Sound.cost i ≤ ε) →
                ∀ (policy : V2.Sound.RO.Policy P X) (Q : ℕ),
                  V2.Sound.prob
                      (V2.Sound.event fun w =>
                        have l := V2.Sound.RO.run policy Q [] w;
                        V2.Sound.RO.win D layout scan submit l ∨ V2.Sound.RO.Metered.win D layout scan submit l) ≤
                    ↑Q * ε + V2.Sound.J Q
```

</details>

<details>
<summary>Words</summary>

```lean
@V2.ZK.Hybrid.Lazy.PrivateDraws.firstLaw : ∀ {W K : Type} {f : ℕ} [inst : NeZero f] (e : Fin f ≃ K) (U : ℕ)
  [inst_1 : NeZero U] (n : ℕ) (k : Option K → PMF W),
  (V2.ZK.Hybrid.Lazy.PrivateDraws.limited e U n).bind k =
    (PMF.uniformOfFintype (Fin n → Fin U)).bind fun x => k (V2.ZK.Hybrid.Lazy.PrivateDraws.first (V2.ZK.draw e) n x)
V2.ZK.Hybrid.Lazy.PrivateDraws.low : ∀ (x : V2.ZK.Hybrid.Lazy.PrivateDraws.Pair) (i : Fin 2) (j : Fin 8),
  ↑((V2.ZK.Hybrid.Lazy.PrivateDraws.unpack x).1 (finProdFinEquiv (i, j))) =
    ↑(V2.ZK.Hybrid.Lazy.PrivateDraws.limbs32 (x i) j) % 2 ^ 31
@V2.ZK.Hybrid.Lazy.PrivateDraws.wordLaw : ∀ {W : Type} (k : Option V2.Sound.M → PMF W),
  (V2.ZK.Hybrid.Lazy.PrivateDraws.limited V2.ZK.Hybrid.Lazy.PrivateDraws.baseEquiv (2 ^ 31) 16).bind k =
    (PMF.uniformOfFintype V2.ZK.Hybrid.Lazy.PrivateDraws.Pair).bind fun x =>
      k (V2.ZK.Hybrid.Lazy.PrivateDraws.baseWord x)
@V2.ZK.Hybrid.Lazy.PrivateDraws.stream : ∀ {W X K : Type} [inst : Fintype X] [inst_1 : Nonempty X] (p : PMF (Option K))
  (f : X → Option K),
  (∀ (k : Option K → PMF W), p.bind k = (PMF.uniformOfFintype X).bind fun x => k (f x)) →
    ∀ (n : ℕ) (k : List (Option K) → PMF W) (xs : List (Option K)),
      V2.ZK.rows p k n xs = (PMF.uniformOfFintype (Fin n → X)).bind fun x => k (List.ofFn (f ∘ x) ++ xs)
```

</details>
