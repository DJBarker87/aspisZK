# Aspis V2 payment privacy, pass 12

**Target not yet established**. For a campaign of \(n=k=p=2^{20}\) and \(q=2^{96}\) we need an advantage at most \(2^{-128}\). We proved this for a projection of the payment computation. For the online computation we proved a reduction to a specific event involving the released proof and subsequent oracle reads. We have no upper bound small enough for that event. In particular, 132.356144 bits is the negative binary logarithm of a subtotal.

We worked with Lean 4.32 and the model for the experimental overlays on Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. We changed no prover, verifier, pool or settlement code. The wider objectives remain more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging. We made no new CU measurement.

## Changes in hypotheses

| Question | Before this pass | What we proved here | Remaining hypothesis or limit |
|---|---|---|---|
| Adaptive simulation | In `Online.many` the private computation still depends on the witness on both sides. In `Online.owner` one must supply an online distance bound. | We constructed a public simulator, proved privacy of the masked projection and bounded online advantage by the subtotal plus the probability sum defined below. | To apply `Wire.ownerView` we need `exposureCost ≤ residual` for actual payment arithmetic. |
| Saved calls and the guard | In `Strict.many` the challenge pool is independent and the public slots are omitted. | We coupled the whole public schedule to a single oracle and compared hashed guard decisions under two requests. No term \(2176a\) occurs in the explicit subtotal. | For the hashed comparison we charge any non-fresh active transcript read. We have no campaign estimate for this charge or for observation of hidden oracle assignments. |
| Publication | The fourth minor and its failure probability still required justification. | We proved a uniform one-attempt bound and an eight-attempt bound including private sampling failure for every valid witness in the independent pool model. | Extension to the online prover requires control of the hashed challenge distribution. |
| Packed certificates | The symbolic entries were hypotheses of the determinant applications. | We proved all four entry identities in Lean and supplied the specialisations to the rank argument. | No entry hypotheses remain for the model. Rust correspondence remains separate. |

The [full statements and axiom reports](lean/P12-statements.txt) include the types of all 558 named declarations checked in [Audit.lean](lean/P12/Audit.lean). Below, `Online` abbreviates `V2.ZK.Campaign.Seeded.Online` and `Wire` is its subnamespace.

## Experiment and simulator

Fix an enumeration \(e:\operatorname{Fin}(|F|)\simeq F\), types \(I,V\), a public family \(A:I\to\mathtt{PublicPayment}\) and an adaptive [client](lean/P12/Bound.lean) \(t:\mathtt{Client}\ I\ V\ n\ r\). A public payment consists of valid public data, the envelope and sixteen fingerprint bytes. We proved in [statementBytes](lean/P12/Decoder.lean) that the 2,037 statement bytes agree with the public encoder. A real input also requires \(w_i:\mathtt{Online.Witness}(\mathtt{statement}(A_i))\) for each index. This consists of geometry, a valid payment trace, a family of trial data indexed by complementary random coordinates, and the four functions of [Arithmetic](lean/P11/Leaves.lean).

The client chooses the next request or payment index after each digest or payment result. It makes exactly \(n\) payments and \(r\) external requests. It may retain all results in \(V\) and return a distribution on \(V\). A success contains the attempt index in \(0,\ldots,7\) and the proof bytes. The other results are seed failure, scan failure and exhaustion. The interface excludes timing and intermediate rejection reasons. We make no claim for a service that discloses more.

We defined [Wire.interact](lean/P12/Interface.lean) with arguments \(e,A,t\) and the initially empty store. On a query it reuses the cached answer or samples a uniform digest. On a payment it samples complementary coordinates, runs at most eight independent trials with the four-group guard, samples the public masked observation and reconstructs the released bytes and paths. We retain prior answers and insert disclosed pairs. When a disclosure contains incompatible values for a new key we choose one value. Agreement with a real oracle in this case requires justification. The public inputs exclude the private trace, witness arithmetic, witness-dependent oracle domain and precomputed table. We defined a probability law in Lean and have no running-time bound for an executable simulator.

We defined [Wire.real](lean/P12/Owner.lean) using the private derivation and online oracle of pass 11. We take the union of the keys reachable in the compiled game with the client's public query set over all legal replies. The union is finite by induction on the game and the finite digest, tape and proof alphabets. In `enlarge` we proved invariance under extending this table. In `consistent` we proved equality between the lazy simulator and its table version for any domain containing the public query set.

### Statements for arbitrary adaptive tests

Write \(P\) for `Wire.projectedCampaign` on the client's public query set, \(S\) for `Wire.interact e A t start`, and \(H\) for `Wire.real e A w t`. For any \(T:V\to\mathtt{PMF}\ \mathtt{Bool}\), let \(d_T(X,Y)\) be the absolute difference between the probabilities of true after applying \(T\) to draws from \(X\) and \(Y\). In [Owner.lean](lean/P12/Owner.lean) we proved the following inequalities for all the inputs above.

* In `projectedView`, \(d_T(P,S)\le nL\) with no exposure hypothesis.
* In `adaptiveView`, for \(r\le q+1369k+2^{28}p\), \(d_T(H,S)\le\min(1,n(C+L)+E)\), where \(E=\mathtt{exposureCost}\ e\ A\ w\ t\).
* In `ownerView`, for the stated campaign, the same query limit and \(E\le 2^{-128}-\mathtt{Strict.total}\ n\ q\ k\ p\), we proved \(d_T(H,S)\le 2^{-128}\).

For \(P\) we run [Checked.observe](lean/P12/Report.lean) on the payment relation. We retain the 27 by 119 base observation, 600 joint and 270 semantic coordinates, the trial pool, complementary randomness and retry outcome. We use the same public decoder as in \(S\). We proved the replacement first at fixed complementary coordinates by applying `StrictRank.stopped`, then averaged over those coordinates. We applied the result to each continuation in [projectedPrivacy](lean/P12/Public.lean). This uses the zero slope on the section supported on the two direct groups and independence of the last two helper vectors on every passing draw. There is no extra root loss per retry for these conditions.

### What we charge for the online oracle

There are \(8(3(2\cdot 2^{21}-1)+245)=100{,}665{,}232\) public reservations per payment. The statement read and 151,520,064 private reservations bring the total to 252,185,297, within \(2^{28}\). A reservation need not produce a new answer. We proved in [deferredIssue](lean/P12/Replay.lean) that, for any continuation, one can replace a uniform table by sequential sampling at the first use of each key and a uniform completion on unread keys. We keep the three trees and 245 transcript positions in each attempt in execution order. A skipped position takes a tape coordinate. Its dummy read leaves no record and we proved that we can defer assigning that key. Otherwise a later query to the public statement could incur a disagreement solely from the unused dummy draw.

In [allocate](lean/P12/Allocation.lean) we proved injectivity of the reserved positions and invariance of the private coins under changes to them. In [pay](lean/P12/Join.lean) we identified the distribution of the entire idealised private payment and its continuation with replay on the same tape that we use for the masked projection. This step preserves repeated keys and the prior store. The cost \(nC\) comes from applying `Online.many` before this equality. We used the stopped masking argument directly at the payment step, since a second application of the private replacement would charge the same derivation twice.

In [exposure](lean/P12/Exposure.lean), fix the store at the current prefix. Use one tape for the online payment and its projection. Compare the resulting online cache with the old cache extended only by disclosures from the projection. Complete both caches with the same independent table. We charge one if either of two events occurs.

1. The online and projected outcomes differ, including the selected attempt, sample and entire released log.
2. Some key read by the continuation on the projected completion has different answers under the two completions. This includes reads inside later payments.

We proved equality of the two continuations off this event. In [extra](lean/P12/Campaign.lean) we sum its conditional probability over payment positions, averaging over prefixes generated by the projected process. This is \(E\). We do not assume independence of successive payments. The event is sufficient for the comparison and can overestimate distinguishability. In the simulated experiment we return the digests requested by the client and retain disclosed paths. The client has no direct access to the hidden tree assignments. Consistency of every future observable answer with those assignments is part of the unbounded term.

In [hashedGuard](lean/P12/Hashed.lean) we fixed private coins and compared any two requests and starting stores. In each experiment we sample one uniform table on a finite key set, compute commitments and obtain challenges from that same oracle. We proved that the distance between the laws of the eight pairs of liveness flags and verdicts is at most the probability, under common reservation words, that either replay fails [clean](lean/P12/Guard.lean). Failure means an issued transcript key is outside the table or already assigned. Tree reads may repeat. This is a coupling of distributions. We have neither pointwise equality for two witnesses evaluated on one fixed hash function nor a uniform bound on the exceptional probability. The comparison concerns the guard alone and we do not count it a second time in the subtotal.

### Reconstruction and its limits

We implemented the decoder in [Decoder.lean](lean/P12/Decoder.lean), [Assembly.lean](lean/P12/Assembly.lean) and [Wire.lean](lean/P12/Wire.lean). We recover the first two opened leaves from the base and joint observations under the coordinate identities in [firstWord and secondWord](lean/P12/Leaves.lean). In [batched](lean/P12/Combined.lean) we proved the affine reconstruction of the batch under the balance condition \(\forall c,\ \mathtt{weighted}\ p\ t\ c\ 0=0\) and the specified displacement. We proved the folded sibling evaluation in [opensFold](lean/P12/FoldOpen.lean) under the node identification. In [recoverRounds](lean/P12/Partial.lean) we recovered the constants of the ten partial polynomials backwards from their positive coefficients and the terminal value. In [paymentTotal](lean/P12/Result.lean) we identified the recovered total for the payment summand with the Boolean cube sum.

We included the out-of-domain values, fold rows, final claims, six certificate rounds, openings, sibling digests and inverse hints. The path capacities are 347, 347 and 307 digests. We proved `Wire.simulatorFormat` for every outcome in the support of a simulated payment. On success this is exactly [Sequential.format](lean/P9/Wire.lean), namely 65,372 bytes, the 16-byte header and canonical words in the two field portions of each of the 21 openings. For failure the predicate is true. This result alone gives no transcript acceptance guarantee.

In particular, `challenged` identifies the raw pool before the online skips. We still need equality on the coordinates actually consumed after stopping and skipping. We need the full identities for the claims and final certificate, the balance and displacement identities for the implemented witness, and agreement of each of the four arithmetic functions with the trace and trial data. The current product type permits an unrelated function to encode a private bit in a released field word. Validity of the trace places no constraint on that function. Consequently there is no general argument from those hypotheses alone to the required small \(E\). The remaining task is to instantiate and prove these identities for the real payment computation, handle prior or repeated oracle keys and bound later discovery of hidden assignments, including after an abort.

## Uniform publication in the independent pool model

### Entry identities

For each pair of indices of each minor we proved equality of the selected symbolic entry with the corresponding packed digit under the indicated field embedding. We used [maskEntries](lean/P12/Mask.lean) and [directEntries, traceEntries and helperEntries](lean/P12/Certificates.lean).

| Order | Entries | Specialisation and matrix |
|---:|---:|---|
| 319 | 101,761 | `maskMatrix (artificial dTest)`, with quadratic coordinates \((23,11),(31,13)\) |
| 119 | 14,161 | `Base.matrix (Base.sample vector)`, with the selected trace columns |
| 209 | 43,681 | `helperMatrix (artificial test)`, including a separate check of the zero second coordinate |
| 91 | 8,281 | `maskW (artificial test)`, with the selected spare weights |

The total is 167,884 entries. We proved the field identities before evaluating the bounded row checks in the kernel. We verified the 1,024 cached weights in [WeightsTable.lean](lean/P12/WeightsTable.lean). For the trace we used five base coordinates and verified the denominator inverses. We combined these equalities with the existing packed inverse certificates to prove `V2.ZK.Packed.Eval.tests : Honest.Trial.Four.Tests`. The fourth polynomial may have its own nonzero evaluation point. We need each polynomial to be nonzero separately. No external entry computation is a premise of this result.

### Degree and probability

In [Concrete.Fibre.Four.polynomial](lean/P12/Degree.lean) we cleared the denominators with nonzero row factors. For any injective choice of 319 rows, at most eight have the first extra cost and at most 28 have the last. Hence the nonzero polynomial in 18 field draws has total degree at most

\[
8\cdot1024 + 319\cdot6 + 28\cdot3195 = 99{,}566.
\]

On a valid circle draw, nonvanishing implies the order 319 minor condition at the fixed nodes. In [testNodes](lean/P12/Nodes.lean) we included this minor in the product for the 21 sampled nodes. The total degree is at most \(106{,}845 + 319\cdot255=188{,}190\). We used the conditional Schwartz–Zippel bounds for the field draws and sampling without replacement for the nodes. In [Four.failure](lean/P12/Publication.lean) we included the helper determinant and the circle and scan failures.

Put \(b=2^{31}-1, f=b^5, U=2^{256}, a=\lceil U/f\rceil/U, u=a/(1-ba)\), and \(D=(af)^{10}(uf)^3\). Our upper bound on the probability of failure to publish in one independent trial is

\[
\frac{188190}{2^{21}-20}+\frac{15870}{b}D+
(8192+54176+99566)u+2a+3(ba)^{16}+3u+2^{-679}.
\]

We proved in [Four.upper](lean/P12/Fibre.lean) that this is below \(897443/10^7\). Its rounded value is 0.08974423064408026. For every field enumeration, uniform pool \(\mu\) and \(g=\mathtt{StrictRank.check}\ e\ \mathtt{Domain.node}\), we proved in `Packed.Eval.uniform`

\[
\Pr_{i\sim\mu}[g(i)=\mathtt{inr}(\mathtt{some}\ i)]>0.9102557,
\qquad
\Pr[\mathtt{retry}\ \mu\ g\ \mathtt{noPublication}\ 8\ []]<4208/10^{12}.
\]

In [Online.liveness](lean/P12/Liveness.lean) we proved \(\Pr[\mathtt{aborted}\ e\ w\ u_0]<4208/10^{12}\) for every valid witness and every fixed choice \(u_0\) of the complementary coordinates. We bounded the eighth power of the rejection probability, added \(8/2^{70}\) for terminal scan failure and allowed less than \(2^{-200}\) for private sampling. This per-payment probability concerns availability. In the privacy comparison the observer can distinguish the types of final failure.

## Exact campaign arithmetic

We used \(B=151{,}520{,}064\), \(n=k=p=1{,}048{,}576\), \(q=2^{96}\) and the same \(U,f\) as above. The external request ceiling is 79,228,162,514,264,619,069,956,161,536. Including internal reservations we used

\[
R=q+1369k+2^{28}(p+n)=79{,}228{,}162{,}514{,}264{,}900{,}544{,}932{,}872{,}192.
\]

The private derivation and sampling terms per payment are respectively

\[
C=\frac{B^2+200(1+R)}{U},\qquad
L=8\left(\frac3U+\frac{29595}{2^{496}}\right)+24576\left(\frac{U\bmod f}{U}\right)^2.
\]

We recomputed the fractions with [p12_check.py](p12_check.py) and checked the subtotal against [Strict.evaluation](lean/P11/Numerics.lean). The [exact fractions](lean/P12-numbers.txt) are accompanied by rounded decimal values.

| Quantity | Rounded value | Negative binary logarithm |
|---|---:|---:|
| \(nC\) | \(1.434929627468625\times10^{-40}\) | 132.356143810225 |
| \(nL\) | \(2.791696911106839\times10^{-61}\) | 201.156471468565 |
| \(n(C+L)\) | \(1.434929627468625\times10^{-40}\) | 132.356143810225 |
| \(2^{-128}-n(C+L)\) | \(2.795242914308856\times10^{-39}\) | 128.072222037918 |

In [Wire.available](lean/P12/Bound.lean) we proved \(2^{-129}<\mathtt{residual}<2^{-128}\). Dividing this remaining allowance by \(n\) gives about \(2.665751375492912\times10^{-45}\). This is an average allowance only. With no estimate for \(E\), the unconditional numerical upper bound from `adaptiveView` can be one.

## Focused checks and receipts

We started from `225da5de44445b807aae5ce59cac6aed5dcc5f67`. The final Lean source revision is `b0d074c5a79aadd063a982479b1933fcf16ce1bb`. We compiled one file at a time with the existing AspisFormal v4.32 environment. We reused object files for unchanged imports. We first checked the generic lemmas, then individual entry checks, the dependent results and the axiom audit. After changing the handling of skipped reads we rechecked the affected imports and the audit. We ran no package build, frozen release replay, SBF build, simulation or network transaction.

The [target receipts](lean/P12-receipts.tsv) and [import receipts](lean/P12-imports.tsv) record the last successful check per source. The source revision identifies a committed copy with the exact file hash. We also record the branch head at compilation because we checked edits before committing them. Times include the Lake invocation. Totals exclude failed drafts and superseded runs. Peak RSS is the maximum recorded for one invocation. Swaps are the counts reported by the operating system.

| Measured set | Targets | Sum of wall times | Peak RSS in bytes | Exit codes | Swaps |
|---|---:|---:|---:|---|---:|
| Unchanged imports | 277 | 941.59 s | 4,981,882,880 | All 0 | 0 |
| Pass 12 including audit | 60 | 399.93 s | 5,790,515,200 | All 0 | 0 |
| Audit alone | 1 | 2.90 s | 3,041,312,768 | 0 | 0 |

We used the following single-file command from the formal project with the absolute source root, source file, object file and local import cache supplied as environment variables.

```sh
LEAN_NUM_THREADS=1 LEAN_PATH="$CACHE" /usr/bin/time -l lake env lean -j1 -M6144 \
  --root="$ROOT" -o "$OBJECT" "$SOURCE"
```

For each declaration we ran `#check` with explicit arguments and `#print axioms`. Ten required no axioms. For the other 548 the union was `propext`, `Classical.choice` and `Quot.sound`. We introduced no axioms and used no admissions or native decision procedure. The SHA-256 of the statement and axiom record is `77597303a3cff0bc9e17b38c7fb8352883a60240f5b7ba996ff624d1d6eab49d`.

### Failed drafts and changes to the arguments

We kept the memory setting fixed. During development some concrete terms caused excessive reduction. The measurements in this paragraph concern failed drafts and are separate from the checks above. Each recorded run had zero swaps.

* For `deferredIssue` two attempts to specialise the schedule too early reached 6,778,781,696 bytes in 18.49 s and 6,858,686,464 bytes in 20.54 s. We proved the generic `deferredDrive` first and used `wholeAt` to keep the outcome and store together.
* For `payIdeal` direct reduction of a payment reached 6,909,247,488 bytes in 18.34 s. We rewrote with `stepAsk`, `Secret.payIdeal` and `emit`.
* Direct entry evaluation reached 6,445,285,376 bytes in 95.63 s. We verified the dual weights separately in 9.67 s. The calculation across rows 255 through 268 still reached 6,442,582,016 bytes in 67.46 s. We verified these rows in seven pairs in [LastD.lean](lean/P12/LastD.lean) and used that result in [Direct.lean](lean/P12/Direct.lean). Both checks completed.
* We did not retain the first failed guard timing. A further attempt reached 7,058,096,128 bytes in 15.54 s. We generalised over the length and ordering of events and specialised `coupled` only after proving it. For a separate elaboration timeout in the leaf reconstruction we supplied the coordinate agreement explicitly.

From `docs/v2-128`, run `python3 -B p12_check.py` for the rational arithmetic, receipt hashes and axiom record, and `shasum -a 256 -c lean/P12.sha256` for the artefacts. These are evidence checks. To recheck the mathematics one needs the Lean sources and their dependencies.

## Remaining work

We still need the online payment identities and the estimate for \(E\) above, including a quantitative comparison for the guard with hashed commitments. We also need correspondence with the Rust overlays and SBF execution. We have left open the executable verifier and public parser, concrete geometry and codes, the soundness argument across Lean versions, spend semantics, the SHA-256 margin and extraction cost accounting.
