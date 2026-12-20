# Aspis V2 mathematical models, pass 7

Target not yet established. The objective is more than 128 bits of classical security without grinding. After proof staging, verification and settlement, including pool operations, must fit in one transaction within 1,300,000 CU. I worked on the mathematical models in Lean 4.32.0. I made no new CU measurements.

I proved integer conservation for the payment relation and transferred an extraction failure from a specified byte reader to the grouped oracle. I also proved the adaptive privacy bound below. The single-proof comparison still requires a description of the shared oracle computation. The distinction matters even for the numerical example with eight proofs.

The [full statements and axiom dependencies](lean/P7-statements.md) include the types of the reader and campaign constructors. The following table compares the inputs with those in [pass 6](LEAN-P6.md).

| Part | Earlier input | Discharged here | Retained or added |
|---|---|---|---|
| Payment relation | Five opening and evaluation functions, an arbitrary typed statement | Definitions for all five functions, a validation predicate, layout after validation, endpoint evaluations, scalar spend equations from a valid witness | Canonical typed input, geometry and a valid witness for the spend implication. Hash and tree semantics remain open. |
| Comparison tables | Eight fields besides copy | Seven fields and the row, equality, helper, total and sent parts of the semantic field for a fixed transcript | Code properties, bit order, true semantic partial sums and construction of the prefix reader for those tables |
| Byte extraction | A transfer implication for an arbitrary event | Transfer for the indexed reader, including missing branches and extraction failure | Explicit byte event, layout, scan, packing, message decoder and registration on decoded prefixes |
| Publication | Four polynomial screens and coefficient chains, helper prediction and a minor certificate | Generic construction of screens and chains, helper prediction, a joint draw for the points and the guard | Concrete polynomial entries, degrees, witnesses, conditional atom bounds and the implications for the joint ranks |
| Privacy | A comparison of the raw observations with ideal blocks, omitted seed calls and abstract wiring | Stopped independent sampling, the two stages of tree seed derivation, the balance correction and a hybrid over a fixed list | Distinct fixture nonces for the seed lemma, fresh random function on the indicated domain, circuit wiring, identification of its raw observation law, affine perturbation and a context for each replacement |
| Extraction cost | Field operations and callback counts | No change | Arithmetic inside callbacks and a computable extractor remain open. |

## Payment and extraction

I used $M=\mathbb F_{2^{31}-1}$, its quintic extension $F$ and the quadratic extension $G$ of $F$. The [public input](lean/P7/Validation.lean) represents the asset, amounts and digest limbs by field elements after canonical decoding. I checked the pool, deployment domain, fee and payout address, the withdrawal amount and destination, the live identifiers, the sequence and index increment, tree capacity, empty roots and frontier rules. The frontier lemma needs the digest at the carry level if the carry is below 20. The public predicates follow the conditions in [the statement overlay](f5w24_statement.py#L948) and [its transition predicate](f5w24_statement.py#L2796).

For any geometry, statement accepted by validation and witness satisfying the payment relation, [the spend theorem](lean/P7/Spend.lean) gives three integers below $2^{30}$ with $input=paid+change+fee$. The input and change are the entries in column 6 of rows 44 and 508. For a transfer the payment is the entry in column 6 of row 460. For a withdrawal it is the positive public amount. I used independence of the first four powers in the quintic basis to unpack the base-field residuals, recovered the bits in the amount and conservation rows, and compared coefficients of the enabled copy polynomials. The two additions are individually at most $2^{31}-2$, so neither can wrap. This still leaves the interpretation of the Poseidon computations as note ownership, commitments, nullifier, membership and append operations, together with the requisite binding assumptions.

The [AIR](lean/P7/Air.lean) uses row selectors, the successor and XOR shifts, the mask evaluation, the two copy helpers, and basis weights for the circle and final query. The circle denominator is nonzero since $|F|$ is 3 modulo 4. For every in-code tuple I proved the endpoint law by expanding in the coordinate basis. For the final six rounds I multiplied the two affine sections of each adjacent pair and summed over the remaining pairs. I proved the boundary and evaluation identities and dependence on the preceding coordinates alone.

For a fixed transcript, a bit permutation and code properties, I constructed [comparison tables](lean/P7/Tables.lean) on a list of 469 candidate tuples. Both affine tests select a nonzero row when one exists. The three error polynomials have degree at most 7, 6 and 6. The outstanding semantic statement requires, for each listed in-code tuple, a choice of index whose ten degree-at-most-27 polynomials form a chain from the true total to the terminal evaluation on the true answers. The fixed transcript is available to this construction. I have yet to derive those partial sums for the payment selectors and realise the comparisons from the information available at each absorption.

### The byte event

The [reserved response](lean/P5/Reserve.lean) returns an option. The total oracle offer remains necessary in the change of random tape because an adversary may request any string. I changed the two earlier diagnostics to refer to the total offer. Their conclusions about an unmatched offer still hold.

The [reader](lean/P7/Reader.lean) uses first occurrences of state producers, predecessor paths shorter than 246 and a canonical 2,560-byte final payload. A completion agrees with every successful squeeze for the indicated reservation. An unmatched squeeze supplies no constraint. A coin is determined only if every agreeing completion produces it, with only the current coordinate required in each of the ten semantic and six final rounds. This definition allows unused words after the scan stops. I proved that every lift gives an agreeing completion. Equivalence of this mathematical reader to sequential consumption of the intended requests remains open.

The [byte event](lean/P7/Transfer.lean) requires validation, successful reading and message decoding, the 21 triples of checked paths, acceptance and failure to extract a valid witness from the completed byte trees. On a clean lift I proved equality of the byte and grouped completions for every path, including absent paths. I then constructed the submission, its registered draws and the grouped winning event. This discharges transfer for this event. The bound uses the existing named BCH25 Theorem 4.6 premise in Lean 4.32, with the [separate ArkLib discharge](LEAN-BCH.md) in Lean 4.36.

For $Q$ byte calls the probability is at most $Q\lambda(659/1000)2^{-133}+J(Q)$, where $J(Q)=(\binom Q2+Q(Q+1))/2^{256}$, $\lambda-1<2^{-95}$ and $\lambda(659/1000)2^{-133}<R$ for the sum $R$ of the stage costs. This requires the remaining registration implication for the supplied packing, decoder and auxiliary reader. At $Q=2^{128}$ the collision term alone is $3/2+2^{-129}$. A payment security reduction still needs a sufficient collision margin and the code properties for the chosen domain.

## Publication

The [sample space](lean/P7/Points.lean) contains three streams of sixteen digests, 64 uniform line indices and 22 additional digests. Ten field draws give the semantic point, one gives κ, four give two fold challenges, six give the three extension multipliers and the last gives η. The map from a line index to its node and the field enumeration are parameters. The default point entries on an abort are unused by the guard. I proved that removing the η coordinate leaves the attempt fixed, and proved the prediction and helper bounds on this same space.

For a nonzero multivariate polynomial I took the leading coefficient in the first variable and applied induction to it. Its total degree plus the univariate degree is bounded by the original total degree. I evaluated the resulting tests in reverse variable order, saving only the fibre of the observed coordinates. Given the bound on predicting each coordinate from later coordinates, I proved [the chain conditions](lean/P7/Screen.lean), including the case where a subsequent specialisation is identically zero.

For a square polynomial matrix [the rank theorem](lean/P7/Rank.lean) requires one nonzero determinant evaluation, row degree bounds and the prediction inequality. I proved the determinant degree bound by summing the row bounds over each permutation. The degree arithmetic gives $w=3174$, $v=3140$, and budgets $15870,47770,70386$ outside the lines and $128520$ on the lines. Instantiating the theorem requires the cleared entries, the degree bounds for those entries and the corresponding sampling laws. I did not certify the three determinant evaluations or prove the ranks 119, 209 and 319, the spare lower bound 509 or the joint upper bound 510.

In [the combined theorem](lean/P5/Joint.lean) I applied the trial publication result to the sampled points. Under the four screens, chains and minor implication the probability of publication exceeds $9387089/10000000$ per attempt. The probability of no publication after eight attempts, including terminal scan error, is below $1992/10^{13}$. These are conditional bounds for the guard. The privacy comparison also applies on histories ending in a scan error.

## Privacy of one proof and of a sequence

I counted 150,994,920 tree sites and [525,144 further slots](lean/P7/Sites.lean). The latter comprise 341,520 legacy, 132,000 trace and 49,152 field expander slots, 1,960 transcript slots and 512 derivation slots. The total reservation of 151,520,064 is below $2^{28}$. The numbers include unused capacity. I split a uniform expander tape into the three independent tapes of digest pairs.

For fixed fixture data with distinct nonces I proved [a product law](lean/P7/Seeds.lean) for eight tagged secrets and the 24 derived tree seeds. I partitioned a single uniform function on the union of all possible keys, first at the eight inputs and then at the 24 inputs chosen using those answers. Extracting the nonce distinguishes attempts, the final byte distinguishes trees, and the domain strings separate the two stages. The experiment requires freshness of that function relative to the fixture data. A complete cached-oracle construction must account for prior hits, nonce collisions and the remaining derivations and transcript inputs.

For each of the three field columns I found a spare coordinate at row 1023 with a unit vector as its balance image. [Subtracting the three corrections](lean/P7/Balance.lean) leaves all 280 selected entries unchanged. The map from 3,072 uniform field draws onto the balanced space is surjective and linear, so its image is uniform.

I used stopped sampling in [the single-proof comparison](lean/P7/Privacy.lean). The premises include the exact law of the raw observations, public session equality, wiring and directions of variation. In the joint theorem I obtained the directions from a balanced offset in the whole image and an affine perturbation with slope independent of η. I have yet to construct the full causal circuit, prove those raw observations have the required law, and derive the offset and affine identities for the payment computation.

For $n$ honest calls the choice from a fixed list may depend on all preceding replies, including aborts. I replaced one call at a time and averaged over the simulated prefix. Each [context](lean/P7/Contexts.lean) includes the remaining real calls in the final observation. The single-proof theorem applies to that observation without disclosing the hidden oracle state. Instantiating the contexts requires the appropriate history and session, including their read budget, for each state and replacement position.

Let $q$ count external reads, $k$ submissions and $p$ attacker-requested proofs. I charged each submission 1,369 reads and each other honest or requested proof the full cap $B=2^{28}$. With truncated natural subtraction the budget is $Q=q+1369k+B(p+(n-1))$. Write $U=2^{256}$, $f=(2^{31}-1)^5$, $r=U\bmod f$, $a=\lceil U/f\rceil/U$. For every randomised Boolean test the absolute difference in acceptance probabilities is bounded by

$$\min\{1,n[(B^2+2B(Q+1))/U+8(3/U+29595/2^{496})+8\cdot3072(r/U)^2+8\cdot272a]\}.$$

The exact values are $f=45671926060252476630107084286792841360213803007$, $r=381116250383543610507298442165971595567872$ and $\lceil U/f\rceil=2535301206359416914826800145153$. The following are rounded evaluations of this expression for $q=2^{96}$ and $k=p=0$. I used integer fractions before taking logarithms. For $n>1$ the resulting $Q$ exceeds $2^{96}$, so the entries use the expression directly.

| Honest calls | Privacy bound | Negative binary logarithm |
|---:|---:|---:|
| 1 | 3.67389629 × 10⁻⁴⁰ | 130.999813 |
| 2 | 7.34779258 × 10⁻⁴⁰ | 129.999813 |
| 4 | 1.46955852 × 10⁻³⁹ | 128.999813 |
| 8 | 2.93911703 × 10⁻³⁹ | 127.999813 |

## Where this comes from

The source snapshot on branch `v2-128-lean-p7` is `515f3de4f9b20709b66604044852c446524fc367`. The [receipts](lean/P7-receipts.tsv) give the last successful focused check of each source, ordered by dependency and matched by SHA-256 to that snapshot. The 164 files include the local prerequisites and both earlier diagnostics. All exited 0 with zero swaps reported by the timing tool. The peak recorded RSS was 3,899,162,624 bytes. For the 27 pass 7 files the sum of the recorded wall times was 235.89 seconds and peak RSS was 3,053,617,152 bytes. The [audit](lean/P7/Audit.lean) took 9.52 seconds at 2,968,109,056 bytes. Of 106 axiom reports, one used no axioms and the others used subsets of `propext`, `Classical.choice` and `Quot.sound`.

I used the prepared Lean 4.32.0 project with built Mathlib and a local cache, one source at a time. For a source in the receipt list, let `ROOT` be the absolute path to the V2 Lean directory, `CACHE` the module cache and `MODULE` the name relative to that directory without its extension. From the prepared project the command was

```sh
LEAN_PATH="$CACHE:${LEAN_PATH:-}" /usr/bin/time -l lake env lean -M6144 -j1 --root="$ROOT" -o "$CACHE/$MODULE.olean" "$ROOT/$MODULE.lean"
```

I checked the quintic and payment parameter generators and the existing source manifests. The [pass 7 manifest](lean/P7.sha256) covers the changed Lean sources and the two evidence files. I ran no package build, frozen replay, Rust or SBF build, deployment or network transaction.
