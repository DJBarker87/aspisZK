# Aspis V2 mathematical models, pass 8

I proved an interactive extraction bound for the payment relation with the corrected Poseidon evaluation. For every adaptive prover, the probability of accepting without extracting a valid witness consistent with a solution is at most $R<2^{-133}$ under the code and proximity hypotheses below. The probability is over the independent verifier challenges in the interactive model.

Target not yet established. The objective is more than 128 bits of classical security without grinding, with verification and settlement, including pool operations, in one transaction costing at most 1,300,000 CU after staging. The main gaps between the mathematical results and this objective concern byte registration, the shared oracle and the numerical rank certificates. I worked on the mathematical models and made no CU measurements or Rust correspondence claims.

## Evaluation away from the Boolean cube

For the seven Poseidon lanes I used the last four coordinates to form the local selectors and the first six to sum the selectors of blocks 0 through 56. I combined the round constants before taking fifth powers. Averaging the row residuals after taking the powers gives a different polynomial. At the point with eight zeros followed by 1 and 2, the weights of local rows 2 and 3 are −1 and 2. With zero openings the first intermediate residual is $(-c_0+2c_4)^5$ in the base field. I obtained 1,330,905,099, where the earlier expression gave 952,137,879. The first number refers to one word. I also proved the equality of the packed lane 6 with the four-round formula.

I checked the [state openings](bincu_gaff.py#L666), the [round functions](f5w24_statement.py#L1905), the [seven packed outputs](f5w24_statement.py#L2172), the [selector construction](f5w24_statement.py#L3240) and the [degree calculation](PROOF128.md#L103). In [the Lean model](lean/P8/Poseidon.lean) the seven lanes have the mixed-constant definition at every field point, so agreement holds for any draw of the semantic challenge. The identification with the overlay is by inspection. I proved the specialisation to a single transition and the equality of all 33 lanes with the row formulas on every Boolean input, including the successor, XOR by 12 and both helper columns.

For each variable the state and XOR openings have degree at most one and the successor opening has degree at most ten. The two groups of selectors use disjoint variables. The degree of each packed lane is at most 26 before multiplication by the equality weight, with a separate bound of 18 for each cleared copy lane. The full masked summand has individual degree at most 27.

## Partial sums and adaptive registration

Write $g$ for the true summand of a listed tuple and $r$ for the ten semantic challenges. In round $i$, numbered from zero, I used the univariate polynomial

$$p_i(t)=\sum_{b\in\{0,1\}^{9-i}}g(r_0,\ldots,r_{i-1},t,b).$$

I represented this sum over ten bits by dividing out the $2^{i+1}$ copies of each suffix. I proved the boundary identity $p_i(0)+p_i(1)=p_{i-1}(r_{i-1})$ for $i>0$. The first boundary equals the verifier's true total, and the last evaluation equals the terminal expression on the true openings. For the first equality I expanded the recursive interpolation as an equality-weighted sum, summed the four helper contributions and obtained $512\sum_i(2d_{i0}+\sum_{j=1}^{27}d_{ij})$ for the mask.

At each absorption I used the history available to the prover. The choice of up to 469 candidate tuples depends only on the committed columns. Extending the history by arbitrary unused coins leaves that choice unchanged. This gives a single [adaptive strategy](lean/P8/Strategy.lean) for all verifier coins, including the prefixes of both sequences of rounds. I derived every comparison table for this strategy. The [interactive bound](lean/P8/Interactive.lean) retains the geometry and its code properties, the typed statement, the scan and the named hypothesis `BCH25_Theorem_4_6` over the quadratic extension. I kept the independent [Lean 4.36 development](lean-arklib/) separate from the Lean 4.32 proof.

For byte queries the earlier probability bound is $Q\lambda(659/1000)2^{-133}+(\binom Q2+Q(Q+1))/2^{256}$, with $\lambda-1<2^{-95}$. It still requires registration on the decoded paths. I proved a [specific obstruction](lean/P8/ReaderGap.lean) to inferring that premise from the current decoder. Given a decoded transcript, I can change the auxiliary reader to return a different sent polynomial in every masked round while preserving decoding with the same paths, log and coins. If the transcript has a listed in-code candidate, no choice of bit order or links can then satisfy the tables. This is a conditional incompatibility of the interfaces. It gives no accepted forgery. To apply the byte bound I still need a concrete prefix parser that binds every sent polynomial and previous challenge to the same transcript and a proof of registration for that parser.

## Private draws and the shared oracle

I modelled one uniform 256-bit master draw and seven retry requests to the cached oracle. The statement query precedes the private requests. Each of the eight attempts has ten slots, starting with the master or retry word and continuing with the three fixture digests, precommitment, binding, master salt and three tree seeds. I used 2,037 public bytes and 16 fingerprint bytes as inputs. The [byte requests](lean/P8/Derivation.lean) are causal, and I proved the recovery of a protecting word from each key. The statement and prior keys need not be fresh.

For a history of $a$ earlier queries and any probabilistic observation of the 80 words, I bounded the distance from the independent tape by $(56+80(a+1))/2^{256}$. This counts 28 possible pairs of attempt words, 28 pairs of nonces and hits on the history including the statement query. I assumed no injectivity of the nonces. I proved the same comparison for the 24 tree seeds jointly, identified the seed in each leaf salt request and separated the derivation requests from the 150,994,920 tree sites. For joint injectivity of the actual keys I require distinct input labels. The comparison with the independent tape already charges collisions in the derivation stage.

For each attempt I split one expander tape into 21,345, 8,250 and 3,072 pairs. The stopped sampler tests all three fixture digests for zero. I corrected the inactive sums at coefficient 1,023 for each helper and at coefficient 0 for D. The correction fixes balanced inputs and preserves all 280 selected D entries. I proved uniformity on the balanced space and used this correction in the stopped privacy and joint results. The earlier generic reserve experiment in `P5/Rows.lean` remains separate.

I proved a comparison for [stopped observations after cached derivation](lean/P8/Context.lean). With $U,f,r,A$ as below, its error is at most $(56+80(a+1))/U+8(3/U+29595/2^{496})+24576(r/U)^2+2176A$. In this experiment the remaining expanders and challenge draws are independent. The output is the observation at stopping, before any further queries to the private cache. The campaign comparison requires a separate argument about those queries.

## Payment observations and campaign privacy

I centred the batched base column by subtracting a representative with the same 92 individual observations. When the two helper multipliers span the quadratic extension, I proved that the remaining change in the batch and the contribution of the active helpers together lie in the whole joint image and have all three balances zero. I used the concrete coefficient order and both active and inactive supports.

For fixed base openings each cleared copy residual is affine in the corresponding helper. I recovered the positive coefficients of the ten partial sums by interpolation at 28 distinct points. A mask coefficient of degree $j>0$ in round $i$ contributes $2^{9-i}d_{ij}$ in that coordinate. I proved that varying the padded openings changes the 270 coefficients by the mask map plus $\eta$ times a linear map independent of $\eta$. With the rank guard satisfied this gives the required directions in the kernel of the openings.

The [payment context](lean/P8/Context.lean) specialises the single-proof comparison to the payment relation. I constructed a deterministic observer for eight attempts and proved its distribution for a uniform input. I accounted for the unused 235 bits of each 256-bit scan word when proving that the sizes allow a split into 523,824 observation words and 150,996,240 other words. A bijection of these finite spaces alone does not identify the order or content of the hash queries.

The following table records how I treated the 19 arguments of the earlier context constructor. A parameter in the last column still needs an instance for an execution of V2.

| Earlier arguments | Derived in this model | Remaining inputs or restrictions |
|---|---|---|
| History, field enumeration, line node, relation | Byte histories and the payment relation for a typed statement and geometry | Actual history, enumeration, node map, statement and geometry |
| Computation and valid trace | A computation with the centred batch and interpolated semantic response | A valid witness and the family of fixed data described below |
| Encoder, error, failure, public session | Point masses for the three deterministic outputs | The three output functions and the public continuation |
| Endomorphisms and directions | Derived from the concrete correction, batch offset and affine response | No separate direction hypothesis for this computation |
| Two size inequalities and the budget | Both size inequalities | The history length and continuation reads must satisfy $a+q_{\rm suffix}\le Q+1$ |
| Circuit, public equality, wiring and observation law | Constructed the circuit from the program and allocation, with public equality by definition and the observation law by proof | Causal byte program, allocation, initial state and wiring for each input |

The new fixed data are the batched base column, active helper entries, reference trace, two copy pairs, $\theta$, equality point and $\mu$ as functions of the witness, base noise and draws excluding $\eta$. I proved the algebraic statements for every such family. I have yet to realise these inputs from a single payment transcript, to encode and separate all remaining non-tree queries, and to prove the visibility, public cache and hidden-input conditions for the shared oracle. In particular I have not instantiated the 19 arguments simultaneously for every adaptive history and real continuation.

Let $n$ count the honest proofs under comparison, $q$ the external queries, $k$ the submissions and $p$ the proofs requested by the adversary. Put $B=2^{28}$, $U=2^{256}$ and $f=(2^{31}-1)^5$. I calculated $r=U\bmod f=381116250383543610507298442165971595567872$ and $A=\lceil U/f\rceil/U=2535301206359416914826800145153/U$. I charged 1,369 reads per submission and one full cap per other proof. The read budget for each replacement is

$$Q=q+1369k+B(p+\max(0,n-1)).$$

Conditional on the single-proof contexts, the total variation distance between the final views is at most

$$\varepsilon=\min\{1,n[(B^2+2B(Q+1))/U+8(3/U+29595/2^{496})+24576(r/U)^2+2176A]\}.$$

I proved the [exact comparisons](lean/P8/Crossings.lean) with $2^{-128}$. The logarithms are rounded evaluations of this expression with $k=p=0$.

| External queries | Proofs | $-\log_2\varepsilon$ | Proved comparison |
|---:|---:|---:|---|
| $2^{96}$ | 7 | 128.192458 | $\varepsilon<2^{-128}$ |
| $2^{96}$ | 8 | 127.999813 | $\varepsilon>2^{-128}$ |
| 0 | 61,680 | 128.000022 | $\varepsilon<2^{-128}$ |
| 0 | 61,681 | 127.999999 | $\varepsilon>2^{-128}$ |

An upper bound above the threshold leaves the actual distinguishing advantage undetermined.

## Publication and the rank certificates

I proved two inequalities for the concrete matrices under the helper basis condition. Write $h$ for the rank over G of the helper matrix restricted to the 817 inactive entries, $u$ for the rank with all 1,024 entries available, and $d$ for the rank over F of the first 92 mask observations on the 744 spare entries. Then

$$2h+d\le\operatorname{rank}_F O_{\rm spare},\qquad \operatorname{rank}_F O\le 2u+92.$$

For the lower bound I projected onto the D observations and combined the helper contributions in the kernel of this projection. For the upper bound I reconstructed each extension value from its two coordinates and retained the 92 separate D observations. The combined map is injective because the two helper multipliers form a basis. I derived this basis condition from the nonzero determinant test on the draw.

Consequently $h\ge209$, $d\ge91$ and $u\le209$ suffice for the bounds 509 and 510. With trace rank 119 and successful circle and index draws these inequalities imply readiness. I proved the [conditional publication result](lean/P8/Publication.lean) directly from the four polynomial screens, their chains and these rank conditions outside their failure events. Under those hypotheses the probability of publication on one trial exceeds 0.9387089 and the probability of no publication in eight trials is below $1992/10^{13}$.

I proved the prediction bound for distinct coordinates from the 22 independent digest words. The concrete cleared matrices, determinant certificates, unrestricted rank upper bound and the remaining prediction laws for the line and circle draws are open. I have not certified the ranks 119, 209 or 319. The direct projection argument uses the 91-dimensional D projection in place of the full 319-dimensional spare D calculation. Both that projection bound and the numerical joint bounds remain conditional.

## Where this comes from

The source revision on `v2-128-lean-p8` is `1709a2ba1bbc8e4af352855e9ccdd8152f1e2fc5`. The [full statements and axiom reports](lean/P8-statements.md) come from [the audit](lean/P8/Audit.lean). I checked 323 declarations, of which 16 used no axioms and 307 used subsets of `propext`, `Classical.choice` and `Quot.sound`. The [manifest](lean/P8.sha256) covers the changed sources, the report and the evidence files. Earlier manifests refer to their own source revisions.

The [receipts](lean/P8-receipts.tsv) record the last successful check of each source matched by SHA-256. I used the prepared Lean 4.32.0 project with its compiled Mathlib cache. From that project, with `ROOT` set to the V2 Lean directory, `CACHE` to the local module cache and `MODULE` to a relative module path without the extension, I ran one file at a time with

```sh
LEAN_PATH="$CACHE:${LEAN_PATH:-}" /usr/bin/time -l lake env lean -M6144 -j1 --root="$ROOT" -o "$CACHE/$MODULE.olean" "$ROOT/$MODULE.lean"
```

All 206 focused checks in the receipts exited 0 with zero reported swaps. They include the prerequisites, all 61 changed or dependent targets, and the pass 5, 6 and 7 probes. The sum of the recorded wall times was 588.70 seconds and the highest reported RSS was 3,893,854,208 bytes. For the 40 new files the corresponding measurements were 112.59 seconds and 3,149,758,464 bytes. The audit took 2.50 seconds with a peak RSS of 2,986,393,600 bytes. I ran no package build, frozen manifest replay, Rust or SBF build, deployment or network transaction.
