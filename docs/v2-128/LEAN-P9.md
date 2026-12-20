# Aspis V2 mathematical models, pass 9

Target not yet established. The objective is more than 128 bits of classical security without grinding. After proof staging, verification and settlement including pool operations must fit in one transaction costing at most 1,300,000 CU. I worked on the mathematical models only. I made no CU measurements and proved no correspondence with Rust.

I proved registration at the absorptions selected by the sequential reader, the unrestricted rank bound of 209 and three prediction laws for the publication calculation. I also constructed a causal byte program for fixed leaf payloads and transcript frames. I proved a limitation of the proposed payment allocation which prevents the simultaneous application of the existing campaign theorem.

I give the [full Lean statements and axiom dependencies](lean/P9-statements.md) alongside the [source](lean/P9). Below I distinguish the assumptions in [pass 8](LEAN-P8.md) from the assumptions that remain and the restrictions I imposed on the experiments.

## Byte registration and extraction

Write $p=2^{31}-1$, $f=p^5$, $U=2^{256}$, $a=\lceil U/f\rceil/U$ and $c=a/(1-pa)$. For the grouped sampler put

$$\lambda=\max\{1,(af)^{58},(c(f-p))^3\},\qquad
J(Q)=\frac{\binom Q2+Q(Q+1)}{U}.$$

For any adaptive byte user, fixed typed public payment, geometry $D$, field enumeration, layout, packing and extraction scan, I proved [`Sequential.byteOracle`](lean/P9/Wire.lean) under `Codes D` and `BCH25_Theorem_4_6 G`. Starting with an empty cache and a budget of $Q$ calls, the bound is

$$\Pr[\texttt{wireFailure}]\le Q\lambda\frac{659}{1000}2^{-133}+J(Q),\qquad
\lambda-1<2^{-95},\qquad \lambda\frac{659}{1000}2^{-133}<R.$$

Here $R<2^{-133}$ is the interactive bound from [the cost calculation](lean/Sound/Charges.lean). I kept the named BCH hypothesis in Lean 4.32. The separate [Lean 4.36 development](lean-arklib) is unchanged. The factor $Q$ and the collision term matter. For example, $J(2^{128})=3/2+2^{-129}$, so this estimate alone gives no useful probability bound at that budget.

I counted a failure when the public payment validates and there exists a successful wire read with the specified openings and final claims, authenticated paths and accepting algebraic checks, for which the extractor returns no valid witness for the payment relation. The witness must satisfy `Valid` for the given relation. I made no identification of that predicate with the complete rules for spending a note.

### What the reader checks

I used a 2,037-byte public string and a 65,372-byte proof. In [`parseProof`](lean/P9/Wire.lean) I check the magic, version, padding and opening words, then absorb the domain, public bytes and first root. I process rows 0 through 27, 30 through 35 and 49 through 55 in that order. These 41 rows include the empty frames. The opening records start at offset 12,952. After 21 records of 928 bytes, the node area starts at 32,440. The six 80-byte certificate payloads start at 64,472 and the 21 hints of 20 bytes start at 64,952. I check the three salted opening strings per query up to a permutation.

For every division of the row list into a prefix, a row and a suffix, I proved in [`allFrames`](lean/P9/Absorption.lean) that the prefix ends at the input state of the row. The reader matches the full absorption key, looks up its digest, then reads the squeeze and advances before continuing with the suffix. This is an order of dependencies. The user may have queried a cached byte string earlier. In [`boundBody`](lean/P9/Binding.lean) I proved equality with the corresponding frame payload at each active round index, including the two derived claims in row 49.

I reconstructed the messages from the selected bytes in [`Packet`](lean/P9/Packet.lean). In a sum round, let $q$ be the polynomial with its missing linear coefficient set to zero and $b$ the incoming sum. The unique linear coefficient is $b-q(0)-q(1)$. In either fold the unique fourth coefficient is $b/4-c_0$. I proved [uniqueness and prefix dependence](lean/P9/Rounds.lean) and the [fold and sum identities](lean/P9/Absorption.lean). The current payload and earlier challenges suffice.

### Change in hypotheses

In [`Strict.paymentBound`](lean/P7/Transfer.lean) the caller supplied a message parser, auxiliary tables and a registration argument for every decoded path record. I used the strict framing and draw tests and added [`ordered`](lean/P9/History.lean), a check on byte request indices. For every earlier stage and round, the first matching label in the current producer path must identify the selected earlier request. This check uses no comparison tables or hidden grouped draws.

I proved [agreement](lean/P9/Agreement.lean) of the archived bytes, roots and prior challenges, then [constructed the tables](lean/P9/Guide.lean) using the partial sums for the listed tuples. Erasing the future messages preserves the entries needed at the current absorption. I proved [`registration`](lean/P9/Registration.lean) for the resulting calls and used the same calls for reconstruction in [`restore`](lean/P9/Bound.lean). Neither `Sequential.paymentBound` nor `byteOracle` has a registration premise. I used the transport theorem directly because the older universal premise also quantifies over path data without an equality to the selected calls. I did not prove that stronger premise for arbitrary data.

The [larger failure event](lean/P9/Bound.lean) already has the same bound before I impose the wire checks. In particular, a successful frame parse alone does not imply the strict draw test. I retain `Read`, including the producer chains and agreement on every completion of the unread words. The event quantifies over a script, stopping counters, claims and a public byte string. I have yet to derive those choices and the ordered read from an independent verifier execution, connect the public bytes to the typed statement, and decode the node and hint areas into the authenticated paths. Concrete geometry, code and packing data, the hash assumptions and the Poseidon2 commitment, nullifier, membership and append semantics also remain open.

## Publication

I proved [`unrestrictedUpper`](lean/P9/Upper.lean) for every `Points` value. In the 254-row matrix there are [two line identities per query](lean/P9/Channels.lean) for 21 queries and [three fold identities](lean/P9/Folds.lean). I used them to prove injectivity of a [projection](lean/P9/Projection.lean) on the column space. I retain eight weights, 63 original channels, 64 final entries, 63 folded channels and six and five coefficients of the two polynomials. The total is 209. For the last polynomial I discard coefficient 4 and either coefficient 0 when $\beta=0$ or coefficient 1 otherwise. This avoids dividing by a possibly zero challenge.

Restricting columns gives the helper upper bound of 209. Row 4 vanishes on the spare mask columns, so the rank of `maskW` is at most 91. The trace matrix has 119 rows. In [`exactRanks`](lean/P9/Minors.lean) I proved equality at all three upper bounds conditional on nonzero minors of the corresponding sizes. I have no concrete lower-rank certificates. I used symbolic identities throughout and ran no finite-field elimination.

For a line with index $u$ I used the first coordinate of

$$g^{2(128+512\operatorname{rev}_{21}(u))},\qquad g=(2,1268011823),$$

where $\operatorname{rev}_{21}$ reverses 21 bits. I proved [agreement with the factored formula](lean/P9/Node.lean), [order $2^{31}$](lean/P9/Order.lean) by repeated squaring and [injectivity](lean/P9/Nodes.lean) on all 2,097,152 lines.

I bounded the chance of predicting a coordinate from the preceding coordinates under the uniform trial pool. The three results use different orders and completions.

| Coordinates | Proved upper bound per prediction | Construction |
| --- | --- | --- |
| 18 extension values | $c$ | [Three outside draws and 15 ordinary values](lean/P9/Predict.lean). On exhaustion I retain the first excluded value. |
| 65 base coordinates | $(af)^{10}(cf)^3/p$ | [Five coordinates for each of 13 values](lean/P9/Trace.lean). For a fixed guess I sum over the other four coordinates. |
| 21 line nodes | $1/(2097152-20)$ | [Reverse order of first occurrence](lean/P9/Lines.lean). When the number of words left equals the number needed I use every remaining word. |

On a successful scan I obtain the selected set. A determinant in a different ordering still needs a permutation argument. I do not claim the prediction law for a sorted list.

In [`fromPolynomials`](lean/P9/Publication.lean) I constructed the screens and chains using [successive polynomial specialisation](lean/P9/Fibre.lean). Instead of assuming prediction laws, screens, chains and an unrestricted rank estimate, I require the following polynomial witnesses. The first three must be nonzero. For each fixed choice of the non-line draws, the last must be nonzero and vanish whenever the circle and scan succeed, the first three evaluations are nonzero and any required minor is absent.

| Polynomial | Field | Variables | Maximum total degree |
| --- | --- | ---: | ---: |
| Trace | $M$ | 65 | 15,870 |
| Helper | $F$ | 18 | 47,770 |
| Mask | $F$ | 18 | 70,386 |
| Line | $M$ | 21 | 128,520 |

Under those conditions I proved a one-attempt publication probability greater than $9387089/10000000$ and a probability of no publication in eight attempts below $1992/10^{13}$. The denominator clearing, degree and nonvanishing proofs for the concrete determinants and the implication from their evaluations to the minors remain open. These probability bounds are conditional.

## Tree seeds, byte queries and repeated payments

I extended the pass 8 experiment without changing its definitions. In [`Extended.seeded`](lean/P9/Stopped.lean) I pass the first 80 answers to the old stopped kernel and the [forest outputs](lean/P9/Positions.lean) to its continuation. Each of the 24 trees uses its derived seed for its salt keys. Parents read earlier child answers. I included both [private tags](lean/P9/Tagged.lean), `0x7e` and `0x7f`, in the same cache. In [`paymentForest`](lean/P9/Payment.lean) I used `PrivateDraws.seeded` inside this experiment. The original function alone still ignores the tree seeds.

In [`Schedule.program`](lean/P9/Program.lean) I assigned $B=151520064$ slots. Of these, $24(3\cdot2^{21}-1)=150994920$ are salt, leaf and parent slots. The first 96 derivations and the trees together occupy $m=150995016$ slots. The [525,144 non-tree slots](lean/P9/Schedule.lean) include unused capacity.

| Use across eight attempts | Slots |
| --- | ---: |
| Original derivations and two private tags per attempt | 96 |
| Additional seed keys | 40 |
| [Expander blocks](lean/P9/Expanders.lean) | 522,672 |
| [Transcript](lean/P9/Transcript.lean) | 1,960 |
| Padding with no request | 376 |

I proved causality and [distinctness of active keys](lean/P9/Distinct.lean) when the answer labels are injective. For [`alloc`](lean/P9/Allocation.lean) I proved the addresses of the ten original words per attempt, the expander blocks, the 48 outside words, the eight scan blocks and the 22 ordinary challenge words. I used a cardinality equivalence only for the discarded coordinates. The schedule computes the trees before the remaining seed, expansion and transcript requests. I supplied the leaf payloads, proof bytes, derived claims and stopping counters in advance. I have yet to construct them from earlier answers and relate the padded block pairs to variable consumption during sampling.

For a history of length $h$, put $r=U\bmod f$ and

$$L=8(3/U+29595/2^{496})+24576(r/U)^2+2176a.$$

For each Boolean test on the joint view, I proved in [`Campaign.jointView`](lean/P9/Joint.lean) that the difference in probabilities between the cached experiment and the simulated stopped payment with independent uniform tree outputs is at most

$$B(B+h+1)/U+L.$$

I included the public digest lookup and used the concrete line node. I retained a valid payment trace, `Trial.Family`, the field enumeration, geometry, encoders and continuation as parameters. In this comparison the continuation can observe the tree outputs jointly with the stopped result. It cannot subsequently query the private cache.

### Which continuations I proved

I constructed [`wiring` and `session`](lean/P9/Session.lean) for the fixed inputs with every answer on the label side of the split and a constant observation on the other side. I proved `afterQueries` with cost $(B^2+B(h+q))/U$ for $q$ adaptive subsequent queries and a supplied public digest. In this comparison I expose the expander, tree and transcript answers, retain the transcript, leaf and parent requests, and hide the seed and salt requests. This is a comparison of oracle executions. A payment simulator still needs to reveal only the authorised publication data.

I proved [`incompatible`](lean/P9/Split.lean) for any circuit with this program and exactly the payment allocation `alloc`. For every fixed payment draw $z$, the type `Wiring c z` is empty. Indeed, the first master word belongs to $z$. Thus the retry key for attempt index 1 is fixed for all remaining labels. The requirement `Wiring.protects` applied to the two constant assignments 0 and 1 would equate the same field of that key to both values. This rules out a direct application of [`paymentContext`](lean/P8/Context.lean) with this split. It gives no distinguishing procedure against a payment.

In [`Campaign.Stopped.repeated`](lean/P9/Repeated.lean) I allowed the next history to depend on the stopped view. For a finite state space and a plan whose real and simulated transitions form the specified `Pair` at every state, the bound after $n$ calls is

$$Q=q+1369k+2^{28}(p_0+(n-1)),\qquad
\min\{1,n((2^{56}+2^{29}(Q+1))/U+L)\}.$$

Here $p_0$ denotes the last budget parameter of `reads`, subtraction is natural subtraction, and each supplied history has length at most $Q$. For $k=p_0=0$ and $q=2^{96}$ the [existing arithmetic calculation](lean/P8/Crossings.lean) places this expression below $2^{-128}$ at seven calls and above it at eight. With all three budgets zero the corresponding counts are 61,680 and 61,681. These comparisons concern an upper bound.

I have no simultaneous instantiation of `Campaign.many`. The state transition above omits the private cache. Further work needs a split or comparison in which the observer does not fix the master word used for the retry request, a transcript construction of `Trial.Family`, online generation of payloads and frames, and a continuation with the shared cache and the actual published paths. The two separate comparisons cannot be added to assert this result.

## Next proof obligations

I would first construct the ordered producer paths from a successful sequential verification, including cached requests and early stops, so that the byte bound applies to that execution. For publication the next independent check is a nonzero trace minor with its row and column indices and a factorisation checkable in small parts. For privacy the first change needed is to separate seed labels from the stopped observation and prove the sampling comparison for that split before composing another session.

## Compilation and audit

I used the Lean 4.32 project in `AspisFormal` with its existing dependencies and compiled one file at a time. The starting revision was `e257dd3675356ace37b9366a1a5ea01dc0609d81`. I verified the source hashes against `bf1e1e86335ed996e7cc8dde820a13c4cc9850a5`, which includes the [audit](lean/P9/Audit.lean). The experimental Rust overlay base remains `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

| Measured final successful invocations | Files | Sum of wall times | Largest reported RSS in bytes | Swaps | Exit status |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Pass 9 including audit](lean/P9-receipts.tsv) | 55 | 201.68 s | 3,098,591,232 | 0 | 0 |
| [Local imports](lean/P9-dependencies.tsv) | 174 | 705.47 s | 3,844,816,896 | 0 | 0 |

I used the maximum resident set size and swap count reported by Darwin `time -l` per command. The sums exclude intermediate edits and unsuccessful attempts. The largest readings were for `P9/Frames.lean` and `P6/Noise.lean` respectively. I did not build a package or replay a release manifest.

For a focused invocation, set `LEAN_ROOT` to the absolute location of `docs/v2-128/lean`, `CACHE` to the local compiled module directory and `MODULE` to the relative module stem, for example `P9/Audit`. With the imported objects present, I used the following command from `AspisFormal`.

```sh
export LEAN_PATH="$CACHE${LEAN_PATH:+:$LEAN_PATH}"
/usr/bin/time -l lake env lean -M6144 -j1 --root="$LEAN_ROOT" \
  -o "$CACHE/$MODULE.olean" "$LEAN_ROOT/$MODULE.lean"
```

For the 254 [printed declarations](lean/P9-statements.md), including the 232 theorems, I found 242 with `propext`, `Classical.choice` and `Quot.sound`, eight with `propext` and `Quot.sound`, three with `propext` alone and one with no axioms. The hypotheses above are theorem arguments. I recorded [SHA-256 digests](lean/P9.sha256) relative to `docs/v2-128`.
