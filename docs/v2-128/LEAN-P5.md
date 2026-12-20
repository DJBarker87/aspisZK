# Aspis V2 mathematical models, pass 5

**Target not yet established.** We seek more than 128 bits of classical security without grinding. After proof staging, verification and settlement, including the pool operations, must fit in one transaction using at most 1,300,000 CU. Here we work in the random-oracle and algebraic models. We have neither measured CU nor proved a correspondence with Rust.

For an observer making at most $2^{96}$ external reads, we proved a conditional statistical distance below $2^{-130.9998}$ for one proof. For the same model of an honest attempt we obtained a publication probability above $0.9387089$ under explicit sampling and minor conditions. In the soundness calculation we proved a bound on the cost of a single read and a reduction for an adaptive log of byte strings. The cost of summing over the log matters. At $2^{96}$ reads the resulting upper bound on the probability of a log with no clean completion is about $2^{-37.60}$. We cannot infer 128 bits of payment security from the privacy exponent or from the cost of one read.

## Privacy under adaptive queries (F8)

Let $U=2^{256}$, $p=2^{31}-1$, $f=p^5$, $a=\lceil U/f\rceil/U$ and $c=a/(1-pa)$. Write $h$ for the number of earlier queries, $q$ for the number after publication, $m$ for the number of scheduled slots and $n$ for the number of independent labels left after separating the algebraic draws. We include the ordinary public statement digest in the history and allow $h+q\le Q+1$.

We fix a background function and a strategy for the earlier queries. At each step we append the queried key and its value under that function to the history. We proved that a pair occurs in this history precisely when its key occurred and its answer equals the background value. We initialise the private cache at these keys. We may choose a different circuit and attempt law for each history, and mix the resulting inequalities under any common finite distribution. In particular, the real run computes the observation $z$ from the **answers returned by the cache**, including any hits. The simulator computes its observation using the public retry experiment and uses the same background and prior keys. The public rule for continuing from $z$ must be common to all witnesses.

In $H_0$ a slot either returns a fresh private word or queries a key computed from earlier answers. A repeated query takes the cached value and discards its unused word. In $H_1$ we offer independent words to every slot and abort if two queried keys coincide or a query meets the earlier history. We proved that the conflict predicates on the two answer arrays agree, even when later keys diverge after a repeat. If we apply the same abort distribution to $H_0$ on conflict, the two experiments agree pointwise. We use the public abort law indexed by the offered algebraic tape for this comparison. The original cached experiment has no such abort.

To erase private entries, we designate a recoverable label in each queried key. The rest of the key may depend on other hidden labels, and any number of sites may share a seed. For example, in a nine-slot circuit we sample a seed, hash twice along a discarded chain, derive two indexed salts from the seed, hash two possibly equal payloads with their salts, hash both hidden children and squeeze at the public parent. We proved the wiring conditions for this typed circuit with eight labels. Its distance bound is $(64+9(h+q))/U$.

In general, condition on the algebraic part of the uniform tape. We charge a coincidence of two labels, a guess by a prior query, or a guess of the hidden field of an erased key by an adaptive query. We generate the last query sequence using only retained entries, so the prediction is independent of the particular hidden coordinate that we charge. Off the union of these events the two walks agree at each step. We charge the union once for the entire comparison, including conflicts on programming the simulator. The cost is at most

$$
\frac{n^2+m(h+q)}{U},\qquad n\le m\le151520064=8(9\cdot2^{21}-3+2\cdot21345+2\cdot8250+2\cdot3072+245+64).
$$

For paired words we take the first integer below $U-(U\bmod f)$ and reduce it modulo $f$, returning a sampling failure if both draws fail. We proved that splitting the tape into 24,576 such pairs and eight independent attempt tapes gives the same law as successive sampling and retry, with all retry reasons in order. On uniformly sampled field rows we project the first $2378+280$ entries onto the balance kernel along a linear complement. We proved surjectivity and uniformity on that kernel and commuted the sampling with the stopping rule. This derives the uniform-row identity for the constructed continuation. In this model a missing reserved row can cause failure even when unused. A separate comparison with the private sampler must account for that convention.

Using the previous cap $B=2^{28}$, we proved the test advantage bound for every valid witness and every randomised Boolean test. The right hand side below includes the algebraic loss on publication without conditioning on a successful attempt.

$$
\begin{aligned}
\left|\Pr[T(H_0)=1]-\Pr[T(\mathrm{sim})=1]\right|
&\le \frac{B^2+2B(Q+1)}{U}
 +8\left(\frac3U+\frac{29595}{2^{496}}\right)\\
&\quad+8\cdot3072\left(\frac{U\bmod f}{U}\right)^2+8\cdot272a
 <2^{-130.9998}\quad(Q\le2^{96}).
\end{aligned}
$$

## Single-output oracle and registration (F5)

For any adaptive user we run $Q$ reads starting with an empty list. On a new byte string we use one independent 256-bit word and on a repeat we return the earlier answer. We proved equality of the law of **every event on this byte log** after the following change of variables. At each read we may exchange its offered word with a reserved coordinate chosen from earlier exposed words alone. This exchange preserves that prefix and is its own inverse. Composing the exchanges therefore preserves the uniform law. We also proved that a reservation is consumed at most once and comes from a strictly earlier group. The grouped tape consists of a digest and the product of all the stage draws per index, with independent padding. For the scan we keep the eleven high bits of each of the 64 words as padding, so eight whole digests remain observable.

We classify inputs by the initial domain and public length, the reseed prefix, the tree prefixes and the state, row, tag and length fields. We proved that serialising the parsed key recovers the entire input, including unrecognised strings. These are the lengths in bytes used in the model.

| Input | Length or rule |
|---|---|
| Initial commitment | Domain, zero byte, four-byte little-endian length, 2,037 public bytes and a 32-byte root |
| Semantic records | 39, 71, 59, 579 or 2,439 |
| Opening records | 1,838, 78, 278, 310, 2,598, 38 or 118 |
| Reseed and parent | 66, with distinct leading bytes 0x55 and 0x52 |
| Salted leaves | 546 for 0x71 and 194 for 0xf1 or 0x72, after the initial 0x10 tag |
| Squeezes and advances | 33 to 36 |

We follow state producers backwards from the requested squeeze. The initial root fixes the copy group before rows 0 to 3, and row 5 fixes the ten equality coordinates. We check the intervening empty records and advances. For the scan we follow at most seven preceding advances. At rows 27 and 30 a matching suffix can have two interpretations, so we use the producing row. When the graph is malformed or a reservation unavailable, we use an ordinary word. The change of variables is valid for every such routing decision. Its validity alone does not establish that every accepting byte trace uses the required reservations.

Write $L=659/(1000\cdot2^{133})$, $b=\max(1,(fa)^{58},((f-p)c)^3)$, and $J(Q)=(\binom Q2+Q(Q+1))/U$. Let $R$ be the sum of the stage charges from the registered game. We proved over the rationals

$$
 b-1<2^{-95},\qquad bL<R.
$$

We bounded the two powers by controlling the rounding errors before raising them to the 58th and third powers. For the lower bound on $R$ we used the falling factorials for $\binom{25487}{21}/\binom{2^{21}}{21}$ and the masked stage alone. We did not evaluate a large search space by kernel reduction.

For every geometry, packing of stage coins, prefix registration rule and byte strategy, assuming the stated list-decoding theorem over $G$, we proved

$$
\Pr[\text{no clean grouped lift of the byte trace}]\le QbL+J(Q).
$$

A lift supplies the word tape, the grouped answers and padding, the two log equations and the response equation at every read. For a squeeze the exposed word may be a coordinate of an earlier raw block. We do not identify it with the auxiliary digest on that squeeze's typed log entry. Cleanliness excludes hits on marked outputs and reference fields as well as the registered bad draws. We charge all reads, including verifier reads if present. We have not derived the sharper separation of attacker and submission costs in [the shared oracle calculation](PROOF128.md#a-shared-random-oracle).

For registration we proved that any logged predecessor whose digest a call references must belong to its earlier table on a clean log. With fuel 246 the backwards search therefore recovers any supplied linked path of length at most 245. At the first two commitments we complete each tree against the log before its own absorption. At the second fold we must read the folded root from the **current** key and use its preceding log. Later, at the query draw, we recover that root along the chain and take all 64 final coefficients from the current payload after byte 38. We reconstruct the ten masked rounds and six final rounds at their own prefixes, keeping only the relevant coordinate in each padded draw.

We proved restoration for submissions with the recorded absorptions, linked paths, sampled coordinates, root records, earlier draws and final coefficient decoding specified below. Their completed words and registration messages need no separate equality hypothesis. For a byte event $E$, if every lift with a clean reference graph takes $E$ to an authenticated, accepted submission of this kind with failed extraction, then $\Pr[E]\le QbL+J(Q)$ under the code, layout, algebra and list-decoding hypotheses. Proving this implication for the payment verifier remains a separate step. In particular we still need to derive the call records, sample equalities and decoded payloads from a single accepting byte transcript, including all permitted advances and repeats.

## Honest publication (F9)

The base field is $M=\mathbb F_p$, the quintic extension is $F$ and its quadratic extension is $G$. We used explicit matrix entries in these fields, parameterised by the evaluation points, query nodes and batching and folding coefficients. We used the coefficient permutation and the active masks when selecting free columns. We express the extension coordinates in the power bases.

| Map | Field | Rows × columns | Role of the required ranks |
|---|---|---:|---|
| Balanced trace | $M$ | 119 × 221 | 119 independent observations |
| Inactive helper | $G$ | 254 × 817 | Rank 209 inside the allowed space |
| Spare mask | $F$ | 416 × 744 | Rank 319 with terminal value zero |
| Two helpers and mask | $F$ | 600 × 3,072 | Rank tests on the whole, random and spare images |

These are definitions. We have not certified the column enumerations, the ranks of these matrices or their identification with the trial maps. The following probability calculation uses the minor hypotheses of [the algebraic model](lean/P4/Minors.lean).

We charge roots of nonzero specialised polynomials at each coordinate's conditional atom bound. For a polynomial of degree $d$ there are at most $d$ distinct roots. Summing the corresponding prediction costs requires no independence between different failures. For the four families we use the following parameters.

| Family | Coordinates | Sum of degrees at most | Prediction probability at most |
|---|---:|---:|---|
| Line nodes | 21 | 128,520 | $1/(2^{21}-20)$ |
| Trace | 65 | 15,870 | $(fa)^{10}(fc)^3/p$ |
| Helper | 18 | 47,770 | $c$ |
| Mask | 18 | 70,386 | $c$ |

On an independent digest tape, reducing any coordinate modulo $f$ has prediction probability at most $a$ given all the other coordinates. We proved this by counting residue preimages. For four distinct coordinates $r,s,t,w$ after reduction, either $r=0$ or singularity requires $w=st/r$. We proved that the total probability is at most $2a$ and constructed the coefficients representing any pair in the nonsingular case. The same residue estimate applies to $\eta$ when the other data omit its coordinate.

In the positive-degree coordinates of round $i$ the mask multiplier is $2^{9-i}$. We lift the 270 coordinates, correct the terminal value using a constant, and cancel the remaining observations with spare entries. We proved that a linear right inverse exists inside the opening kernel. If the helper perturbation is affine in $\eta$ and its slope and the opening maps depend only on the other words, we can choose a single $L$ for each setting of those words. The resulting semantic variation is $I+\eta L$ simultaneously for all passing draws in that setting.

Let $D$ denote the following upper bound on failure of the first guard, including the two sampler terms.

$$
\begin{aligned}
D={}&\frac{128520}{2^{21}-20}+\frac{15870}p(fa)^{10}(fc)^3
 +(47770+70386)c+2a\\
 &+3(pa)^{16}+3c+2^{-679}<\frac{612911}{10^7}.
\end{aligned}
$$

We proved $\Pr[\mathrm{publish\ at\ first\ guard}]>9387089/10^7$ and $\Pr[\mathrm{eight\ retries\ exhausted}]<1992/10^{13}$. Exhaustion requires eight retryable failures. A scan error can terminate earlier, so the eighth power does not bound all terminal errors. In decimal arithmetic $D\approx0.06129108606376772$ and $D^8\approx1.9914918624\cdot10^{-10}$. We obtained both decimals by evaluating the bound.

## Extraction (F6)

Given an executable predicate for good fibres, a scan, a basis evaluation table, the observed channels, a projection to base elements, the row permutation and a validity check, we select the first 256 good fibres and solve for $27\cdot4=108$ right-hand sides together. The augmented matrix has 256 rows and 364 columns. We proved that the first line code and distinct nodes give a trivial kernel by uniqueness of interpolation. The sample equations identify each recovered coefficient on a solution. After projection and permutation the output is valid and agrees with the supplied solution at every trace entry. On arbitrary input any returned witness passes the relation under the check agreement hypothesis.

We count one inversion, 364 scalings and 255 rows of multiply and subtract per successful pivot. We materialise the rows in arrays. The recursion charges at most

$$
256(1+364+255\cdot2\cdot364)=47{,}617{,}280
$$

field operations, including on early failure. Separately, for a clean log $l$ and a path of length $d$, we proved that direct log search agrees with completion by choice, including the fallback, with at most $(d+1)|l|$ digest comparisons. Neither count measures machine instructions or CU. We still need a complete executable composition and a cost bound for parsing, fibre selection, constructing the tables, pivot tests, conversion and the final AIR and copy checks.

## Hypotheses before and after

| Question | Previously supplied | Discharged in pass 5 | Retained or added |
|---|---|---|---|
| F8, shared cache | Independent labels with public suffix and value functions and a common abort | Cached replay, identical conflict predicates, adaptive erasure with hidden inputs, adaptive prior history and a nine-slot instance | A causal schedule, a bijection splitting its tape, separation under distinct labels, a recoverable label per key, matching initial view, provenance of retained entries and concealment of the designated field on erased entries. We need these for the full seed, tree, retry and transcript schedules. |
| F8, sampling | Uniform-row identity for an arbitrary continuation | Exact two-word sampling, stopping on eight tapes, uniform projection onto the balance kernel and the retry identity for this continuation | The residual law on the remaining words given the pairs and attempts must have average error at most $8(3/U+29595/2^{496})$. This includes base sampling, truncation, reserve conventions and encoding. The combined theorem also accepts the resulting marginal comparison directly. |
| F5, oracle | A typed grouped random oracle | Byte-log law, padding equivalence, causal grouped charging, exact density and existence of a clean lift outside the charged event | The lift-to-submission implication for actual accepting byte logs, the coin packing, canonical field and payload decoding, auxiliary discrepancy calculations, and the chosen scan and tree layout. |
| F5, restoration | A registration function and restoration for the chosen submissions | Construction by predecessor search, prefix registration and restoration for the specified recorded submissions | The log and path conditions in `Wire`, a valid row layout and the algebraic tables for the combined strategy. The general `payment` corollary uses `Decoded`. We proved `Wire` implies `Decoded`. |
| F9, privacy | Helper failure and fresh prediction bounds, a simultaneous pencil and directions | On uniform digest tapes we derived the residue and determinant bounds. We constructed simultaneous directions under the stated perturbation conditions. | Matching the designated words to the two multipliers and $\eta$, the terminal functional, its unit constant, vanishing on spares, balanced representable offsets and the affine helper identity with slope independent of $\eta$. |
| F9, publication | One supported ready tape, with a previous lower bound on the scale of $2^{-155}$ | Publication, support and eight-attempt exhaustion at the stated rates | Coordinate prediction and degree bounds for the polynomial families, the implications from avoiding their roots to the minor conditions, and bounds on circle and scan failures. We have yet to produce these certificates for the explicit matrices. |
| F6, extraction | Inverses and Merkle completion by choice | Executable dense solver, executable path search, agreement on solutions and counts for the two components | The code and row layout hypotheses, executable input operations agreeing with the mathematical data, a connection to the payment event and a total cost bound. |

For payment soundness we also retain the list-decoding assumption `BCH25_Theorem_4_6 G`, the concrete circle-code and AIR obligations, the reduction for Poseidon2 note commitments and the accounting of all shared reads across submissions. Neither the unconditional security target nor the one-transaction cost target follows from the present mathematical comparisons.

## Numerical checks and source record

The exact quantities above use rational arithmetic except for the statistical distance inequalities over the reals. We independently evaluated the rationals with [the existing calculation](lean/P4/bounds.py). The displayed logarithms are rounded estimates of $-\log_2$ of each quantity.

| Quantity | Rounded exponent |
|---|---:|
| $b-1$ | 95.142031047 |
| $bL$ | 133.601649630 |
| $R$ | 133.546340971 |
| $R(b-1)$ | 228.688372018 |
| $QbL+J(Q)$ at $Q=2^{64}$ | 69.601649630 |
| $QbL+J(Q)$ at $Q=2^{96}$ | 37.601649605 |
| $QbL+J(Q)$ at $Q=2^{120}$ | 13.240418027 |

The mathematical starting revision was `eab8f0c2dd32e8324a2f314e4a2b0ec67106ea74`. The V2 source overlay remains pinned to `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. The final Lean sources are at `dbda6d3600663d36bdbe16390b16b86964e26dd6`. The SHA-256 of [the source manifest](lean/P5.sha256) is `a04c4af7c6de8e56f5856ddc6d3fca2320d69edb08d1443d41bdd0c6d735d6b0`. We verified all entries against both the files and the input hashes in the compile records.

### Checks and measurement method

We ran the quintic certificate check, verified the pass 4 manifest, compiled the required local imports and checked each new file with Lean 4.32.0 using the prepared Mathlib cache. We did not run a package build or a release replay. For reproduction, run the following from `docs/v2-128`, with `FORMAL` set to the prepared AspisFormal project and `CACHE` an absolute path to the local object cache. Set `target` to the first column of a table below. Use the dependency table first and then the pass 5 table, in row order, one invocation per file.

```sh
python3 -B lean/Sound/quintic_certificate.py --check
shasum -a 256 -c lean/P4.sha256
shasum -a 256 -c lean/P5.sha256
python3 -B lean/P4/bounds.py
```

```sh
dir="$PWD/lean"
mkdir -p "$CACHE/$(dirname "$target")"
export LEAN_PATH="$CACHE:${LEAN_PATH:-}"
(
  cd "$FORMAL" || exit 1
  /usr/bin/time -l lake env lean -M6144 -j1 --root="$dir" \
    -o "$CACHE/$target.olean" "$dir/$target.lean"
)
```

We measured the final successful check of each file with the system time utility. The source column identifies the commit containing the exact file content. We report elapsed seconds, maximum resident set size in bytes and the swaps counter for each invocation. Wall times sum individual checks, excluding earlier edits and interruptions. Peak RSS is the maximum reported for a single invocation. These are local development measurements.

Two development invocations overlapped other checks. The first unsuccessful check of `Lazy` overlapped dependency preparation. We also started `Liveness` while `Screen` was compiling and stopped the premature invocation of `Liveness` (exit 143, 19.36 s, peak 668,631,040 bytes, zero swaps). We then checked the dependent file serially. The tables contain the successful checks of the final sources.

### Pass 5 receipts

All 31 files exited zero in a summed 287.23 seconds with peak RSS 3,032,743,936 bytes and zero swaps. We matched all 110 theorem names to the outputs of `#print axioms` and also checked the four matrix definitions and the tree wiring. The two checks in `Audit` cover `Exchange.changeTape` and `Eliminate.apply_action`. Of 115 outputs, 110 report `[propext, Classical.choice, Quot.sound]`. For `Eliminate.apply_action`, `Lazy.recorded`, `RO.comparisons` and `RO.cost` we obtained `[propext, Quot.sound]`, and for `Eliminate.operations` we obtained `[propext]`. We introduced no axioms, proof placeholders or native decision procedures.

| Target | Source | Exit | Wall (s) | Peak RSS (bytes) | Swaps | Axiom checks |
|---|---|---:|---:|---:|---:|---:|
| [P5/Exchange](lean/P5/Exchange.lean) | `d668d49e122` | 0 | 6.64 | 2,776,154,112 | 0 | 5 |
| [P5/Packing](lean/P5/Packing.lean) | `d668d49e122` | 0 | 3.12 | 2,774,597,632 | 0 | 2 |
| [P5/Eliminate](lean/P5/Eliminate.lean) | `f9f1b6f2d6b` | 0 | 2.32 | 1,643,380,736 | 0 | 7 |
| [P5/Audit](lean/P5/Audit.lean) | `dbda6d36006` | 0 | 2.96 | 2,704,932,864 | 0 | 2 |
| [P5/Numbers](lean/P5/Numbers.lean) | `12b2c1bdac5` | 0 | 2.96 | 2,789,244,928 | 0 | 7 |
| [P5/Rate](lean/P5/Rate.lean) | `0bfb211d28d` | 0 | 18.96 | 2,770,534,400 | 0 | 3 |
| [P5/Screen](lean/P5/Screen.lean) | `0bfb211d28d` | 0 | 99.81 | 2,221,883,392 | 0 | 3 |
| [P5/Liveness](lean/P5/Liveness.lean) | `0bfb211d28d` | 0 | 45.82 | 2,916,171,776 | 0 | 2 |
| [P5/Rows](lean/P5/Rows.lean) | `dbda6d36006` | 0 | 2.54 | 2,676,817,920 | 0 | 7 |
| [P5/Lazy](lean/P5/Lazy.lean) | `26decbfe96a` | 0 | 2.54 | 2,670,280,704 | 0 | 1 |
| [P5/Session](lean/P5/Session.lean) | `26decbfe96a` | 0 | 3.09 | 2,694,692,864 | 0 | 3 |
| [P5/Privacy](lean/P5/Privacy.lean) | `85f00a51df3` | 0 | 2.62 | 2,675,818,496 | 0 | 5 |
| [P5/Basis](lean/P5/Basis.lean) | `7c3ac453560` | 0 | 3.71 | 3,023,060,992 | 0 | 5 |
| [P5/Causal](lean/P5/Causal.lean) | `345b4ed9528` | 0 | 2.91 | 2,777,563,136 | 0 | 4 |
| [P5/Grammar](lean/P5/Grammar.lean) | `345b4ed9528` | 0 | 22.99 | 2,699,722,752 | 0 | 3 |
| [P5/Reserve](lean/P5/Reserve.lean) | `994a29dff91` | 0 | 2.31 | 2,776,203,264 | 0 | 5 |
| [P5/Transport](lean/P5/Transport.lean) | `345b4ed9528` | 0 | 2.63 | 2,779,496,448 | 0 | 3 |
| [P5/Predecessor](lean/P5/Predecessor.lean) | `bc0c23de382` | 0 | 2.31 | 2,777,300,992 | 0 | 3 |
| [P5/Book](lean/P5/Book.lean) | `42fe3ff2cd4` | 0 | 2.63 | 2,787,950,592 | 0 | 2 |
| [P5/Conflict](lean/P5/Conflict.lean) | `dbda6d36006` | 0 | 2.30 | 2,679,947,264 | 0 | 6 |
| [P5/Dense](lean/P5/Dense.lean) | `f9f1b6f2d6b` | 0 | 2.55 | 2,084,421,632 | 0 | 6 |
| [P5/Directions](lean/P5/Directions.lean) | `9635a03db70` | 0 | 8.14 | 2,680,471,552 | 0 | 3 |
| [P5/Extract](lean/P5/Extract.lean) | `f9f1b6f2d6b` | 0 | 2.54 | 2,041,085,952 | 0 | 5 |
| [P5/Joint](lean/P5/Joint.lean) | `73f20de0eff` | 0 | 2.86 | 3,032,743,936 | 0 | 2 |
| [P5/Lookup](lean/P5/Lookup.lean) | `23c571da9fe` | 0 | 1.89 | 1,802,387,456 | 0 | 5 |
| [P5/Matrices](lean/P5/Matrices.lean) | `0bfb211d28d` | 0 | 21.48 | 3,011,674,112 | 0 | 4 |
| [P5/RawRows](lean/P5/RawRows.lean) | `dbda6d36006` | 0 | 2.24 | 2,676,572,160 | 0 | 5 |
| [P5/Recovery](lean/P5/Recovery.lean) | `42fe3ff2cd4` | 0 | 2.43 | 2,784,460,800 | 0 | 2 |
| [P5/Reader](lean/P5/Reader.lean) | `42fe3ff2cd4` | 0 | 2.49 | 2,773,893,120 | 0 | 1 |
| [P5/Tree](lean/P5/Tree.lean) | `6025fe600e7` | 0 | 2.95 | 2,711,453,696 | 0 | 2 |
| [P5/Wire](lean/P5/Wire.lean) | `42fe3ff2cd4` | 0 | 2.49 | 2,781,986,816 | 0 | 2 |

<details>
<summary>Dependency receipts</summary>

All 56 imported local files exited zero in a summed 145.95 seconds with peak RSS 2,793,127,936 bytes and zero swaps. Of 211 axiom checks, 209 report `[propext, Classical.choice, Quot.sound]`. For `Sound.pair_count` we obtained `[propext]`, and for `Sound.Certificate.square` we obtained `[propext, Quot.sound]`.

| Target | Source | Exit | Wall (s) | Peak RSS (bytes) | Swaps | Axiom checks |
|---|---|---:|---:|---:|---:|---:|
| [Sound/Rounds](lean/Sound/Rounds.lean) | `eab8f0c2dd3` | 0 | 2.13 | 1,803,878,400 | 0 | 5 |
| [Sound/Query](lean/Sound/Query.lean) | `eab8f0c2dd3` | 0 | 1.92 | 1,797,701,632 | 0 | 5 |
| [Sound/Numbers](lean/Sound/Numbers.lean) | `eab8f0c2dd3` | 0 | 2.24 | 1,815,101,440 | 0 | 4 |
| [Sound/Charges](lean/Sound/Charges.lean) | `eab8f0c2dd3` | 0 | 2.26 | 1,826,144,256 | 0 | 5 |
| [Sound/Campaign](lean/Sound/Campaign.lean) | `eab8f0c2dd3` | 0 | 1.77 | 1,798,750,208 | 0 | 4 |
| [Sound/OOD](lean/Sound/OOD.lean) | `eab8f0c2dd3` | 0 | 2.23 | 1,813,512,192 | 0 | 4 |
| [Sound/Sampler](lean/Sound/Sampler.lean) | `eab8f0c2dd3` | 0 | 2.14 | 1,816,150,016 | 0 | 5 |
| [P4/Oracle](lean/P4/Oracle.lean) | `eab8f0c2dd3` | 0 | 2.19 | 1,820,655,616 | 0 | 6 |
| [Sound/Trials](lean/Sound/Trials.lean) | `eab8f0c2dd3` | 0 | 2.04 | 1,821,720,576 | 0 | 4 |
| [Sound/Proximity](lean/Sound/Proximity.lean) | `eab8f0c2dd3` | 0 | 1.90 | 1,799,553,024 | 0 | 2 |
| [Sound/Opening](lean/Sound/Opening.lean) | `eab8f0c2dd3` | 0 | 2.02 | 1,816,674,304 | 0 | 3 |
| [Sound/Transcript](lean/Sound/Transcript.lean) | `eab8f0c2dd3` | 0 | 1.85 | 1,808,138,240 | 0 | 2 |
| [P4/Draw](lean/P4/Draw.lean) | `eab8f0c2dd3` | 0 | 1.92 | 1,802,092,544 | 0 | 4 |
| [P4/Blocks](lean/P4/Blocks.lean) | `eab8f0c2dd3` | 0 | 2.21 | 1,826,816,000 | 0 | 3 |
| [P4/Scan](lean/P4/Scan.lean) | `eab8f0c2dd3` | 0 | 1.92 | 1,804,943,360 | 0 | 4 |
| [P4/Merkle](lean/P4/Merkle.lean) | `eab8f0c2dd3` | 0 | 1.90 | 1,801,650,176 | 0 | 7 |
| [Sound/Failure](lean/Sound/Failure.lean) | `eab8f0c2dd3` | 0 | 1.96 | 1,810,857,984 | 0 | 3 |
| [Sound/Johnson](lean/Sound/Johnson.lean) | `eab8f0c2dd3` | 0 | 1.85 | 1,786,658,816 | 0 | 3 |
| [Sound/ListCaps](lean/Sound/ListCaps.lean) | `eab8f0c2dd3` | 0 | 1.71 | 1,790,164,992 | 0 | 3 |
| [Sound/Decision](lean/Sound/Decision.lean) | `eab8f0c2dd3` | 0 | 2.20 | 1,831,649,280 | 0 | 3 |
| [Sound/Reconstruction](lean/Sound/Reconstruction.lean) | `eab8f0c2dd3` | 0 | 2.13 | 2,020,737,024 | 0 | 3 |
| [Sound/Support](lean/Sound/Support.lean) | `eab8f0c2dd3` | 0 | 2.22 | 2,031,714,304 | 0 | 3 |
| [Sound/QueryBinding](lean/Sound/QueryBinding.lean) | `eab8f0c2dd3` | 0 | 2.09 | 2,020,016,128 | 0 | 2 |
| [Sound/Product](lean/Sound/Product.lean) | `eab8f0c2dd3` | 0 | 2.12 | 2,020,835,328 | 0 | 1 |
| [Sound/Binding](lean/Sound/Binding.lean) | `eab8f0c2dd3` | 0 | 2.39 | 2,046,705,664 | 0 | 3 |
| [Sound/Semantic](lean/Sound/Semantic.lean) | `eab8f0c2dd3` | 0 | 2.16 | 2,026,012,672 | 0 | 2 |
| [Sound/Copy](lean/Sound/Copy.lean) | `eab8f0c2dd3` | 0 | 2.11 | 2,031,108,096 | 0 | 2 |
| [Sound/Core](lean/Sound/Core.lean) | `eab8f0c2dd3` | 0 | 2.04 | 2,017,361,920 | 0 | 4 |
| [Sound/Extraction](lean/Sound/Extraction.lean) | `eab8f0c2dd3` | 0 | 2.11 | 2,025,521,152 | 0 | 3 |
| [Sound/Count](lean/Sound/Count.lean) | `eab8f0c2dd3` | 0 | 2.04 | 2,008,449,024 | 0 | 3 |
| [Sound/Field](lean/Sound/Field.lean) | `eab8f0c2dd3` | 0 | 3.93 | 2,756,313,088 | 0 | 4 |
| [Sound/QuinticStep](lean/Sound/QuinticStep.lean) | `eab8f0c2dd3` | 0 | 2.62 | 2,776,449,024 | 0 | 2 |
| [Sound/Powers](lean/Sound/Powers.lean) | `eab8f0c2dd3` | 0 | 2.40 | 2,762,522,624 | 0 | 1 |
| [Sound/Quintic](lean/Sound/Quintic.lean) | `eab8f0c2dd3` | 0 | 2.48 | 2,758,393,856 | 0 | 2 |
| [Sound/Record](lean/Sound/Record.lean) | `eab8f0c2dd3` | 0 | 2.36 | 2,758,688,768 | 0 | 3 |
| [Sound/Guarantee](lean/Sound/Guarantee.lean) | `eab8f0c2dd3` | 0 | 2.39 | 2,761,048,064 | 0 | 3 |
| [Sound/Prefixes](lean/Sound/Prefixes.lean) | `eab8f0c2dd3` | 0 | 2.75 | 2,773,221,376 | 0 | 2 |
| [Sound/Registered](lean/Sound/Registered.lean) | `eab8f0c2dd3` | 0 | 2.69 | 2,766,766,080 | 0 | 3 |
| [P4/Exact](lean/P4/Exact.lean) | `eab8f0c2dd3` | 0 | 2.44 | 2,754,936,832 | 0 | 2 |
| [P4/Restoration](lean/P4/Restoration.lean) | `eab8f0c2dd3` | 0 | 2.50 | 2,772,189,184 | 0 | 3 |
| [P4/Paths](lean/P4/Paths.lean) | `eab8f0c2dd3` | 0 | 2.16 | 1,815,756,800 | 0 | 2 |
| [P4/Transform](lean/P4/Transform.lean) | `eab8f0c2dd3` | 0 | 2.87 | 2,779,234,304 | 0 | 6 |
| [P4/Schedule](lean/P4/Schedule.lean) | `eab8f0c2dd3` | 0 | 5.28 | 2,793,127,936 | 0 | 6 |
| [P4/Pencil](lean/P4/Pencil.lean) | `eab8f0c2dd3` | 0 | 2.03 | 2,035,335,168 | 0 | 1 |
| [ZK/Uniform](lean/ZK/Uniform.lean) | `eab8f0c2dd3` | 0 | 15.71 | 2,581,463,040 | 0 | 5 |
| [ZK/Ranks](lean/ZK/Ranks.lean) | `eab8f0c2dd3` | 0 | 2.87 | 2,601,566,208 | 0 | 9 |
| [ZK/Retry](lean/ZK/Retry.lean) | `eab8f0c2dd3` | 0 | 2.51 | 2,596,782,080 | 0 | 12 |
| [ZK/Sampler](lean/ZK/Sampler.lean) | `eab8f0c2dd3` | 0 | 2.41 | 2,601,271,296 | 0 | 6 |
| [ZK/Composition](lean/ZK/Composition.lean) | `eab8f0c2dd3` | 0 | 3.49 | 2,691,022,848 | 0 | 15 |
| [ZK/Model](lean/ZK/Model.lean) | `eab8f0c2dd3` | 0 | 2.42 | 2,668,986,368 | 0 | 3 |
| [ZK/Exceptional](lean/ZK/Exceptional.lean) | `eab8f0c2dd3` | 0 | 2.38 | 2,662,580,224 | 0 | 3 |
| [P4/Honest](lean/P4/Honest.lean) | `eab8f0c2dd3` | 0 | 2.73 | 2,693,775,360 | 0 | 2 |
| [P4/Minors](lean/P4/Minors.lean) | `eab8f0c2dd3` | 0 | 3.34 | 2,705,195,008 | 0 | 2 |
| [P4/Hybrid](lean/P4/Hybrid.lean) | `eab8f0c2dd3` | 0 | 2.24 | 2,663,006,208 | 0 | 1 |
| [P4/Erasure](lean/P4/Erasure.lean) | `eab8f0c2dd3` | 0 | 2.72 | 2,669,199,360 | 0 | 4 |
| [P4/Composition](lean/P4/Composition.lean) | `eab8f0c2dd3` | 0 | 2.46 | 2,674,409,472 | 0 | 4 |

</details>

## Full theorem statements

We reproduce the 110 theorem headers below, with their section variables, local notation and structure fields. Each block uses the definitions and imports of its linked source in the receipts. We omit proof bodies. The four observation matrices have explicit entries in [Matrices](lean/P5/Matrices.lean), and the exact byte prefixes, lengths and offsets appear in [Grammar](lean/P5/Grammar.lean).

<details>
<summary>Exchange</summary>

```lean
open scoped Classical
namespace V2.Sound.RO.Exchange
variable {Q : ℕ} {J X P : Type}
abbrev Words (n : ℕ) := Fin n → Digest
abbrev Supply (n : ℕ) (J : Type) := Words n × (J → Digest)
abbrev Route (n : ℕ) (J : Type) := (i : Fin n) → Words i.val → Option J
theorem earlier (i : Fin Q) (j : Option J) (w : Supply Q J) :
    past i (trade i j w).1 = past i w.1

theorem twice (i : Fin Q) (j : Option J) (w : Supply Q J) :
    trade i j (trade i j w) = w

variable (route : Route Q J)
theorem stable (w : Supply Q J) (i : Fin Q) (n : ℕ) (hn : n ≤ Q) (hi : i.val < n) :
    (shuffle route n w).1 i = answers route w i

theorem reveal (w : Supply Q J) (i : Fin Q)
    (unused : ∀ j : Fin Q, j < i → ∀ k, route i (past i (answers route w)) = some k →
      route j (past j (answers route w)) ≠ some k) :
    answers route w i =
      (route i (past i (answers route w))).elim (w.1 i) w.2

variable [Fintype J] [Fintype X] [Nonempty X]
theorem law (E : Words Q → Prop) :
    prob (event fun w => E (answers route w)) = prob (event E)

```

</details>

<details>
<summary>Packing</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
variable {Q : ℕ} {A B C : Type}
theorem low (v : Line₁ × Fin 2048) : (word v).val % 2^21 = (line v.1).val

abbrev Extra (i : Test) := Fin 64 → Fin (spare i)
variable (e : Fin orderF ≃ F)
abbrev Slot := Σ i, Fin (v2 e i).count × Fin (width i)
abbrev Pad := ∀ i, Fin (v2 e i).count → Extra i
abbrev Reservoir (Q : ℕ) := Fin Q × Slot e
abbrev Bytes := List UInt8
abbrev Trace := List (Bytes × Digest)
abbrev User := ℕ → Trace → Bytes
theorem changeTape {J T : Type} [Fintype J] [Fintype T]
    (user : User) (route : Route Q J) (f : T ≃ Supply Q J) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (byteRun user Q [] (answers route (f v))))

theorem bytes (user : User) (route : Route Q (Reservoir e Q)) (E : Trace → Prop) :
    prob (event fun w => E (byteRun user Q [] w)) =
      prob (event fun v => E (transcript e user route v))

```

</details>

<details>
<summary>Eliminate</summary>

```lean
namespace V2.Eliminate
open Finset
variable {I J K : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]
abbrev Row (I J K : Type) := I ⊕ J → K
abbrev System (I J K : Type) := I → Row I J K
omit [DecidableEq I] [Fintype J] in
theorem apply_action (v : I → K) (r : Row I J K) :
    action v r = ∑ j, v j * r (.inl j)

variable (A : System I J K) {i k : I} {todo : List I}
omit [Fintype I] [Fintype J] in
theorem preserve (nz : A k (.inl i) ≠ 0) (f : Row I J K →ₗ[K] K) :
    Zero (pivot A i k) f ↔ Zero A f

omit [Fintype I] [Fintype J] in
theorem reduce (red : Reduced A (i::todo)) (hk : k ∈ i::todo)
    (nz : A k (.inl i) ≠ 0) : Reduced (pivot A i k) todo

omit [Fintype J] in
theorem exists_pivot (reg : Regular A) (red : Reduced A (i::todo)) :
    ∃ k ∈ i::todo, A k (.inl i) ≠ 0

variable [DecidableEq K]
omit [Fintype J] in
theorem sweep_correct (reg : Regular A) (red : Reduced A todo) :
    ∃ B, sweep A todo = some B ∧ Reduced B [] ∧
      ∀ f : Row I J K →ₗ[K] K, Zero A f → Zero B f

omit [DecidableEq I] [Fintype I] in
theorem operations (width height : ℕ) (l : List I) :
    work width height l = l.length * (1 + width + (height-1)*(2*width))

omit [Fintype I] [Fintype J] in
theorem accounting (cache : System I J K → System I J K) (hc : ∀ M, cache M = M)
    (width height : ℕ) (l : List I) :
    (counted cache width height A l).1 = sweep A l ∧
    (counted cache width height A l).2 ≤ work width height l

omit [Fintype J] in
theorem solve (reg : Regular A) (all : ∀ i, i ∈ todo)
    (x : J → I → K) (eq : ∀ j i, action (x j) (A i) = A i (.inr j)) :
    ∃ B, sweep A todo = some B ∧ ∀ j i, B i (.inr j) = x j i

```

</details>

<details>
<summary>Numbers</summary>

```lean
namespace V2.Sound.RO
open Finset
theorem power_bound (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1

theorem inflate (y x : ℚ) (n : ℕ) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (up : y ≤ 1+x) (small : n*x < 1)
    (room : 1 < (1+1/(2:ℚ)^95)*(1-n*x)) : y^n < 1+1/(2:ℚ)^95

theorem rounding : atom * base^5 ≤ 1+1/2^101

theorem circle_rounding : accepted * base^5 ≤ 1+1/2^100

theorem factor_small : factor - 1 < 1/(2:ℚ)^95

theorem lower (k n q l : ℕ) (hk : l+q ≤ k+1) (hq : q ≤ n) :
    ((l : ℚ) / n)^q ≤ (k.choose q : ℚ) / n.choose q

theorem factor_read : factor * readLimit < R

```

</details>

<details>
<summary>Rate</summary>

```lean
namespace V2.Sound.RO.Rate
theorem density_bound : density ≤ 1+1/2^95

theorem upper : failure < 612911/10000000

theorem eight : (612911/10000000 : ℚ)^8 < 1992 / 10^13

```

</details>

<details>
<summary>Screen</summary>

```lean
namespace V2.ZK.Honest
open PMF Polynomial
open scoped Classical
variable {A K E : Type} [Fintype A] [Field K] (p : PMF A)
theorem subdivide {bad left right : A → Prop} {b c : ℝ}
    (cover : ∀ i, bad i → left i ∨ right i)
    (l : chance p left ≤ b) (r : chance p right ≤ c) : chance p bad ≤ b+c

structure Screen (p : PMF A) (K E : Type) [Field K] (n d : ℕ) (a : ℝ) where
  degree : Fin n → ℕ
  total : ∑ j, degree j ≤ d
  other : Fin n → A → E
  point : Fin n → A → K
  test : Fin n → E → Polynomial K
  small : ∀ j e, (test j e).natDegree ≤ degree j
  fresh : ∀ j (g : E → K), chance p (fun i => g (other j i) = point j i) ≤ a
variable {n d : ℕ} {a : ℝ}
theorem roots (s : Screen p K E n d a) (ha : 0 ≤ a) :
    chance p (Screen.fails p s) ≤ d*a

structure Helpers (p : PMF A) (K : Type) [Field K] (a : ℝ) where
  x : A → K
  y : A → K
  z : A → K
  w : A → K
  first : chance p (fun i => x i = 0) ≤ a
  last : ∀ g : K → K → K → K, chance p (fun i => w i = g (x i) (y i) (z i)) ≤ a
theorem determinant (g : Helpers p K a) :
    chance p (Helpers.singular p g) ≤ 2*a

```

</details>

<details>
<summary>Liveness</summary>

```lean
namespace V2.ZK.Honest
open PMF V2.Sound.RO
open scoped Classical
variable {A K L H E : Type} [Fintype A] [Field K] [Field L] [Field H]
  [Fintype K] [Algebra L H] [FiniteDimensional L H] {m : Finset L}
  (p : PMF A) (draw : A → Tape K L m)
local notation "a₀" => (V2.Sound.atom : ℝ)
local notation "c₀" => (V2.Sound.accepted : ℝ)
local notation "p₀" => (V2.Sound.base : ℝ)
local notation "b₀" => (Rate.density : ℝ)
structure Certificate (E H : Type) [Field H] [Algebra L H] where
  lines : Screen p K E 21 128520 (1/(2097152-20))
  trace : Screen p K E 65 15870 (b₀/p₀)
  helper : Screen p L E 18 47770 c₀
  mask : Screen p L E 18 70386 c₀
  vectors : Helpers p L a₀
  circle : chance p (fun i => (draw i).circle = none) ≤ (Rate.circle : ℝ)
  scan : chance p (fun i => (draw i).scan = none) ≤ (Rate.scan : ℝ)
  minors : ∀ i, (draw i).circle ≠ none → (draw i).scan ≠ none →
    ¬Screen.fails p lines i → ¬Screen.fails p trace i → ¬Screen.fails p helper i →
    ¬Screen.fails p mask i → ¬Helpers.singular p vectors i → Minors (draw i) H
variable (c : Certificate p draw E H)
include c in
theorem missing : chance p (missed draw) ≤ (Rate.failure : ℝ)

include c in
theorem publication :
    9387089/10000000 < chance p (fun i => guard draw i = .inr (some i)) ∧
    (∃ i ∈ p.support, (draw i).ready) ∧
    yes (retry p (guard draw) (fun _ t => PMF.pure t.isNone) 8 []) < 1992/10^13

```

</details>

<details>
<summary>Rows</summary>

```lean
namespace V2.ZK.Hybrid.Lazy
open PMF LinearMap
open scoped Classical ENNReal
variable {X Y Z W : Type}
theorem split [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (e : X ≃ Y × Z) (f : X → PMF W) :
    (uniformOfFintype X).bind f =
    (uniformOfFintype Y).bind fun y => (uniformOfFintype Z).bind fun z => f (e.symm (y,z))

variable {F M A R T : Type} [Field F] [Field M] [Fintype F] [Fintype M]
theorem rows_pi (n : ℕ) (k : List (Option F) → PMF W) (xs : List (Option F)) :
    rows ((uniformOfFintype F).map some) k n xs =
      (uniformOfFintype (V F n)).bind fun y => k (List.ofFn (some ∘ y) ++ xs)

theorem through_retry (u : PMF X) (p : PMF A) (g : A → R ⊕ T)
    (k : X → List R → Option T → PMF W) (n : ℕ) (rs : List R) :
    (u.bind fun x => retry p g (k x) n rs) =
      retry p g (fun l t => u.bind fun x => k x l t) n rs

variable (P : Public M F)
abbrev reserve := 8 * 3072
omit [Fintype F] in
theorem take_onto : Function.Surjective (takeCoins (F := F))

abbrev Balanced := P.O.balanced P.B
omit [Fintype M] in
theorem projected :
    (uniformOfFintype (V F reserve)).map (project P) = uniformOfFintype (Balanced P)

theorem fixed_law (D : Private P) (k : Decode M F W) :
    ((uniformOfFintype (V F reserve)).bind fun y => fixed P D k y) = realTape P D k

variable (pub : T → Public M F) (priv : ∀ i, Private (pub i))
  (encode : List R → T → Decode M F W) (error : List R → Bool → PMF W)
  (p : PMF A) (g : A → R ⊕ Option T)
theorem uniform (failure : PMF W) :
    rows ((uniformOfFintype F).map some) (supply pub priv encode error p g failure) reserve [] =
      retry p g (actual pub priv encode error) 8 []

```

</details>

<details>
<summary>Lazy</summary>

```lean
open scoped Classical
namespace V2.ZK.Hybrid.Lazy
open PMF
variable {U n m a q : ℕ} {K S V : Type}
structure History (K : Type) (U a : ℕ) where
  base : K → Fin U
  prior : Fin a → K
structure Program (K : Type) (U m : ℕ) where
  input : Fin m → Labels m U → Option K
  causal : ∀ i x y, (∀ j, j < i → x j = y j) → input i x = input i y
abbrev Cache (K : Type) (U : ℕ) := K → Option (Fin U)
variable (h : History K U a) (g : Program K U m)
theorem replay [NeZero U] (w : Labels m U) (ok : Fresh h g w) :
    (run h g w m).1 = w ∧
    (fun k => ((run h g w m).2 k).getD (h.base k)) = lookup h g w

```

</details>

<details>
<summary>Session</summary>

```lean
namespace V2.ZK.Hybrid.Lazy
open scoped Classical
open PMF
variable {U n m a q : ℕ} {K S V B Z : Type}
structure Session (K S V : Type) (U n q : ℕ) where
  hide : Fin n → Bool
  saved : Visible n U → Cache K U
  start : Visible n U → S
  ask : S → K
  update : S → Fin U → S
  finish : S → PMF V
  abort : PMF V
variable (h : History K U a) (g : Program K U m)
  (s : Session K S V U n q)
structure Circuit (K S V B Z : Type) (U n m q : ℕ) extends Program K U m where
  split : Labels m U ≃ B × Labels n U
  observe : B → Z
  publicView : Z → Session K S V U n q
  start : Labels m U → S
variable (c : Circuit K S V B Z U n m q) (b : B)
local notation "p" => c.toProgram
local notation "r" => c.publicView (c.observe b)
local notation "t" => fun x => c.split.symm (b,x)
structure Wiring : Type where
  pin : Fin m → Fin n
  field : Fin m → K → Fin U
  separate : ∀ x : Labels n U, Function.Injective x → ∀ i j k,
    c.input i (t x) = some k → c.input j (t x) = some k → i = j
  protects : ∀ x : Labels n U, ∀ i k, c.input i (t x) = some k → field i k = x (pin i)
  start : ∀ x, c.start (t x) = (r).start (visible r x)
  publicEntry : ∀ x, ∀ k y, (r).saved (visible r x) k = some y →
    ∃ i, c.input i (t x) = some k ∧ (t x) i = y
  hidden : ∀ x i k, c.input i (t x) = some k → (r).saved (visible r x) k = none →
    (r).hide (pin i)
variable [NeZero U]
abbrev Risk (n m a q : ℕ) := (Fin n × Fin n) ⊕ (Fin m × (Fin a ⊕ Fin q))
theorem rare (d : Wiring c b) (e : Risk n m a q) :
    avg (uniformOfFintype (Labels n U)) (fun x => if risk h c b d e x then 1 else 0)
      ≤ 1 / (U : ℝ)

theorem agreement (d : Wiring c b) (x : Labels n U) (clean : ∀ e, ¬risk h c b d e x) :
    execute h c (t x) = independent h c b x ∧
    independent h c b x = erased h r x ∧ erased h r x = programmed h r x

theorem compare (d : Wiring c b) :
    let ε := cost n m a q / (U : ℝ)
    Close (experiment fun x => execute h c (t x)) (experiment (independent h c b)) ε ∧
    Close (experiment fun x => execute h c (t x)) (experiment (erased h r)) ε ∧
    Close (experiment (erased h r)) (experiment (programmed h r)) ε

```

</details>

<details>
<summary>Privacy</summary>

```lean
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP
open scoped Classical
variable {U n m a q Q f : ℕ} [NeZero U] {K S View B Z : Type}
  [Fintype B] [Nonempty B] (h : History K U a)
theorem coupled (c : Circuit K S View B Z U n m q) (d : ∀ b, Wiring c b) :
    Close (experiment (execute h c))
      (((uniformOfFintype B).map c.observe).bind (applyPublic h c.publicView))
      (cost n m a q / (U : ℝ))

theorem post {x y : PMF Z} {ε : ℝ} (ok : Close x y ε) (k : Z → PMF View) :
    Close (x.bind k) (y.bind k) ε

theorem counts (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q + 1) :
    (cost n m a q : ℝ) + (↑(0 : ℕ) : ℝ) ≤ cap^2 + 2*cap*(Q+1)

variable {M F A E : Type} [Field M] [Field F] [Fintype M] [Fintype F] [Fintype A]
  {ex : Finset F} (draw : A → Honest.Tape M F ex) (air : Relation M F)
  (c : Computation draw air) (p : PMF A) (other : A → E) (eta : A → F) (fail : A → Prop)
  (encode : List Reason → A → Decode M F Z) (error : List Reason → Bool → PMF Z)
theorem privacy [NeZero f]
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) (hq : Q ≤ 2^96)
    (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
    (decode : Fin f ≃ F)
    (live : ∃ i ∈ p.support, (draw i).ready)
    (basis : avg p (fun i => if fail i then 1 else 0) ≤ 2 * atom U f)
    (fresh : ∀ g : E → F, avg p (fun i => if g (other i) = eta i then 1 else 0) ≤ atom U f)
    (L : ValidTrace air → V M 8250 → E → Module.End F (V F 270))
    (dirs : ∀ v x i, (draw i).ready → ¬fail i →
      Directions draw air c v i x (eta i) (L v x (other i)))
    (s : Z → Session K S View U n q)
    (prover : ValidTrace air → Circuit K S View B Z U n m q)
    (shared : ∀ v, (prover v).publicView = s)
    (d : ∀ v b, Wiring (prover v) b) (failure : PMF Z)
    (blocks : ∀ v, Close ((uniformOfFintype B).map (prover v).observe)
      (rows (twice decode U) (supply (publicData draw) (data draw air c v)
        encode error p (guard draw) failure) reserve []) (tail U))
    (v : ValidTrace air) (test : View → PMF Bool) :
    |yes ((experiment (execute h (prover v))).bind test) -
      yes ((simulator h draw p encode error s).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)

theorem histories {I : Type} [Fintype I] (law : PMF I) (real sim : I → PMF View)
    (test : View → PMF Bool)
    (bound : ∀ i, |yes ((real i).bind test) - yes ((sim i).bind test)| <
      (2 : ℝ) ^ (-130.9998 : ℝ)) :
    |yes ((law.bind real).bind test) - yes ((law.bind sim).bind test)| <
      (2 : ℝ) ^ (-130.9998 : ℝ)

```

</details>

<details>
<summary>Basis</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.ZK.Honest
open PMF V2.Sound.RO
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
theorem castAtom : (V2.Sound.atom : ℝ) = atom radix orderF

variable {n : ℕ} (e : Fin orderF ≃ F)
abbrev Draws (n : ℕ) := Fin n → Digest
theorem predict (i : Fin n) (g : Draws n → F)
    (blind : ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y) :
    chance (uniformOfFintype (Draws n)) (fun x => value e i x = g x) ≤
      (V2.Sound.atom : ℝ)

theorem fresh (i : Fin n) (g : ({j : Fin n // j ≠ i} → Digest) → F) :
    chance (uniformOfFintype (Draws n)) (fun x => g (other i x) = value e i x) ≤
      atom radix orderF

variable (j : Fin 4 ↪ Fin n)
theorem basis :
    chance (uniformOfFintype (Draws n)) (Helpers.singular _ (pairDraws e j)) ≤
      2 * atom radix orderF

theorem represent (x : Draws n) (ok : ¬Helpers.singular _ (pairDraws e j) x)
    (a b : F) : ∃ u v : F, u * value e (j 0) x + v * value e (j 2) x = a ∧
      u * value e (j 1) x + v * value e (j 3) x = b

```

</details>

<details>
<summary>Causal</summary>

```lean
open Finset
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
variable {P X : Type} {Q : ℕ}
abbrev Tape (X : Type) (Q : ℕ) := Fin Q → Answer X
variable (f : Tape X Q → Fin Q → Key P)
theorem prior (ok : Causal f) (w v : Tape X Q) (t : ℕ)
    (same : ∀ j : Fin Q, j.val < t → w j = v j) : logAt f w t = logAt f v t

theorem size (w : Tape X Q) (t : ℕ) : (logAt f w t).length ≤ t

theorem first (w : Tape X Q) (i : Fin Q) (newKey : ∀ j, j < i → f w j ≠ f w i) :
    At (logAt f w Q) (logAt f w i.val) (f w i) (w i)

variable [Fintype X] [Nonempty X] (bad : Fault P X)
theorem bound {ε : ℚ} (law : ∀ l k, prob (event (bad l k)) ≤ ε) (ok : Causal f) :
    prob (event fun w => ¬Clean bad (logAt f w Q)) ≤ Q*ε + J Q

```

</details>

<details>
<summary>Grammar</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
theorem roundtrip (x : Bytes) : serial (parse x) = x

theorem distinct : Function.Injective parse

theorem separated (l r : Digest) (s : Bytes) : branch l r ≠ reseed ++ s

```

</details>

<details>
<summary>Reserve</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
variable {Q : ℕ} (e : Fin orderF ≃ F) (u : User)
variable {J : Type}
theorem origin (g : Route Q J) (i : Fin Q) (w : Words i.val) {k : J}
    (he : once g i w = some k) : g i w = some k

theorem unused (g : Route Q J) (w : Words Q) (i j : Fin Q) (lt : j < i) (k : J)
    (hi : once g i (past i w) = some k) : once g j (past j w) ≠ some k

theorem previous {i : Fin Q} {w : Words i.val} {j : Reservoir e Q}
    (hj : once (proposed e u) i w = some j) : j.1 < i

abbrev Group (Q : ℕ) := Tape (Raw (v2 e)) Q
abbrev Noise (Q : ℕ) := Fin Q → Pad e
theorem response (d : Noise e Q) (w : Group e Q) (i : Fin Q) :
    exposed e u d w i = (once (proposed e u) i (past i (exposed e u d w))).elim
      (w i).1 (fun j => bundle e ((w j.1).2,d j.1) j.2)

theorem causal (d : Noise e Q) : Causal (reads e u d)

```

</details>

<details>
<summary>Transport</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
open IOP
variable {Q : ℕ} (e : Fin orderF ≃ F) (u : User)
local notation "X" => Raw (v2 e)
structure Lift (Q : ℕ) (trace : Exchange.Trace) (l : Log Bytes X) where
  offers : Words Q
  calls : Group e Q
  noise : Noise e Q
  byteLog : byteRun u Q [] offers = trace
  groupedLog : logAt (fun _ i => parse (request u i (past i offers))) calls Q = l
  link : ∀ i, offers i = (once (proposed e u) i (past i offers)).elim
    (calls i).1 (fun j => bundle e ((calls j.1).2,noise j.1) j.2)
theorem realisation (d : Noise e Q) (w : Group e Q) :
    Nonempty (Lift e u Q (transcript e u (once (proposed e u)) (w,d)) (liftLog e u d w))

variable (D : Geometry M F G)
local notation "S" => Game D Record.excluded
theorem reduction (decode : Packing (v2 e) S) (book : Book S Bytes X)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => uncovered e u D decode book Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q

theorem transportWin (decode : Packing (v2 e) S) (book : Book S Bytes X)
    (layout : Layout M F G Bytes) (order : Scan)
    (submit : Log Bytes X → Submission D Bytes X → Prop)
    (C : Codes D) (restore : Restoration D layout submit (grouped (v2 e) S decode) book C)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) (E : Exchange.Trace → Prop)
    (transfer : ∀ t l, Lift e u Q t l → Clean (fun _ _ _ => False) l →
      E t → win D layout order submit l) :
    prob (event fun y => E (byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q

```

</details>

<details>
<summary>Predecessor</summary>

```lean
open scoped Classical
namespace V2.Sound.RO.Exchange
variable {X : Type}
structure Cell (X : Type) where
  pre : Log Bytes X
  key : Key Bytes
  answer : Answer X
variable {l pre : Log Bytes X} {k : Key Bytes} {a : Answer X} {bad : Fault Bytes X}
theorem found (ok : Clean bad l) (h : At l pre k a) :
    find a.1 l = some ⟨pre,k,a⟩

theorem beforeCall (ok : Clean bad l) (h : At l pre k a)
    {c : Cell X} (hc : At l c.pre c.key c.answer) (ref : c.answer.1 ∈ refs k) :
    At pre c.pre c.key c.answer

inductive Linked (log : Log Bytes X) : Key Bytes → List (Cell X) → Prop
  | start {k : Key Bytes} : previousState k = none → Linked log k []
  | step {k : Key Bytes} {c : Cell X} {cs : List (Cell X)} : previousState k = some c.answer.1 → c.answer.1 ∈ refs k →
      At log c.pre c.key c.answer → Linked log c.key cs → Linked log k (c::cs)
theorem parseChain (ok : Clean bad l) (h : At l pre k a)
    {cs : List (Cell X)} (path : Linked l k cs) (n : ℕ) (enough : cs.length < n) :
    ancestors n pre k = cs

```

</details>

<details>
<summary>Book</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
open IOP
variable {X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
theorem playback (T : Messages M F G) (w : Coins D m) :
    IOP.run D m (constant D T) w = T

structure Snapshot where
  T : Messages M F G
  w : Coins D m
  auxiliary : ∀ i, (S i).message
variable (C : Codes D)
theorem freeze (z : Snapshot D) (T : Messages M F G) (w : Coins D m)
    (p : Strategy S) (i : Test) (hi : Inputs D z T w i)
    (hp : play S p i w = z.auxiliary i) :
    frozenMessage D C z i = play S (register D m C (constant D T) p) i w

abbrev Reader (X : Type) := Log Bytes X → List (Cell X) → Key Bytes → Snapshot D
```

</details>

<details>
<summary>Conflict</summary>

```lean
namespace V2.ZK.Hybrid.Lazy
open scoped Classical
open PMF
variable {U m n q a : ℕ} [NeZero U] {K S V B Z : Type}
  (h : History K U a) (g : Program K U m) (w : Labels m U)
theorem stable (i : Fin m) (t : ℕ) (lo : i.val < t) (hi : t ≤ m) :
    (run h g w t).1 i = (run h g w (i.val+1)).1 i

theorem actualInput (i : Fin m) :
    g.input i (run h g w i.val).1 = g.input i (run h g w m).1

theorem untouched (k : K) (t : ℕ) (hi : t ≤ m)
    (free : ∀ i : Fin m, i.val < t → g.input i (run h g w m).1 ≠ some k) :
    (run h g w t).2 k = initial h k

theorem sameGuard : Fresh h g (run h g w m).1 ↔ Fresh h g w

variable (c : Circuit K S V B Z U n m q)
theorem shared (b : B) (d : Wiring c b) (x : Labels n U) :
    aborting h (c.split.symm (b,x)) c = independent h c b x

omit [NeZero U] in
theorem recorded (base : K → Fin U) (ask : ℕ → List (K × Fin U) → K)
    (k : K) (y : Fin U) (a : ℕ) :
    (k,y) ∈ preprocess base ask a ↔
      y = base k ∧ ∃ j, (history base ask a).prior j = k

```

</details>

<details>
<summary>Dense</summary>

```lean
namespace V2.Dense
open Sound Sound.IOP Eliminate
abbrev Channel := Fin 27 × Lane
abbrev Aug (K : Type) := System Mid Channel K
variable {B K α : Type}
theorem stored (M : Aug K) : storeRows M = M

theorem complete (i : Mid) : i ∈ order

variable [Field K] [DecidableEq K]
theorem cost (M : Aug K) : (calculate M).2 ≤ 47617280

theorem result (M : Aug K) (reg : Regular M) (x : Channel → Mid → K)
    (eq : ∀ j i, action (x j) (M i) = M i (.inr j)) :
    ∃ N, (calculate M).1 = some N ∧ ∀ j i, N i (.inr j) = x j i

theorem range (l : List Line₁) (h : l.length = 256) (i : Line₁) :
    (∃ k, indices l h k = i) ↔ i ∈ l

structure Data (B K : Type) where
  good : Line₁ → Bool
  left : Line₁ → Mid → K
  right : Line₁ → Channel → K
  down : K → B
  move : Sound.IOP.Row → Sound.IOP.Row
  check : Witness B → Bool
theorem run_cost (d : Data B K) (scan : Scan) : (run d scan).2 ≤ 47617280

```

</details>

<details>
<summary>Directions</summary>

```lean
namespace V2.ZK.Honest
open LinearMap Module V2.Sound.IOP
open scoped Classical
variable {K : Type} [Field K]
theorem positive_onto (two : (2 : K) ≠ 0) :
    Function.Surjective (positive (K := K))

variable (O : Blocks K) (B : V K 600 →ₗ[K] V K 3) (T : V K 600 →ₗ[K] K)
theorem variation (two : (2 : K) ≠ 0) (pass : O.Pass)
    (vanish : range O.spare ≤ ker T)
    (constant : ∃ z, positive z = 0 ∧ T (O.selected z) = 1) :
    ∃ D : V K 270 →ₗ[K] O.balanced B, (∀ u, O.openings B (D u) = 0) ∧
      (maskPart O B).comp D = LinearMap.id

variable {M A : Type} [Field M] {m : Finset K} (draw : A → Tape M K m)
  (air : Relation M K) (c : Computation draw air) (w : ValidTrace air)
  (i : A) (x : V M 8250)
theorem directions (two : (2 : K) ≠ 0) (pass : (draw i).joint.Pass)
    (vanish : range (draw i).joint.spare ≤ ker T)
    (constant : ∃ z, positive z = 0 ∧ T ((draw i).joint.selected z) = 1)
    (rep : c.batch w i x ∈ range (draw i).joint.whole)
    (bal : (draw i).balance (c.batch w i x) = 0)
    (V₁ : (draw i).joint.balanced (draw i).balance →ₗ[K] V K 270) :
    ∃ L, ∀ η : K, c.linear w i x = maskPart (draw i).joint (draw i).balance + η • V₁ →
      Directions draw air c w i x η L

```

</details>

<details>
<summary>Extract</summary>

```lean
open Polynomial Finset
namespace V2.Dense
open Sound Sound.IOP Eliminate
variable {B E K : Type} [Field B] [Field E] [Field K]
  (D : Geometry B E K) (A : Air E K) (m : Finset E) [Nonempty (Outside m)]
  [Fintype E] [Fintype K] (T : Messages B E K) (w : Coins D m)
  (perm : Sound.IOP.Row ≃ Sound.IOP.Row) (R : Relation B E) (d : Data B K)
  [DecidableEq K]
structure Agreement : Prop where
  good : ∀ i, d.good i = true ↔ i ∈ support D m T w
  left : ∀ i j, d.left i j = (D.line.poly (Pi.single j 1)).eval (D.nodes.y i)
  right : ∀ i j, d.right i j = observation D T j.1 j.2 i
  down : ∀ a, d.down (D.e (D.b a)) = a
  move : ∀ i, d.move i = perm i
  check : ∀ a, d.check a = true ↔ Valid R a
variable {D m T w perm R d}
omit [DecidableEq K] in
theorem dot (h : Agreement D m T w perm R d) (idx : Mid → Line₁)
    (u : Mid → K) (r : Mid) :
    action u (system d idx r) = (D.line.poly u).eval (D.nodes.y (idx r))

omit [DecidableEq K] in
theorem regular (h : Agreement D m T w perm R d) (C : Codes D)
    (idx : Mid → Line₁) {S : Finset Line₁}
    (all : ∀ i ∈ S, ∃ k, idx k = i) (size : S.card = 256) :
    Regular (system d idx)

omit [DecidableEq K] in
theorem equations (h : Agreement D m T w perm R d) (C : Codes D) {v}
    (s : Solution D A m T w v) (idx : Mid → Line₁)
    (sub : ∀ r, idx r ∈ support D m T w) (j : Channel) (r : Mid) :
    action (fun i => D.e (trace D v j.1 (i,j.2))) (system d idx r) =
      system d idx r (.inr j)

theorem checked (h : Agreement D m T w perm R d) (scan : Scan) {a}
    (e : (run d scan).1 = some a) : Valid R a

theorem extract_solution (h : Agreement D m T w perm R d) (C : Codes D)
    (air : RowLayout D A perm R) (scan : Scan) {v} (s : Solution D A m T w v) :
    ∃ a, (run d scan).1 = some a ∧ Valid R a ∧
      ∀ j i, D.b (a j i) = trace D v j (perm i)

```

</details>

<details>
<summary>Joint</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP V2.Sound.RO LinearMap
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
variable {t : ℕ} (e : Fin orderF ≃ F) (k : Fin t) (j : Fin 4 ↪ Fin t)
variable (setup : ({i : Fin t // i ≠ k} → Digest) → Honest.Tape M F V2.Sound.Record.excluded)
variable (air : V2.Sound.IOP.Relation M F)
variable (c : Honest.Computation (setup ∘ Honest.other k) air)
structure Perturbation where
  two : (2 : F) ≠ 0
  terminal : ({i : Fin t // i ≠ k} → Digest) → V F 600 →ₗ[F] F
  vanish : ∀ r, (setup r).ready → range (setup r).joint.spare ≤ ker (terminal r)
  unit : ∀ r, (setup r).ready →
    ∃ z : V F 280, positive z = 0 ∧ terminal r ((setup r).joint.selected z) = 1
  slope : ValidTrace air → V M 8250 → ∀ r : ({i : Fin t // i ≠ k} → Digest),
    (setup r).joint.balanced (setup r).balance →ₗ[F] V F 270
  offset : ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
    c.batch v i x ∈ range (setup (other k i)).joint.whole ∧ (setup (other k i)).balance (c.batch v i x) = 0
  affine : ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
    c.linear v i x = maskPart (setup (other k i)).joint (setup (other k i)).balance +
      value e k i • slope v x (other k i)
theorem simultaneous (d : Perturbation e k j setup air c) :
    ∃ L : ValidTrace air → V M 8250 → ({i : Fin t // i ≠ k} → Digest) → Module.End F (V F 270),
    ∀ v x i, (setup (other k i)).ready → ¬(Helpers.singular (uniformOfFintype (Draws t)) (pairDraws e j)) i →
      Directions (setup ∘ Honest.other k) air c v i x (value e k i) (L v x (other k i))

variable {m n a q Q : ℕ} {B K S Z View E : Type} [Fintype B] [Nonempty B]
  (h : History K radix a)
  (encode : List Reason → (Draws t) → Decode M F Z) (error : List Reason → Bool → PMF Z)
theorem joint (cert : Certificate (uniformOfFintype (Draws t)) (setup ∘ Honest.other k) E G)
    (pert : Perturbation e k j setup air c)
    (hq : Q ≤ 2^96) (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
    (s : Z → Session K S View radix n q)
    (prover : ValidTrace air → Circuit K S View B Z radix n m q)
    (shared : ∀ v, (prover v).publicView = s)
    (d : ∀ v b, Wiring (prover v) b) (failure : PMF Z)
    (blocks : ∀ v, Close ((uniformOfFintype B).map (prover v).observe)
      (rows (twice e radix) (supply (publicData (setup ∘ Honest.other k)) (data (setup ∘ Honest.other k) air c v)
        encode error (uniformOfFintype (Draws t)) (guard (setup ∘ Honest.other k)) failure) reserve []) (tail radix))
    (v : ValidTrace air) (test : View → PMF Bool) :
    9387089/10000000 < chance (uniformOfFintype (Draws t)) (fun i => guard (setup ∘ Honest.other k) i = .inr (some i)) ∧
    yes (retry (uniformOfFintype (Draws t)) (guard (setup ∘ Honest.other k)) (fun _ t => PMF.pure t.isNone) 8 []) < 1992/10^13 ∧
    |yes ((experiment (execute h (prover v))).bind test) -
      yes ((simulator h (setup ∘ Honest.other k) (uniformOfFintype (Draws t)) encode error s).bind test)| < (2 : ℝ) ^ (-130.9998 : ℝ)

```

</details>

<details>
<summary>Lookup</summary>

```lean
namespace V2.Sound.RO
variable {P X : Type}
theorem comparisons (d : Digest) (l : Log P X) : (seek d l).2 ≤ l.length

theorem seek_spec {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (k : Key P) :
    (seek d l).1 = some k ↔ ∃ x, (k,d,x) ∈ l

theorem cost (l : Log P X) (d : Digest) (bs : List Bool) :
    (descend l d bs).2 ≤ (bs.length+1)*l.length

theorem equivalent {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (bs : List Bool) (v : P) :
    (descend l d bs).1 = some v ↔ Opens l d bs v

theorem lookup {bad : Fault P X} {l : Log P X} (ok : Clean bad l)
    (d : Digest) (bs : List Bool) (zero : P) :
    (descend l d bs).1.getD zero = read l d bs zero

```

</details>

<details>
<summary>RawRows</summary>

```lean
open scoped Classical
namespace V2.ZK.Hybrid.Lazy
open PMF
variable {F M A R T W B X : Type} [Field M] [Fintype M]
  [Fintype A] [Nonempty A] {f U : ℕ} [NeZero U] [NeZero f] (e : Fin f ≃ F)
abbrev Pairs (U n : ℕ) := Fin n → Fin U × Fin U
theorem pairLaw (k : Option F → PMF W) :
    (twice e U).bind k =
      (uniformOfFintype (Fin U × Fin U)).bind (fun x => k (samplePair e x))

theorem pairRows (k : List (Option F) → PMF W) (n : ℕ) (xs : List (Option F)) :
    rows (twice e U) k n xs = (uniformOfFintype (Pairs U n)).bind fun y =>
      k (List.ofFn (samplePair e ∘ y) ++ xs)

variable (g : A → R ⊕ Option T)
theorem attempts (finish : List R → Option (Option T) → PMF W)
    (n : ℕ) (rs : List R) :
    retry (uniformOfFintype A) g finish n rs =
      (uniformOfFintype (Fin n → A)).bind (fun x => stop g finish n x rs)

variable [Field F] [Fintype F] (pub : T → Public M F) (priv : ∀ i, Private (pub i))
  (encode : List R → T → Decode M F W) (error : List R → Bool → PMF W) (failure : PMF W)
abbrev Bulk (U : ℕ) (A : Type) := Pairs U reserve × (Fin 8 → A)
theorem bulkLaw :
    rows (twice e U)
      (supply pub priv encode error (uniformOfFintype A) g failure) reserve [] =
      (uniformOfFintype (Bulk U A)).bind (remaining e g pub priv encode error failure)

theorem blocks [Fintype B] [Nonempty B] [Fintype X] [Nonempty X]
    (obs : B → W) (decomp : B ≃ Bulk U A × X) (loss : Bulk U A → ℝ)
    (small : avg (uniformOfFintype (Bulk U A)) loss ≤ tail U)
    (base : ∀ b, Close ((uniformOfFintype X).map fun x => obs (decomp.symm (b,x)))
      (remaining e g pub priv encode error failure b) (loss b)) :
    Close ((uniformOfFintype B).map obs)
      (rows (twice e U)
        (supply pub priv encode error (uniformOfFintype A) g failure) reserve []) (tail U)

```

</details>

<details>
<summary>Recovery</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
open IOP
variable {X : Type} (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "S" => Game D m
structure Absorption (X : Type) where
  pre : Log Bytes X
  path : List (Cell X)
  bytes : Bytes
  prev : Digest
  root : Digest
  answer : Answer X
abbrev PathData (X : Type) := Test → ℕ → Absorption X
variable (pick : Sampler (Game D Record.excluded) X) (reader : Reader D X) (calls : PathData X)
variable (l : Log Bytes X) (T : Messages M F G) (w : Coins D Record.excluded)
structure Decoded (pick : Sampler S X) (reader : Reader D X) (calls : PathData X)
    (l : Log Bytes X) (T : Messages M F G) (w : Coins D m) : Prop where
  block : ∀ i : Test, i ≠ .masked → i ≠ .finalRounds →
    Present l (calls i 0) i 0 ∧ pick i (calls i 0).answer.2 = some (w i) ∧
      Inputs D (snap D reader calls i 0) T w i
  semantic : ∀ j : Fin 10, Present l (calls .masked j.val) .masked j.val ∧
    ∃ y : Fin 10 → F, pick .masked (calls .masked j.val).answer.2 = some y ∧
      y j = (w .masked : Fin 10 → F) j
  last : ∀ j : Fin 6, Present l (calls .finalRounds j.val) .finalRounds j.val ∧
    ∃ y : Fin 6 → F, pick .finalRounds (calls .finalRounds j.val).answer.2 = some y ∧
      y j = (w .finalRounds : Fin 6 → F) j
variable (C : Codes D)
theorem reconstruct (ok : Clean (fun _ _ _ => False) l)
    (h : Decoded D pick reader calls l T w) :
    Restored D m pick (book D C reader) l w
      (register D m C (constant D T) (combine D reader calls))

variable (layout : Layout M F G Bytes)
theorem restoration (valid : Log Bytes X → Submission D Bytes X → Prop)
    (algebra : ∀ log u b, valid log u → Paths D m u.w layout u.roots u.leaves log →
      Clean (fun _ _ _ => False) log → Decoded D pick reader b log (completed D layout u) u.w →
      RowLayout D u.A u.perm u.air ∧ ∃ bits perm, Tables D u.A m (completed D layout u) u.w
        (combine D reader b) bits perm) :
    Restoration D layout (parsed D pick reader layout valid) pick (book D C reader) C

```

</details>

<details>
<summary>Reader</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
open IOP
variable {X : Type}
variable (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (layout : Layout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)
abbrev Auxiliary (X : Type) := Log Bytes X → List (Cell X) → Key Bytes → ∀ i, (S i).message
variable (e : Fin orderF ≃ F)
local notation "R₀" => Raw (v2 e)
theorem payment (user : User) (order : Scan)
    (packing : Packing (v2 e) S) (decode : Bytes → Tail → G) (aux : Auxiliary D R₀)
    (C : Codes D) (bch : BCH25_Theorem_4_6 G) (Q : ℕ)
    (valid : Log Bytes R₀ → Submission D Bytes R₀ → Prop) (E : Exchange.Trace → Prop)
    (algebra : ∀ log u b, valid log u →
      Paths D Record.excluded u.w layout u.roots u.leaves log →
      Clean (fun _ _ _ => False) log →
      let sample := grouped (v2 e) S packing
      let reader := readPrefix D layout sample decode aux
      Decoded D sample reader b log (completed D layout u) u.w →
      RowLayout D u.A u.perm u.air ∧ ∃ bits perm,
        Tables D u.A Record.excluded (completed D layout u) u.w (combine D reader b) bits perm)
    (transfer : ∀ t l, Lift e user Q t l → Clean (fun _ _ _ => False) l → E t →
      let sample := grouped (v2 e) S packing
      let reader := readPrefix D layout sample decode aux
      win D layout order (parsed D sample reader layout valid) l) :
    prob (event fun y => E (byteRun user Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R

```

</details>

<details>
<summary>Tree</summary>

```lean
namespace V2.ZK.Hybrid.Lazy.Tree
open scoped Classical
open PMF
inductive Tag (U : ℕ)
  | retry | state | salt (i : Bool) | leaf (payload : List UInt8) | parent (right : Fin U)
  | squeeze
abbrev Input (U : ℕ) := Fin U × Tag U
abbrev State (U : ℕ) := List (Fin U)
variable {U q a : ℕ} [NeZero U] (data : Bool → List UInt8)
  (ask : State U → Input U)
theorem tree (q : ℕ) (h : History (Input U) U a) :
    Close (experiment (execute h (circuit data ask q)))
      ((uniformOfFintype (Fin U)).bind (applyPublic h (circuit data ask q).publicView))
      (cost 8 9 a q / (U : ℝ))

```

</details>

<details>
<summary>Wire</summary>

```lean
open scoped Classical V2.Sound.Concrete
namespace V2.Sound.RO.Exchange
open IOP
variable {X : Type} (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (layout : Layout M F G Bytes) (pick : Sampler (Game D Record.excluded) X)
  (decode : Bytes → Tail → G) (aux : Auxiliary D X)
  (l : Log Bytes X) (u : Submission D Bytes X) (b : PathData X)
structure Wire : Prop where
  single : ∀ i, i ≠ .masked → i ≠ .finalRounds →
    Present l (b i 0) i 0 ∧ pick i (b i 0).answer.2 = some (u.w i)
  semantic : ∀ j : Fin 10, Present l (b .masked j.val) .masked j.val ∧
    ∃ y : Fin 10 → F, pick .masked (b .masked j.val).answer.2 = some y ∧
      y j = (u.w .masked : Fin 10 → F) j
  last : ∀ j : Fin 6, Present l (b .finalRounds j.val) .finalRounds j.val ∧
    ∃ y : Fin 6 → F, pick .finalRounds (b .finalRounds j.val).answer.2 = some y ∧
      y j = (u.w .finalRounds : Fin 6 → F) j
  trees : ∀ i, i = .ood ∨ i = .affineBatch ∨ i = .fold₀ ∨ i = .queries →
    recordedAt .copy (b i 0).path = some (rootCell u.roots.first .copy) ∧
    recordedAt .theta (b i 0).path = some (rootCell u.roots.second .theta)
  fold : recordedAt .fold₁ (b .queries 0).path = some (rootCell u.roots.folded .fold₁)
  current : (b .fold₁ 0).pre = u.roots.folded.pre ∧ (b .fold₁ 0).root = u.roots.folded.digest
  batch : previousDraw b .fold₀ .affineBatch
  draws : previousDraw b .queries .affineBatch ∧ previousDraw b .queries .fold₀ ∧ previousDraw b .queries .fold₁
  coeffs : decode ((b .queries 0).bytes.drop 38) = u.messages.final
theorem decodeWire (h : Wire D pick decode l u b) :
    Decoded D pick (readPrefix D layout pick decode aux) b l (completed D layout u) u.w

theorem wireRestoration (C : Codes D)
    (valid : Log Bytes X → Submission D Bytes X → Prop)
    (algebra : ∀ log s calls, valid log s →
      Paths D Record.excluded s.w layout s.roots s.leaves log →
      Clean (fun _ _ _ => False) log → Wire D pick decode log s calls →
      RowLayout D s.A s.perm s.air ∧ ∃ bits perm,
        Tables D s.A Record.excluded (completed D layout s) s.w
          (combine D (readPrefix D layout pick decode aux) calls) bits perm) :
    Restoration D layout (submitted D pick decode valid) pick
      (book D C (readPrefix D layout pick decode aux)) C

```

</details>
