# Payment privacy with the balanced stopping rule

Target not yet established for the V2-PIN-5R3 wallet. I have no unconditional bound on the difference between the wallet transcript and the payment model.

For the seeded payment model with a single shared random oracle I obtained statistical distance at most \(620901/10^{45}\), or 130.24276 bits. The observer may retain the wallet key. The comparison covers the joint record of up to \(2^{20}\) payments and up to \(2^{96}+1369\cdot2^{20}+2^{28}\cdot2^{20}\) oracle reads. Each payment allows eight attempts. I used the balanced rank test in both experiments.

## What the simulator receives

Draw a key \(x\) from any law on a finite key space. Conditional on \(x\), fix a family of public statements, a valid payment trace for each statement and an adaptive client. Give the simulator the same key and the public family. The simulator needs the public statement of the requested payment and the simulated oracle history. Only the real prover receives the trace. Payment choices and hash queries may depend on all previous public replies. In each world the observer receives \(x\) and the client output. In the [record experiment](coupling12/Model12.lean) the client records each query and reply, each payment choice and each result, including repeated requests.

I used the [platform entropy assumption](TRUST-V2.md) conditional on the key and the fixed inputs. The 32-byte proof masters are mutually independent, uniform and independent of the oracle table. The [R3 client](pin8/client.rs#L69-L76) draws a fresh master before invoking the driver. The later attempts derive seeds by hashing the current master with the retry label and index. Sharing the key law gives \(\delta_{\rm PRF}=0\) because no key is replaced. The product law gives \(\delta_{\rm rng}=0\). I charge no HKDF allowance. The comparison concerns disclosure about a payment beyond the public data and the retained key.

For each Boolean test \(T\) of the key and record fix \(T_x(y)=T(x,y)\). The absolute difference of the average acceptance probabilities is at most the average of the absolute differences for \(T_x\). Conversely, choose a point mass at any key and ignore the key coordinate. I [proved the equivalence](coupling12/Game12.lean) between the uniform bound for every fixed key and the same bound for every common key law. An estimate averaged over a single specified population would give only the forward calculation.

[The campaign game](MULTIRHO.md#what-the-observer-sees) fixes the witnesses. Its result type records proof bytes and the successful attempt index, or a sampling failure, failed scan or exhaustion. I preserved this projection. The [single-proof experiment](ZK128.md#L9-L11) also discloses the individual reasons for discarding attempts and the verifier computation. The campaign result type omits the reasons. For example, after eight rejections the result is exhaustion regardless of the sequence of circle and rank rejections. Public verifier calculations can be repeated by a client with the corresponding oracle queries charged to its budget. I have no equivalence for the additional disclosure of discarded reasons. The original campaign also had a stricter stopping rule.

## From the rank decision to the shared oracle

I [proved](coupling12/Rank12.lean) that the [decision](coupling12/Guard12.lean) equals the balanced test of [COUPLING11](COUPLING11.md) at every challenge pool. The full rank equality implies all 27 balanced column equalities by the trace rank decomposition. Thus every old success is a new success. I used inclusion only to bound the probability of another attempt under independent challenge draws. Equality of the two stopping times would require the converse implication.

A balanced witness contributes a vector in the full balanced span of each column. The allowed span lies inside the full balanced span and has the same dimension on acceptance. For each generator I can choose a free cell with the required column and row. Adding the contributions gives a preimage for the entire witness offset. Translating the uniform free vector by the preimage preserves its distribution. The [source transformation](coupling12/stage.py) applies this argument to the attempt selected by the length of the rejection history. I normalised the valid logical traces before forming the real masked arithmetic. In `payment` I supplied a constant for the unused independent report family. The seeded request takes the public bytes and the arithmetic from `realArith`, including `rustActOf`. The theorem quantifies over the field enumeration and the fixed permutation of expansion slots, so it allows the consecutive tape order.

I changed the decision in the public read schedule, the independent reports and the simulator. Two histories that agree at the required slots have the same circle draws, query scan and remaining challenge values. They therefore give the same points and the same balanced decision. I rechecked the exchange of oracle replies and private words using this stopping rule. Off the exceptional event the exchange preserves the observable replies and is injective on tapes. Extending the injection to a permutation preserves the uniform tape distribution. This step accounts for queries made before publication as well as later queries to disclosed inputs. For repeated oracle queries the simulator keeps the earlier reply. A repeated payment uses a fresh master in the real experiment.

Write \(n=2^{20}\), \(r=2^{96}+1369n+2^{28}n\), \(U=2^{256}\), \(N=2^{21}\), \(m=151520064\). With \(g\) the previous one-attempt failure bound, let \(G=\sum_{i=0}^7g^i\). Let \(L\) be the private sampling term in [COUPLING11](COUPLING11.md). The sum in the model is

\[
B=\frac{n(m^2+200(1+r+2^{28}n))}{U}+nL+\frac{(nm)^2+(126+491G)nr}{U}+\frac{24nr(3Nr/2+N-1+Nnm+Nr)}{U^2}.
\]

The first term covers the seeded derivation. The remaining terms cover sampling, equal words, disclosed tree boundaries, live transcript inputs and the remaining tree events. I joined the two comparisons at independent private words and charged each event once. The rational enclosure is \(620900/10^{45}<B<620901/10^{45}\). The exponent above is the negative base-two logarithm of the upper endpoint. The comparison includes failures before conditioning on success.

## From wallet inputs to proof bytes

I [specialised the COUPLING11 wallet comparison](coupling12/Key12.lean) to the common key and conditional product law. For the older simulator, under the same reverse bits contract and with an empty reservation ledger, I obtained

\[
  \operatorname{Adv}_{\mathrm{wallet,old}}\le
  620901/10^{45}+2^{-211}+\varepsilon_{\rm rank}
    +\varepsilon_{\rm stop}+\varepsilon_{\rm bytes}.
\]

The small additional allowance covers repeated reserved seeds. In this comparison the older simulator may still reject an attempt that the wallet accepts. The balanced comparison above avoids the rank discrepancy by changing both sides. Subtracting the old rank event from this inequality would therefore be unjustified.

**Trace construction.** For every integer below \(2^{30}\) I [proved](coupling12/Trace12.lean) the digit decomposition and the amount equations for the three ten-bit rows. For \(y+z+\mathrm{fee}=x<2^{30}\) I proved the conservation equations with the partial amount \(x-y\) split across the two rows. I checked the ordering equation for either path bit and the B3 occupancy equation under the implication from a right input to an occupied pair.

For the [source comparison](coupling12/builder.py) I used the prover tree of [V2-PIN-5](V2-PIN-5.md) with trace source hash `a9d4e8b6f9905cd0d6d4e590dfe961ac4b35ef57a63c7667b8d1538ff262b5ef`. In `crates/aspis-statement/src/pool_v1/f5w24_trace.rs` the common setup occupies lines 273–340, the late path blocks lines 342–376 and the variant builders lines 378–496. I transcribed their row schedule, giving each permutation output fresh coordinates. The first input pair uses the occupancy coordinate in lane 22. For D1 the change and recipient salt permutations in blocks 29 and 32 use the nullifier state. I checked the extraction order against `poseidon24.rs`. For each append direction I evaluated the corresponding conditional copy equation.

| Symbolic layout | State rows written | Applicable edges | Coordinate equalities |
|---|---:|---:|---:|
| Withdrawal | 801 | 131 | 1,274 |
| Transfer | 801 | 137 | 1,343 |

The two [checks](coupling12/routes.tsv) together cover the 138 entries of `COPY_LINKS_24`. I compared the tags, row and slot numbers, conditions and coordinate windows with the list in `model/Bridge/Air.lean`. This calculation checks the copy routes of the transcribed schedule. For a proof about every wallet return I still need the actual writes, canonical cells, permutation and auxiliary equations, public boundaries and validity of the decoded relation. The calls at lines 516 and 585 of `wallet/src/local_payment_v2.rs` invoke builders outside the pinned prover translation. The [reconstruction theorem](coupling9/Wallet9.lean) assumes both well-formedness and validity.

**Publication.** For a winning live attempt whose log obeys the balanced oracle equations, I [identified](coupling12/Payload12.lean) the digest in the first 32 bytes of the row 31 oracle input with reply 192. I recovered the five model bodies directly from the released encoding. I derived the semantic length from all 28 frames.

| Row | Byte interval, end excluded | Length |
|---|---|---:|
| 30 | [8040, 9840) | 1,800 |
| 31 | [9840, 9880) | 40 |
| 32 | [9880, 10120) | 240 |
| 33 | [10120, 10392) | 272 |
| 34 | [10392, 12952) | 2,560 |

I [evaluated the Rust constants](coupling12/format.py) and checked the order of the source calls in `crates/aspis-r1-cost-probe/src`. In `f5w24_prover.rs` lines 1729–1776 the prover hashes the folded root together with the second round and passes the query array to the opening routine. At lines 2028–2051 the prover uses the original query order. At lines 1800–1835 it uses sorted distinct indices for the paths. The 21 openings occupy 19,488 bytes and the three slots occupy 32,032 bytes. In `f5w24_one_tx.rs` lines 1003–1097 the prover pads the 64,472-byte prefix, prepares the verifier and writes the certificate and hints. The reader in `f5w24_verify.rs` lines 500–512 uses the intervals above. I obtained [65,372 bytes](coupling12/offsets.tsv) from the constants, including 480 certificate bytes and 420 hint bytes. The comment beside `PROOF_BYTES` in `f5w24_format.rs` still says 60,972.

I [specialised the eight-attempt argument](coupling12/stop.py) with the same balanced predicates. For a fixed log I [proved](coupling12/Return12.lean) that each live balanced attempt is live under the previous rule. If each such attempt follows [the branch specification](coupling10/Branch10.lean) and each balanced success satisfies its byte checkpoint, the translated driver agrees on the successful index and bytes, scan failure or exhaustion. As in [the original relation](coupling/Stopping.lean), private sampling failure allows arbitrary continuation.

I have yet to derive those two premises for the translated prover on the balanced log. In particular, identifying the model bodies does not give equality with the scalar inputs computed from the Rust coefficients. One needs equality through the state preceding row 31, the opening values, the recomputed paths and the preparation and folding calculations on the padded buffer. This includes checking early returns. [COUPLING11](coupling11/Publication11.lean) assumes the entry state, payloads, serialised indices, layout, prefix and certificate. I have no bound on the probability of a discrepancy in these steps.

## Read histories and rollback

I [proved by induction on verifier execution](coupling12/Prefixes12.lean) that any interrupted trail with replies from the same oracle visits an initial segment of the completed invocation's inputs, in order and with multiplicities. A completed trail also has the same return value. Even if completion is unavailable, the bound for a trail is 1,369 reads. I counted both binding hashes as well as the delivery carrier and marker seed. An interruption inside the verifier has at most two preceding outer reads.

For a list of \(m\) such invocations, including aborted ones, I [proved](coupling12/Cuts12.lean) consistency of the accumulated history and an increase of at most \(1373m\). For \(m\le 2^{20}\), at most \(2^{96}\) initial reads and \(b+4m\le 2^{28}2^{20}\) for other reads and the four surrounding calls, the sum fits the campaign budget. Applying this statement to actual executions requires the outer call bytes, the verifier trail and accounting for other reads, including SDK calls.

There is a precise obstruction to recovering this information from [the committed history](funds10/Sequence.lean) alone. For an unchanged state satisfying the ownership condition, both the empty history and a failed transaction followed by the empty history inhabit the same proposition. By proof irrelevance any function on these histories assigns them equal values. In `noRollbackCount` I proved that no such function can assign zero to the empty history and increment on every rollback. An execution record taken before rollback, with a proof that erasing its failed calls gives the committed history, would distinguish these cases. I have no such correspondence for the runtime. This is a limitation of the available evidence and supplies no probability estimate for failed calls.

## Reproduction and measured resources

I ran the on-chain and client pin checks. For the focused Lean checks I used source revision `0f136f8180d` on top of the merged COUPLING11 tree at `9b282ce09eb`. I used separate object directories with the same V2-PIN-5 imports. I isolated the balanced replacements from the previous proofs. The link package imports only the common guard from the balanced package. During elaboration I separated the symbolic column offset argument from the attempted payment, and used a symbolic cast of a finite sum for the digit decomposition.

Run [check.sh](coupling12/check.sh) from an empty directory in the pinned Lean environment. Set `MAIN` and `ATTEMPT` as in COUPLING10, `ELEVEN` to the output of the [COUPLING11 check](coupling11/check.sh) and `PROVER` to the prover source tree reconstructed from `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. With `--check` only the main package and prover sources are needed. I verified regeneration of the [input hashes](coupling12/upstream.sha256), target list, all target source hashes, routes and offsets. The full command checks one target per scope with 6 GiB high, 8 GiB maximum and swap disabled.

The [111 successful target runs](coupling12/runs.tsv) took 682.38 seconds in total, excluding predecessor builds and development failures. Peak RSS was 6,348,752 KiB. Every retained exit status and swap count was zero. I [audited](coupling12/audit.py) the [328 axiom reports](coupling12/axioms.tsv). All 305 in the balanced package use at most `propext`, `Classical.choice` and `Quot.sound`. The reports for the translated code list the additional imported declarations individually.

| File | SHA-256 |
|---|---|
| Model12.lean | `81391d0ae18d459baf449b31d8f5d10984a0dee073af8b8fa29b24f40422482a` |
| runs.tsv | `b8d4b24a09b19bb7696e32edc6bbc8b9460f1bcfedd100bd7444da5b15e3102f` |
| axioms.tsv | `c3f64029987532dddf3d0f5e5d85fe21db6be39115af53258a98b79be8a94cdc` |

I changed no on-chain path and obtained no new CU measurement for verification and settlement in one transaction after staging. The model bound concerns payment privacy alone.
