# From the PIN-5 prover to the privacy experiment

I proved a conditional comparison between the published outputs of the translated eight-attempt driver and the model used for [privacy](COMPOSE.md). For each adaptive client I obtained the same upper bound on two statistical distances, one to the capped model and one to the simulator. I could not derive the comparison for every valid payment from the eighteen library contracts. The missing step concerns the values computed during an attempt, including the reason for stopping and the contents of the proof.

## The random choices

I used one uniform 32-byte master per payment, independent of the shared random oracle, in the ideal experiment for successful wallet draws. Write H for the oracle and s for the master. Attempt zero uses s. For each of the remaining seven attempts the seed is H applied to the concatenation of the retry domain, the 32 bytes of s and one byte giving the attempt number. I [derived this expression](coupling/Running.lean) from the translated loop. It holds for every H and s, including repeated replies. No independence assumption on retry seeds enters the calculation.

There are two external hash operations in the translation. I abstracted both in the [driver](coupling/Parametric.lean) and the [single-attempt theorem](coupling/Pointwise.lean), then checked the resulting definitions and proofs in the Lean kernel. The host hashes the concatenation of its arguments and the fast kernel hashes a byte slice. Both use the same H as the client. For mathematical SHA-256 I [proved equality](coupling/PinnedCall.lean) with the pinned master-seed entry point under the library contracts. This equality is pointwise. The statistical calculation uses a uniform table. It also holds for [any larger finite table](coupling/FiniteOracle.lean) containing the keys of the model experiment.

The [entropy entry point](retry5/Driver.lean) passes the filled buffer to the master-seed driver on success and returns an entropy error on failure. The distributional result concerns successful draws under the adopted getrandom assumption. The key distribution is a parameter shared by both sides. The [HKDF assumption](COMPOSE.md) is computational and gives no statistical replacement of a derived wallet key by independent uniform keys.

## Matching a single attempt

I derived both shared point tables, the private digest inputs and the tree salts. When the model accepts the private draws, I proved that the running counter supplies the [8,246 trace samples](coupling/TraceDraw.lean) and that [all three columns](coupling/Columns.lean) pass their 1,024 sampling checks. For each trace draw the counter advances by one block on a first hit and by two on a second hit. I proved this by induction on the number of draws. For the columns I proved agreement on acceptance. The field values used later still need comparison.

The model uses a finite equivalence to number free cells. In Rust the prover visits cells in column order. I [permuted the trace coordinates](coupling/TraceOrder5.lean) after accounting for the running counter and proved that each model coordinate then receives its corresponding Rust sample. This choice uses the privacy theorem for an arbitrary permutation with the same numerical bound. I also kept the original sequential order as a separate specialisation of the conditional result. I have no pointwise identification of those two orderings.

I applied the [single-attempt refinement](prover9/Attempt9.lean) in [Attempt.lean](coupling/Attempt.lean). Despite the suffix `of_valid`, the [original theorem](prover-refine5/Prover5End.lean#L49) has premises beyond payment validity. Its conclusion allows rejection, a transcript error or a successful [wire layout](prover-refine5/AttemptComposeRefine.lean#L50). For example, the certificate in that layout is an existentially quantified string of length 480. Its equality with the six rounds computed from the model log requires a further argument.

## Stopping and publication

For a fixed table and masters I considered only attempts with successful private draws after a sequence of rejections. Given the local execution and agreement conditions below, I proved equality of the attempt index and all 65,372 proof bytes on publication, equality of scan failures and exhaustion after eight rejections. The [stopping argument](coupling/Stopping.lean) requires no result from unused attempts. The public projection omits the internal ranks.

I then proved [the conditional refinement up to sampling failure](coupling/Join.lean) by induction over the client's requests. In particular, the client may ask more questions after a payment. I marked the final view whenever the capped model encountered a private sampling failure. On unmarked runs the two views agree. On marked runs any continuation of the translated driver is allowed. Testing for the mark bounds the distance to the capped model. Testing both possible Boolean answers on marked runs bounds the distance to the simulator [at the same radius](coupling/Distance.lean), without adding the two bounds.

In [ComposeCoupled.lean](coupling/ComposeCoupled.lean) I used the privacy clause of [the composed statement](compose/Compose.lean#L67) with the key law, payment menu, client and execution map as parameters. For the logged experiment I proved the marginal on translated calls and the inclusion of the client's visible queries in the full log. Each supplied internal query receives the shared oracle's answer. Applying the same public execution map on both sides preserves the bound.

For the campaign parameters of 2<sup>20</sup> payments and 2<sup>96</sup> client queries, the conditional radius δ satisfies

<pre>620900 / 10⁴⁵ &lt; δ &lt; 620901 / 10⁴⁵ &lt; 2⁻¹³⁰.</pre>

This corresponds to approximately 130.24 bits of model privacy.

## Remaining obligations

Target not yet established. For the universal comparison, the following facts remain to be proved.

* For every payment, relate the public encoding, fingerprints, variant, append index and well-formed input trace to the valid model witness. Identify the model arithmetic and prove the inactive sums vanish.
* For each reached attempt, establish the terminal constraint, the construction of the mask material, the noised trace state, the [sumcheck conditions](prover-refine5/CommitHelpersRefine.lean#L303) and the [replay specification](prover-refine5/WireAssemblyRefine.lean#L1088). Even the [recorded withdrawal](PROVER12.md) has conditional issuance.
* Match each return to the model's sampling and rank decisions. On success, identify the semantic transcript, folding data, opened leaves, padded sibling paths, certificate and inverse hints with the log. I proved [assembly from these six comparisons](coupling/Frames.lean).
* Identify the internal queries and the observation of the [original experiment](compose/Experiment.lean#L97) with the logged calls, including the verifier and settlement log. The observation function there is arbitrary. The exact model marginal in that interface also requires agreement after private sampling failure if one retains equality in place of the distance bound.

The overall objective of more than 128 bits of classical security without grinding still requires the concrete hash argument and correspondence with execution of the compiled verifier and pool. I made no on-chain changes or new CU measurements. The budget remains 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging.

## Reproduction and measurements

I used branch `v2-128-coupling`, proof revision `ca968a8e3389cae9214b74947ef8f3b484cde323`, [V2-PIN-5](V2-PIN-5.md) and Lean 4.36.0-rc2. All 38 pin checks passed. I verified 1,241 staged source hashes and used a fresh object directory with the matching cache on the import path. I checked the privacy projection separately from the other clauses. I did not run a full manifest replay.

The [64 recorded targets](coupling/runs.tsv) exited with status zero and zero swaps. Their wall times sum to 800.59 seconds. Peak process RSS was 7,224,584 KiB. The final privacy module took 1.84 seconds with peak RSS of 4,866,184 KiB. Each job ran with a 6 GiB high watermark, an 8 GiB limit and zero swap allowance. I interrupted four exploratory jobs when an overlay named `Order` shadowed a cached dependency. Peak RSS among those runs was 7,657,852 KiB. I restored the staged dependency, renamed the overlay and added a check for name collisions before rebuilding under the same limits.

I collected [272 axiom reports](coupling/axioms.tsv). For the seed, trace and column comparisons Lean reported only `propext`, `Classical.choice` and `Quot.sound`. For the logged privacy theorem Lean reported these three and 35 external declarations from the translation. The eighteen contracts and the execution conditions occur as hypotheses. No report included `sorryAx`.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| ComposeCoupled.lean | `00ee9db05cb74a69df0e6363bf6215dd3c10d067a1bc145050171f982ef49bf2` |
| Run receipts | `2525fc4b2214bbf977e932679aab551f93589560384ca406206a74f22e0bf200` |
| Axiom reports | `877d478bd607c288d4061cd75cc9c41d4056e5f1a6dace1b1c4ce3ced45a785c` |

Set the translation and cache variables as in [PROVER9](PROVER9.md#reproduction) and use a fresh absolute directory for `FRESH`. Run the Lean checks on the dedicated build host.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
V2=$PWD/docs/v2-128
C=$V2/coupling
python3 -B "$V2/port5b/stage.py" "$FRESH" --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW"
cd "$FRESH"
bash "$C/check.sh" Driver Seed Parametric Running Stopping Monitor MonitorFor TraceOrder5
bash "$C/check.sh" ClientRun Adaptive Domain Distance
bash "$C/attempt.sh"
bash "$C/check.sh" Setup Derivation CounterBridge TraceDraw Columns Trees Pointwise
bash "$C/check.sh" Attempt Frames Join PinnedCall Logged FiniteOracle ComposeCoupled
python3 -B "$C/audit.py"
```
