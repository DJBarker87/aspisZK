# Coupling the PIN-5 prover for arbitrary payments

Target not yet established. I proved [RefinesUntilFailure under local hypotheses](coupling2/Pathwise.lean) for an adaptive client, an arbitrary family of payments and valid model witnesses. I could not derive all the local hypotheses from the eighteen library contracts, wallet entropy and the adopted HKDF-PRF assumption. In particular, I found a difference between the translated and model sampling rules for the legacy mask.

For each sampled oracle table and sequence of masters, I followed the client's choices up to its first private sampling failure. At an ordinary request the continuation receives the answer from that table. At a payment the continuation receives the serialised outcome. In [Pathwise.needed](coupling2/Pathwise.lean#L55) I require local facts only for payments reached before the failure, and within each payment only for attempts with good private draws following earlier rejections. I need no local facts for a payment whose model result is a private sampling failure. For that branch I proved that the monitored result is the point mass at the failure mark.

I also proved [a uniform sufficient condition](coupling2/UniversalJoin.lean) over all oracles and masters. The original `RefinesUntilFailure` uses the sequential order. The version with a permutation, `RefinesUntilFailureFor`, admits the [order of the translated free cells](coupling/TraceOrder5.lean). I used the coefficient order for the pointwise identification of trace samples. I have no pointwise equality of the two orders.

## From the payment to sumcheck

I used the [PIN-5](V2-PIN-5.md) translations and the existing [single-attempt refinement](prover9/Attempt9.lean). I [generalised the symbolic steps](coupling2/lift.py) from the recorded computations, including the terminal evaluation for both withdrawal and private transfer. The new theorems quantify over inputs, without fixing a payment, trace, oracle reply or master.

I [decoded every well-formed physical trace](coupling2/Physical.lean) into 27 columns of 1,024 field elements and proved both round trips. The correspondence with a valid logical witness is equivalent to equality of its physical cells with the cleaned rows. Cleaning sets the cells overwritten by noise to zero and balances the last row. I proved that the inactive sums vanish and [constructed the model arithmetic](coupling2/UniversalPayment.lean) with the translated active rows. The theorem uses this canonical choice because the model witness also contains an independently supplied arithmetic function.

With the public and trace conditions below, I derived the variant, append index, terminal evaluation, [mask seed](coupling2/UniversalSeed.lean) and [noised state](coupling2/UniversalState.lean). For each of the three 1,024-entry columns I proved [equality of the field values](coupling2/ColumnValues.lean) at the corresponding digest pair for the campaign's base-`p` decoder. Using a value at its correct position in the subsequent arithmetic is a separate obligation. In particular, the model projection takes 2,366 entries and then 280 from the 3,072 entries.

Given the successful consecutive mask draws, I derived both commitments up to the sumcheck call. I obtained the 33 row constraints and four helper sums from validity of the logical witness. The copy calculation covers 213 active rows and 811 inactive rows, including the case of a skipped zero denominator. In `Universal.conditions` in the generated module `UniversalSums` I proved the zero sum and the degree condition of [SumConditions](prover-refine5/CommitHelpersRefine.lean#L290). For the subsequent execution I used [classification of the translated attempt](coupling/Attempt.lean#L84) with the [replay conditions](coupling2/UniversalAttempt.lean) below. The possible outcomes are rejection, transcript error and success with a wire layout.

## The legacy draw schedule

I proved [an equivalence](coupling2/Window.lean) between 21,345 successful calls of the translated field sampler and a test on consecutive low words of the expander blocks. Each draw examines at most 16 candidates. The next draw starts just after the first accepted word. The count is `3773 + 10240 + 4096 + 4 × (810 − 1) = 21345`. The legacy mask calculation has 810 inactive rows.

The model tests disjoint groups of 16. Number the words from zero. Set words 1 through 16 to `2^31 − 1` and every other word to zero. The first group succeeds at word 0 and the second at word 17. Every later group succeeds immediately. A consecutive sampler accepts word 0, then rejects all 16 candidates for its second draw.

I [constructed these digest pairs](coupling2/ScheduleGap.lean) and [extended them to an abstract expansion](coupling2/UsableGap.lean) satisfying the model's `usable` predicate in both orders, for every field enumeration. Thus usability alone cannot justify the consecutive draw test. Realisation by the shared oracle on the keys of a reached payment remains open. I drew no conclusion about the probability of this event or the outcome of a complete payment.

## Remaining facts for the comparison

The following are the inputs to [atPayment](coupling2/Pathwise.lean#L21). The model witness carries validity. I used no recorded withdrawal equations in place of these inputs.

* **Payment and witness.** Establish [PublicFields](coupling2/UniversalPayment.lean#L15) for the caller's statement. This requires the field correspondence, payment validation, transition validation, agreement on the 2,037 public bytes and the pinned fingerprints. Establish trace well-formedness and equality of the logical witness's physical cells with the cleaned wallet rows. The round trips do not establish what the wallet supplied.
* **Mask.** Justify [Mask.available](coupling2/Window.lean#L31) for the actual legacy seed on each such attempt. The example above explains the obstacle to this implication for the current monitor.
* **Replay.** Whenever the projection to replay returns an input, establish a 64,472-byte body and 21 indices below `2^21`. I derived the 900 zero bytes, the resulting 65,372-byte buffer, the ordered lines, 420 inverse-hint bytes, the slices and the weights. For that buffer and the computed hints, [Replay.Arithmetic](coupling2/lift.py#L150) still requires canonical rho, successful preparation with the same queries, rho, challenge pair, point challenges, point, kappa and state, and a canonical claim. It also requires the checked line geometry, projection, joint coefficients, line sums and cubic calculation, equality of the two sides, and the two final relation rounds.
* **Stopping.** I proved [the two model tests](coupling2/UniversalStop.lean). Establish that the translated transcript error occurs exactly when a circle exists and the scan fails. Establish that rejection occurs exactly when this error is absent and the joint test fails. The joint test requires readiness, the basis test and the four rank tests. I derived the successful branch by exclusion and used the eight-attempt stopping rule.
* **Publication.** For a success and the selected query set, identify one layout of the returned vector satisfying [Pieces](coupling2/lift.py#L372). I proved [the six comparisons](coupling2/UniversalFrames.lean) from the following data, then used [byte assembly](coupling/Frames.lean#L46). The remaining work is to identify these data with the actual log.

| Published bytes | Data still needed |
|---|---|
| Semantic transcript | Initial root and 28 absorbed payloads at slots `1 + 3j`, after 34 bytes |
| Folding data | Payloads at slots 133, 193, 196, 200 and 204 after 38 bytes, including the folded root at 200 |
| Opened leaves | Two column payloads and the folded evaluation, each with its salt, for each of 21 lines |
| Padded paths | Equality at the missing siblings of the active nodes at each level of the three trees |
| Certificate | Six absorbed payloads at slots `227 + 3j` after 38 bytes |
| Inverse hints | Equality of the ordered indices, also used for the paths |

## Queries and settlement

I used the [translated retry schedule](coupling2/CampaignLog.lean) to select the attempts following a prefix of rejections. Attempt zero uses the master. Each subsequent attempt adds its retry key before the body calls. For each settlement event I flattened the supplied queries in order and mapped them to verifier calls with public slices, as in [the adapter](compose/Adapter.lean.in). Under the verifier host SHA contract I [identified the keys](coupling2/SettlementLog.lean) for each terminating call with the concatenated host arguments in the translated execution. I proved that sequential oracle replay on a consistent history gives the corresponding reverse chronological log, including repeated keys. Erasing the extra entries preserves the client marginal.

For the resulting law I proved [a conditional distance bound](coupling2/CampaignLog.lean#L89) below `2^−130` to the simulator at the model campaign limits, including the deterministic execution revealed from the visible output. This calculation uses uniform masters and the ideal shared table. The host identity for a specified hash and the ideal table calculation have different hypotheses.

For [the original experiment](compose/Experiment.lean#L43), the ordered prover body calls, the event and invocation mapping, and the full interleaving with pool queries still need identification. In particular, one must account for unsuccessful calls, the common query budget and replies, and show that the supplied observation of the full trace gives the client output. The experiment permits arbitrary query, observation and execution functions. Its exact model marginal also needs agreement after a private sampling failure if equality is retained. I proved equality to the translated client marginal and used statistical distance for the simulator comparison.

The overall target of more than 128 bits of classical security without grinding also requires the concrete hash argument, the shared campaign analysis and correspondence with compiled verification and settlement. I changed no on-chain path and made no new CU measurement. The limit remains 1,300,000 CU including pool operations in one transaction after proof staging.

## Reproduction and measurements

I used proof revision `28d6519c78b21f938028e8d13d5b20810910d5da` on `v2-128-coupling2`, the Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and Lean 4.36.0-rc2. All 38 pin checks passed. I checked 1,241 staged sources and the 243 PROVER12 source receipts. I imported matching cached objects read-only and used a fresh object directory for this package.

All [49 focused targets](coupling2/runs.tsv) exited with status zero and zero swaps. I measured 128.14 seconds summed wall time, including 68.35 seconds for 26 new modules. Peak process RSS was 5,386,572 KiB. The final Pathwise check took 2.81 seconds with peak RSS of 4,915,964 KiB. Each job ran alone within a scope with a 6 GiB high watermark, an 8 GiB cap and no swap. I interrupted exploratory checks of the state and expansion when reduction became expensive. I kept the checkpoint opaque and used surjectivity of the tape and permutation equivalences to obtain the expansion without reducing it. I retained the same caps. I ran no full manifest replay.

I collected [125 axiom reports](coupling2/axioms.tsv). For the terminal, sampler equivalence, expansion example, column values and sumcheck conditions Lean reported only `propext`, `Classical.choice` and `Quot.sound`. For `Pathwise.path` Lean also reported 35 translated external declarations. For `CampaignLog.comparison` the total was 41 declarations including the three logical axioms. The library contracts and the remaining facts are hypotheses. No report contained `sorryAx`.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| 1,149 cached source entries sorted by module name | `ca8d63767df78925170eb09627a601239c97f61707087776860ec222159f0651` |
| Run receipts | `5f8f5545911c96ace7996c57fe923735ea780f98ae4c6f9e5ff6ba1a8452f177` |
| Axiom reports | `6dc4c422c432106db6ab72bd2aadb7f7a236e8a1d568903e2b6b96401f1a6a5b` |

Use the environment variables from [PROVER9](PROVER9.md#reproduction). Set `PROVER_CACHE` to an existing [PROVER12](PROVER12.md#reproduction-and-measurements) work directory with the matching sources and objects. Set `FRESH` to a new absolute directory. Run the focused checks on the build host.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
V2=$PWD/docs/v2-128
python3 -B "$V2/port5b/stage.py" "$FRESH" --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW"
cd "$FRESH"
bash "$V2/coupling2/reproduce.sh"
```
