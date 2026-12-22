# The consecutive mask sampler in PIN-5

Target not yet established. I proved that the two schedules for drawing the mask have statistical distance **zero on fresh uniform expansion words**. I also proved that, for every payment, master, attempt and shared hash table, the translated sampler and the model agree when I permute the mask words inside the model. The permutation costs zero in the existing privacy calculation. I still need hypotheses about the payment, the arithmetic, the decisions to retry and the bytes of a successful proof to compare the translated client with the simulator.

## What changes when a draw succeeds

The prover needs 21,345 field elements. Each candidate consists of the low 31 bits of a word. The sole invalid value is \(2^{31}-1\). After 16 consecutive misses on one draw, the prover reports exhaustion. After a hit it begins the next draw at the next word. In the [previous model](COUPLING2.md#the-legacy-draw-schedule), each draw began 16 words after the start of the previous draw.

I used a [permutation of the digest pairs](coupling3/MaskRoute.lean). Suppose that after this draw there are \(n\) draws left. If the first hit is at word \(k\), counting from one, copy the first \(k\) words into the current group. Reserve the next \(16n\) words for later draws and put the final \(16-k\) words in the unused part of the current group. If there is no hit, copy all 16 words. Repeat with the reserved words. Leave the high bits at their original positions.

To recover the input, find the same first hit in the current group. This determines how many words to take from its beginning and how many to put at the end. Recursively recover the middle. I proved injectivity this way and used finiteness to obtain a bijection. The reconstruction also works on inputs on which the sampler stops early. In `Route.exactLaw` I proved equality of the probability mass functions for the entire vector or exhaustion, for any number of draws. In particular, the equality includes the dependence between draws.

I [checked the block counter and word positions](coupling3/MaskCursor.lean) and [proved the retry loop](coupling3/MaskRead.lean) for the PIN-5 translation. In [Mask.payment](coupling3/MaskPayment.lean), I iterated the translated field method 21,345 times, stopping on exhaustion. I obtained precisely the grouped calculation after the permutation. The maximum input length is 341,520 candidates in 42,690 digests. I used this limit to prove the cursor bounds. In [Mask.fresh](coupling3/ReachedLaw.lean) I derived equality with the original grouped output law for any distribution on requests under which the vector of these counter replies is uniform.

A client can choose a payment after seeing previous answers. I did not assume that the expansion is uniform conditional on that choice. In [Mask.joint](coupling3/ReachedLaw.lean) I allowed the request and the accompanying view to depend on arbitrary common randomness, including the whole table. For that comparison I used the [permuted model](coupling3/MaskOrder.lean) on the same table. On fresh words, I used `MultiRho3.reorderedLaw` for the joint distribution of private coins. For the shared table, I used `privacyWith` with this same permutation and the existing cost of replacing the private coins.

The example in COUPLING2 still distinguishes the two schedules on the same unpermuted input. I have neither ruled out that input on a reached payment nor realised it with a concrete payment. I have no exact distance to the old unpermuted model conditional on an arbitrary shared history. I changed the mathematical coupling only. The wallet and the prover continue to use consecutive words.

## Privacy calculation

Write \(L\) for the model bound at \(2^{20}\) payments, \(2^{96}\) queries and the two additional budgets of \(2^{20}\) each. Starting from \(620900/10^{45}<L<620901/10^{45}\), I proved in [Lean](coupling3/PrivacyBits.lean) that

\[
  64(2^{130}L)^{25} \leq 64(846/1000)^{25} < 1.
\]

Thus \(-\log_2 L>130+6/25=130.24\). In `CampaignLog.pathComparison` I bounded the distinguishing advantage by \(L\) for the specified privacy experiment under its hypotheses. I used the order of free cells in the translated prover. For a fixed table and masters, the local correspondence is required only on the client path up to the first private sampling failure. At each live attempt I derived consecutive mask availability from the new monitor. The [source overlay](coupling3/stage.py) instantiates `RefinesUntilFailureFor` with the new order. It leaves the original definition of `RefinesUntilFailure` intact.

## Which facts still require proof

* **Wallet.** From [matching fields and addresses](coupling3/WalletFields.lean) and model validity I derived payment validation for withdrawals and private transfers. I [checked the transition](coupling3/WalletTransition.lean) at an arbitrary append index, including the checked increment, the carry and all 20 frontier levels. I still need the correspondence of the wallet fields, addresses, sequence and next index, the 2,037 encoded bytes and the fingerprints. For a physical trace I need well-formed rows and equality of the cleaned rows with the witness cells. The library contracts alone impose no such relation on caller inputs.
* **Replay.** Given the ordered lines and the 420 hint bytes, I [derived the geometry check and both projections](coupling3/ReplayGeometry.lean) for canonical rho. I still need the 64,472-byte body, bounds on all 21 indices, canonical rho and successful preparation with the same queries, challenges, point, kappa and state and a canonical claim. The joint coefficients, line sums, cubic evaluation, equality test and two final relation rounds remain open.
* **Stopping.** I [related the translated rank operations](coupling3/RankDecision.lean) to the basis, joint rank and per-column tests for matching inputs. The prover compares each free column rank with the balanced rank. The model also requires equality of the balanced and raw ranks. At balanced rank 119 I derived equality from the upper bound on raw rank. I [still require equality](coupling3/RankStop.lean) on passing inputs of lower balanced rank. The other obligations are to identify the actual weights, challenges and ordered queries, to relate circle and scan failures to the two translated errors, and to follow the translated branch from the guard to its result.
* **Publication.** I [proved preservation under disclosure](coupling3/Disclose.lean) for the transcript, initial root, opened leaves and each missing sibling in all three trees. A missing sibling and the active node have the same parent. The disclosed key of that parent contains both child digests. I still need to identify the returned layout and these data in the original log, including the salts, ordered indices and certificate.
* **Queries and settlement.** I [proved replay of the combined history](coupling3/CombinedHistory.lean) given the next key at each history and the matching word on each fresh key. Repeated queries consume a word and reuse the first answer. I still need the actual ordered body calls, interleaving with pool queries, the mapping from events to invocations, the common budget and the observation function. The [general experiment](compose/Experiment.lean#L43) admits arbitrary query and observation functions. Equality of its full marginal also requires an account of outcomes after private sampling failure.

I did not derive unconditional refinement from the eighteen library contracts, wallet entropy and the adopted HKDF-PRF assumption. For the overall classical security target above 128 bits without grinding, the concrete hash argument, shared campaign analysis and correspondence to compiled verification and settlement also remain open. I changed no on-chain code or proof format and made no new CU measurement. The limit is 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging.

## Reproduction and measurements

I used proof revision `50c584a493e6ea3a2dd451c9f32772757a499146` on `v2-128-coupling3`, Rust base `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and Lean 4.36.0-rc2. All 38 [pin checks](V2-PIN-5.md) passed. I checked 1,241 staged sources and 243 PROVER12 source hashes.

All [63 focused checks](coupling3/runs.tsv) exited with status zero. I measured 160.43 seconds of summed wall time, peak process RSS of 5,375,968 KiB and zero swaps. I ran one job at a time with a 6 GiB high watermark, an 8 GiB cap and swap disabled. When concrete specialisation of the distribution argument reached the kernel recursion limit, I proved the transfer for a symbolic number of draws and instantiated it at 21,345.

The shared prover object cache disappeared during the path check. I rebuilt [135 required imports](coupling3/imports.tsv) in a separate fresh object directory. One private declaration required the original module root for `MultiproofRefine`. I measured 1,319.55 seconds summed wall time for the successful import checks, peak RSS of 7,206,828 KiB and zero swaps. These totals exclude failed diagnostics and superseded checks. I regenerated the focused sources in another directory and verified their hashes against the receipts. I did not run a full manifest replay.

I collected [156 axiom reports](coupling3/axioms.tsv) with `#print axioms`. For the sampler laws, transition, disclosure and numerical inequality I obtained only `propext`, `Classical.choice` and `Quot.sound`. For `Pathwise.path` I obtained 35 additional translated external declarations and for `CampaignLog.pathComparison` I obtained 38. No report contained `sorryAx`. The remaining hypotheses appear in the theorem statements.

| Artefact | SHA-256 |
|---|---|
| Verifier translation | `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d` |
| Prover translation | `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8` |
| 1,151 imported sources in module order | `c8a0375d901f1a412004510d57ba9a4f339a1258c26e73b2efedba3b3fb47d16` |
| Import receipts | `b7ccaf742e30b39d4561725090e45a61fc87ca4e6daf38e1807a0d169c86bcaa` |
| Run receipts | `70c6d00718b8df760dc57616cd3b8d09951198be57ea6d6aefc97f4d96b379fd` |
| Axiom reports | `39690d11dc215ab948b864cccc96514de6c24c60a0a810b466b3699d051d6f99` |

Use the [PROVER9 environment](PROVER9.md#reproduction) and set `PROVER_CACHE` to a [PROVER12 workspace](PROVER12.md#reproduction-and-measurements) with matching PIN-5 sources and objects. Use a fresh absolute directory on a case-sensitive filesystem. The [overlay](coupling3/reproduce.sh) applies the two earlier coupling stages before the changes in this directory.

```bash
set -e
bash docs/v2-128/pin_check5.sh .
V2=$PWD/docs/v2-128
python3 -B "$V2/port5b/stage.py" "$FRESH" --compiled-only --with-prover5 \
  --pin5-verifier-dir "$VERIFIER_RAW" --pin5-prover-dir "$PROVER_RAW"
cd "$FRESH"
bash "$V2/coupling3/reproduce.sh"
```
