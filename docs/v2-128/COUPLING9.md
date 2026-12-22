# Single attempts and the privacy comparison

For a live attempt the client must receive the same error or the same 65,372 bytes in both experiments. In the [single-attempt theorem](prover-refine5/Prover5End.lean#L49) we assume the library specifications, successful private draws, trace correspondence, a zero sum and a replay condition. We conclude a disjunction. Either the prover rejects, the transcript fails or the prover returns a buffer with the [specified layout](prover-refine5/AttemptComposeRefine.lean#L50). In the last case we quantify existentially over the coefficients, messages, indices and certificate. In [ProverRefinesModel5](compose/Prover.lean#L76) the two other fields concern a fixed withdrawal. In [AtLive](coupling/Stopping.lean#L50) the model selects the branch and fixes every published byte.

| Obligation | Existing result and missing hypothesis |
|---|---|
| Wallet statement, witness and trace | [Builder.encoding and recover](coupling8/Builder8.lean) cover both variants constructed from valid traces. Genuinely new work is to identify the output of [prepare_24](wallet/src/local_payment_v2.rs#L370) with those inputs. |
| Master and retry seeds, shared tables and reservation | [seed and running](coupling/Running.lean), [order](coupling7/Log7.lean) and [shared_lo_points_exact](coupling8/ComposeCoupled.lean#L76) apply under the reverse-bits contract and the model of successful storage. |
| One oracle for both hash implementations | [Pointwise](coupling/Pointwise.lean) rechecks the [PROVER9 generalisation](prover9/Attempt9.lean) under the open hash functions. The original [SingleOracle](prover-refine5/MerkleTreeRefine.lean#L25) requires equality to SHA-256. |
| Material, noise, helper draws and zero sum | [Universal.execution](coupling2/UniversalAttempt.lean#L69) assumes the old draw order, public fields, a valid witness, library contracts, material availability and padded replay. [FieldOrder.liveTrace](coupling7/Draw7.lean) and [sameTest](coupling7/FieldOrder.lean) cover the new noise order and usability. The execution hypotheses need witnesses for the same R3 tape. |
| Possible returns | [classify](coupling/Attempt.lean#L81) applies the open single-attempt theorem given the execution hypotheses. [stopAtLive](coupling2/UniversalStop.lean#L43) also needs the decisions and the contents of successful publications. |
| Replay prefix, challenges and claims | [replayInputs](coupling7/Replay7.lean) splits the model bytes. The [PROVER14 equivalences](PROVER14.md) assume a successful checkpoint for a particular withdrawal. Genuinely new work is to derive the checkpoint from each winning attempt and identify the fields for both variants. |
| Last 900 bytes | [Cert.runs and unique](coupling8/Suffix8.lean) apply to reconstructed vectors and indices. [Cert.assembly](coupling8/Assembled8.lean) needs the prefix and the suffix computed with those inputs. |
| Lower trace rank | [criterion](coupling8/Rank8.lean) and [remaining](coupling8/Guard8.lean) isolate an inactive indicator functional. Genuinely new work is to exclude the functional or bound its probability on reached attempts. |
| Stopping | [trace_guard_w24_refines](prover-refine5/RankGuardsRefine.lean#L3443) treats balanced ranks given matching weights and queries. [StrictRank.publishes](lean436/Priv/P11/Guard.lean) treats unrestricted rank. Genuinely new work includes the actual scan, basis and joint decisions on the same challenges. |
| Rust query order | [Schedule8.unique](coupling8/Events8.lean) determines the model log from its equations. [order](coupling7/Log7.lean) takes the internal lists as arguments. Deriving the lists from Rust is genuinely new. |
| Settlement and campaign | [Settlement.ordered](coupling2/SettlementLog.lean) covers terminating verifier calls under the host hash contract. [replay](coupling7/Settlement7.lean) appends a supplied list. Deriving the pool calls, interleaving and common budget from the atomic transaction is genuinely new. |

## Privacy of the client view

Target not yet established. I proved [a bound on the distance](coupling9/ComposeCoupled.lean#L57) between the projected client law and the simulator for the [COUPLING7 campaign](COUPLING7.md). The initial reservation ledger is empty. The campaign allows \(2^{20}\) payments and \(2^{96}\) external queries, with two further allowances of \(2^{20}\) each. For a finite distribution of keys and an adaptive client the bound is

\[
R+\varepsilon,\qquad R=\operatorname{privacyLimit}+2^{-211},\qquad \varepsilon=\varepsilon_{\rm rank}+\varepsilon_{\rm stop}+\varepsilon_{\rm bytes}.
\]

I used the [earlier bound](coupling7/ComposeCoupled.lean#L21) \((R\,2^{130})^{25}64<1\), so \(R<2^{-130.24}\). The [arithmetic comparison](coupling9/ComposeCoupled.lean#L16) gives \(R+3\cdot 2^{-130}<2^{-128}\). I have no numerical upper bound of that size on \(\varepsilon\).

I [partitioned the residual event](coupling9/Mass9.lean#L76) after excluding repeated reservations and marked failures. Each probability is over a whole campaign, averaged over the key distribution. I consider only reached requests and live attempts. I count a campaign once, in the first applicable row.

| Probability | Event |
|---|---|
| \(\varepsilon_{\rm rank}\) | The prover publishes on an attempt with successful circle sampling and scan, passing basis, joint and balanced trace tests, and an inactive indicator functional. |
| \(\varepsilon_{\rm stop}\) | In the absence of the first event there is a discrepancy other than two successful publications with differing bytes. This includes a wrong error. |
| \(\varepsilon_{\rm bytes}\) | In the absence of the first two events the prover and model both publish and their bytes differ. |

The [composition](coupling9/ComposeCoupled.lean#L57) assumes the reverse-bits specification and valid inputs. It has no coupling premise. I retain the entire residual in its conclusion. I also [proved zero residual](coupling9/Mass9.lean#L90) under the library contracts and the execution and branch hypotheses below, restricted to unmarked visits. A bound on these discrepancies must account for the adaptive visits together. An estimate for one independent attempt would need a separate argument to cover the campaign.

## The single-attempt implication

For either payment variant I [applied the open-hash version of the attempt theorem](coupling9/Bridge9.lean#L122) to the pinned statement and R3 tape. I derived the public encoding, nonzero words, consecutive noise draws and three column draws from validity and liveness. I used the same hash function for the host and fast paths. For each live attempt I still require [Execution](coupling/Attempt.lean#L42) and [Agreement](coupling/Frames.lean#L59). The former includes material construction, trace state, zero sum and padded replay. The latter identifies the selected branch and matches the published fields to the release log.

I [proved a non-implication](coupling9/Gap9.lean#L22) for the return classification. Fix any live index. If the model rejects there, choose a constant transcript error at every index. Otherwise choose constant rejection. Either sequence satisfies the classification at every index and violates the required response at the live index. These are abstract sequences. I found no non-negligible counterexample involving an execution of the translated prover.

At the wallet boundary I [recovered all 24 state and three auxiliary columns](coupling9/Wallet9.lean) of any well-formed trace from their field values. In [supplied](coupling9/ComposeCoupled.lean#L93) I use the supplied Rust arrays directly, given equality of the public fields and validity of the decoded trace. The wallet calls the [withdrawal builder](wallet/src/local_payment_v2.rs#L516) or the [transfer builder](wallet/src/local_payment_v2.rs#L585) and [returns the statement and trace](wallet/src/local_payment_v2.rs#L643). The pinned prover translation takes the pair as input. The implementations of these builders and the wallet preparation function are outside that translation. The two input hypotheses remain to be derived from successful preparation.

## The scan and the rank tests

For a live attempt after circle sampling, assume the model log equations, the state at slot 203 and the 2,560 bytes absorbed at row 34. I [matched the two hash inputs per block](coupling9/Used9.lean) and [proved the exact result](coupling9/Last9.lean#L99) of the translated query loop. For zero-based block \(k\), the loop checks completion before reading each word. The last check in that block sees \(8k+7\) words. The final block is the first at which these words contain at least 21 distinct indices, or block seven if there is no earlier such block. Completion on the eighth word can therefore consume another block. I obtained the 21 indices in serialised order on success and a transcript error on exhaustion. The advanced state equals the parent digest used at slot 221. In [the overlay](coupling9/stage.py) I strengthened the induction hypotheses of the two pinned loops to retain the stopping test.

The model orders the selected set independently of serialisation. I [identified the permutation](coupling9/Decide9.lean#L21) and [proved invariance of the four joint ranks](coupling9/Joint9.lean) under every permutation of the lines. I reindexed the first 276 rows in three groups of 92 and kept the two coordinates of each remaining pair together.

Let \(B\) be the balanced span, and \(v_j\) the raw observation vector for row \(j\). I [proved](coupling9/Rank9.lean#L49) that the balanced and raw ranks agree exactly when no linear functional on the observations takes the value one on inactive rows and zero on active rows. After a successful circle draw and scan, given matching canonical weights, challenges and queries, [model publication](coupling9/Decide9.lean#L54) is equivalent to acceptance by the translated rank functions together with absence of that functional. A [rank discrepancy](coupling9/Gap9.lean#L59) implies \(v_{1023}\notin B\) by the [functional criterion](coupling8/Rank8.lean) and \(\dim B<h+4d\), with \(h\) the rank of the first 35 coordinates and \(d\) the number of distinct nodes. Exclusion or a probability bound below this rank remains open.

## Verification and settlement

I [interleaved the transaction history](coupling9/Interleave9.lean) with the reservation ledger. For a published proof a supplied state-dependent plan gives the surrounding pool calls and an optional verifier invocation in the same transaction. The invocation must use the published proof bytes. Under the host SHA contract and termination of the invocation, I proved the ordered replay identity between the two lists of pool calls. I recorded the complete batch before the next client action. The client continues from its wire response. The projection retains the key and client view, and discards the internal log and pool state.

The next concrete step is to prove that each live execution reaching row 34 supplies the state at slot 203 and the prescribed payload, for both payment variants. The remaining obligations are the full Rust call order and branch outcomes before and after the scan, including the replay prefix, claims and certificate on both variants, and the derivation of the transaction plan, public settlement observations and common query budget from the pool execution. Overall classical security above 128 bits without grinding also requires the concrete hash bounds and the link to the compiled verifier and pool. I made no changes to on-chain code and took no CU measurements. The limit is 1,300,000 CU for verification and settlement including pool operations in one transaction after proof staging.

## Reproduction and evidence

I checked the [on-chain pin](V2-PIN-5.md) and the [R3 client gate](pin_check8.sh). I used source revision `c1f4423332704ef064cf169f6393bb532592e9c9` on branch `v2-128-coupling9` and Lean 4.36.0-rc2 on BUILD_HOST. The overlay base is `43efee80665356da7e07ca4cbb9617f7f1f01cbc`. I used one scope at a time with MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax zero.

For a replay use the pinned Lean environment with LEAN_BIN_DIR, AENEAS_LEAN, BCHLINK_LIB and PIN5_BASE set as in [COUPLING8](COUPLING8.md). MAIN is the checked PIN-5 tree containing the verifier, prover and pool translations and the prover refinement objects. ATTEMPT contains the [coupling modules](coupling/check.sh) built against that tree. The [audit](coupling9/audit.py) checks the current refinement manifests and the current Contracts7 source, since several historical digests in the first coupling receipts predate those sources. Use a fresh object directory for each package. Set V2 to the absolute path of this documentation directory. Run the following from two empty directories, first in PRIOR and then in the new working directory.

~~~sh
(cd "$PRIOR" && bash "$V2/coupling9/prior.sh")
bash "$V2/coupling9/check.sh"
bash "$V2/coupling9/check.sh" audit
~~~

All [100 retained targets](coupling9/runs.tsv) exited zero with zero swaps. For 82 predecessor checks I measured 309.57 seconds of summed wall time and peak process RSS of 5,681,960 KiB. For 18 focused targets I measured 57.55 seconds and 4,968,372 KiB. The final composition took 2.57 seconds and 4,891,244 KiB. I recorded [390 axiom reports](coupling9/axioms.tsv), including 67 for the focused targets. The exact scan uses the three ordinary Lean axioms. The composition also depends on 36 external declarations for hashing and translated library operations. No retained report contains a proof placeholder or compiler evaluation axiom.

In two development runs of Bridge9 I reached the internal Lean memory limit. I abstracted the classification over the inputs and used the symbolic list indexing identity for the 8,246 draws. The replacement took 3.61 seconds and 4,896,332 KiB with the same cap. For Last9 I exposed the definition of the stopping index and gave its argument explicitly after a heartbeat timeout. An earlier local notation in Used9 captured an implicit argument. The axiom check detected the resulting placeholder and I used explicit log and attempt arguments. I retained the [resource diagnostics](coupling9/diagnostics.tsv).

| Evidence | SHA-256 |
|---|---|
| ComposeCoupled.lean | `27915a17b42e03acf78c2929536f92b19d90f54db6693cd176906c0021e25bd9` |
| runs.tsv | `646c682b6f8655582d227f839bce2aae2f0cfd8cddb7983021135f950f310015` |
| axioms.tsv | `d8e87dffe891b8916de33f3a24aa484cb8057d5705f8e3e603e05b97cac6e454` |
