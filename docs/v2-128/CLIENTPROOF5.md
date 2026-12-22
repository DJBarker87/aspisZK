# The client trace and worker domains

I specialised the [submitted comparison](clientproof4/SubmittedBound15.lean) to both payment builders on [PIN-5](V2-PIN-5.md). I proved the path and amount equations for every invocation of their writers and removed dependence on the previous block domain from all three worker phases. The comparison remains conditional. The distinction between a successful submission and a successful worker call matters here because the translated worker calls external functions whose types allow failure.

| Premise | [Previous comparison](CLIENTPROOF4.md) | Current comparison |
|---|---|---|
| Rows with outstanding equations | At most 717 | At most 690, all in the 57 permutation blocks |
| Copy indices before testing enablement | 137 | 133 |
| Equality of ticket output after resetting buffers | Domain, channels, evaluation workspace and current leaf bytes | Channels, evaluation workspace and current leaf bytes |
| Successful worker computation | Domain filling, evaluation and packing | Reversal calls after a successful first submission, then evaluation and packing after filling |
| Equality after the common prefix | All secret inputs | Nonzero inputs except when both constructors stop with the same error or both diverge |

## Trace writers

At path step \(i<24\) I tracked the selector at row \(913+4i\) and the ten words beside it. I proved that the selector is binary and that these words agree with the selected half of the next row. The [induction over the path writer](clientproof5/PathWriter.lean) keeps the earlier steps intact. I used the [writer schedule](clientproof5/schedule.py) to carry that invariant through the lower and upper paths, the output writes, the balance and occupancy writes and the final append. The first selector agrees with the slot recorded at row 1,017.

For each [amount](clientproof5/AmountWriter.lean) I tracked the value, its thirty bits in three groups of ten and the two unused words required to be zero. I used the bound on each value to reconstruct it from its bits. For a withdrawal I also identified the payment with the public amount using equality of the request fields. I applied the [two families of equations](clientproof5/WriterEquations.lean) at the scheduled rows. The [copy argument](clientproof5/WriterBridge.lean) covers all three amount links, numbered 11 to 13, and the slot link, numbered 16. I retained the previous result for link 14.

The remaining row count is \(57(11+1)+6=690\) at most. In each block I still require the Poseidon equations at offsets 0 through 10 and the payment equations at offsets 0 and 12. Offset 0 counts once. Up to six blocks also need digest equations at offset 11. The outstanding [links](d1sound/Base.lean#L71) have indices 0 through 10, 15 and 17 through 137, subject to enablement. They include the state and rate copies, the pair occupancy bit, append and authentication path links and the two salt derivations. The path equations alone do not identify the words with the inputs and outputs of the adjoining permutations.

## Worker evaluation

I proved that successful [construction](clientproof5/DomainShape.lean) gives two vectors of length 1,024 and eight vectors of lengths \(1024/2^{j+1}\) for \(0\le j<8\). For two domains with those dimensions I followed [the two loops](clientproof5/DomainFill.lean) from arbitrary initial contents. At each step I compared the prefixes already written and checked the lengths needed for the next read or write. With a common table of 1,024 points and a common starting index I obtained [equality of the entire result](clientproof5/DomainReset.lean), including failure and divergence. On success the returned domains still have those dimensions.

I proved that the [encoding loops](clientproof5/domain.py) preserve the filled domain and that a successful range yields the same output after replacing its initial domain. Inactive folded steps preserve the previous domain. I used the dimensions at the end of a successful prefix to [replace the domain for the next ticket](clientproof5/DomainJobs.lean). This argument does not require equality of the two final scratch records.

For a correctly sized domain and table, filling succeeds exactly when the external 32-bit reversal returns a word. The [folded offsets](clientproof5/BlockOffset.lean) agree with the commitment offsets \(1024i\) for \(0\le i<2048\). From successful C1 evaluation I derived [the necessary calls](clientproof5/WorkerBoundary.lean) at all those offsets and the byte reversals at \(2j,2j+1\) for \(0\le j<128\). I proved [equivalence](clientproof5/evaluation.py) between the previous evaluation condition with the domain reset removed and the last two worker conditions in the table, given successful construction. In particular, I used no additional totality assumption. The [external declarations](xclient/raw/AspisV2Client/FunsExternal_Template.lean#L117) give result types alone. The worker constructor does not call every reversal needed later.

## Secret construction and errors

I proved [agreement on assertion failure](clientproof5/SecretChecks.lean) if the nonce, field mask entropy or leaf salt seed is zero. For nonzero inputs I proved [agreement on matching errors and divergence](clientproof5/SecretExit.lean) at either of the two calls to wrap secret bytes, including a successful first call followed by an error at the second.

The two translations have distinct external declarations for the wrapping operation. The client calls it [first on the field mask entropy](xclient/raw/AspisV2Client/Funs.lean#L4528). In the reconstructed packages the declarations occur in `AspisV2Client/FunsExternal.lean` at line 390 and `AspisV2Prover/FunsExternal.lean` at line 263. Neither declaration relates the two results.

I proved a conditional obstruction. Suppose public encoding and the common prefix succeed with nonzero inputs. If the client diverges on the first wrap and the sequential prover returns an assertion failure there, no client session submits work. All the worker conditions then hold, while the [continuations differ](clientproof5/ExternalResults.lean). I proved this implication also for the final worker and continuation conditions. I have no evidence of those outcomes in executing Rust. A derivation of equality must account for the external results as well as the submitted computations. I assigned no probability to this example.

## Remaining premises

Target not yet established. In addition to the row, copy and worker obligations above, I still require agreement after successful secret construction and on unmatched exits, including commitments, openings, returned proof bytes and errors. I retained private input validity, matching public fields and the next tree, successful worker and sequential table allocations, durable storage, the publication condition on the callbacks and the request budget. The conditional bound remains \(620901/10^{45}+2^{-211}+\mathrm{discrepancy}\). I kept the small terms in the failure event. I have no bound here on the discrepancy. The [remaining coupling work](COUPLING15.md#outstanding-work) includes identification of the model draws, the opening and certificate equations, runtime reads and rollback, the concrete hash argument and correspondence with the compiled programs. The objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement including pool operations in one transaction after staging. I made no new CU measurement or security estimate.

## Sources and measurements

I started at `c320032ac9b` on `v2-128-clientproof5`. I obtained 38 of 38 checks for PIN-5 and 10 of 10 for PIN-5R5. The translation hashes begin with `323ccaad`, `6dd16b61`, `5b6689ea` and `dd53cea7` for the verifier, prover, pool and client respectively. I retained the source overlays on `43efee80665356da7e07ca4cbb9617f7f1f01cbc` and the [supplemental worker definition](clientproof4/ClientConstructor.lean). I changed no on-chain code.

I compiled the dependencies and focused targets on BUILD_HOST in separate fresh object directories for each package. Each Lean process ran with one thread, a 6 GiB high threshold, an 8 GiB cap and swap disabled. For the [158 successful runs](clientproof5/runs.tsv) I measured 422.30 seconds of summed wall time and a peak process RSS of 5,102,868 KiB. The 32 new targets took 90.17 seconds in total. All exited with status zero and zero swaps. The receipts exclude development attempts. I stopped an earlier encoder induction after an unsuccessful attempt to unpack a whole loop step. I reassociated the binds before following the calls within each iteration.

| Target | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| WriterBridge | 0 | 3.50 | 4,743,700 | 0 |
| DomainShape | 0 | 19.84 | 4,725,884 | 0 |
| DomainJobs | 0 | 1.81 | 4,718,200 | 0 |
| EncodedJobs | 0 | 1.95 | 4,717,380 | 0 |
| SecretExit | 0 | 1.96 | 4,739,876 | 0 |
| ClientFiveBound15 | 0 | 3.04 | 4,767,456 | 0 |
| AuditClientFive | 0 | 1.67 | 4,722,476 | 0 |

I obtained [130 public theorem reports](clientproof5/axioms.tsv) from `#print axioms`. Of these, 83 use at most propositional extensionality, classical choice and quotient soundness. For `V2.Coupling.Fifteen.clientFive` in the generated `ClientFiveBound15.lean` I obtained exactly the same 74 additional declarations as for the submitted comparison. I found no `sorryAx`.

I regenerated the sources in an empty directory with [check.sh](clientproof5/check.sh) and verified every recorded source hash, including the joint audit. To reproduce this check, set `PIN5_BASE` as in [CLIENTPROOF4](CLIENTPROOF4.md#reproduction) and run `bash "$V2/clientproof5/check.sh" --check` from an empty directory, with `V2` pointing to `docs/v2-128`. For compilation use another empty directory, set `COUPLING15`, `MAIN`, `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as in CLIENTPROOF4 and omit `--check`.
