# Allocation and the client comparison

I extracted the [worker constructor](clientproof4/ClientConstructor.lean) separately because the frozen client translation contains the worker type and the shared table constructor alone. I added a call to the existing Rust constructor in a scratch copy of the pinned source and compiled the emitted definition against the frozen client types and functions.

The private helper accepts `SharedLoPoints::new(0)` in a release build. The positive length test at [line 241](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L241) is a debug assertion and the range is empty. I proved the zero case in Lean. The [worker](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L2080) takes no arguments and requests 1,024 points. I proved by [induction over the loop](clientproof4/ClientTable.lean) that every successful call stores exactly the requested number of points. Both the length field and the vector length are therefore 1,024 for every worker returned by the constructor.

In [CLIENTPROOF3](clientproof3/ConstructedBound15.lean) the scheduler could supply an arbitrary allocation for each phase and ticket. I specialised the [comparison](clientproof4/AllocatedBound15.lean) to fresh workers after successful construction. I proved [uniqueness and an equivalence](clientproof4/ClientAllocation.lean) between readiness in this case and the remaining conditions on reached jobs. Each full range must succeed, each active ticket must return the same bytes after a reset and each inactive ticket must retain the subtree buffer length. Successful allocation remains a condition of this specialisation. I have not proved total allocation or independence for reused workers.

## The public request

I proved that both builders return the same statement as a separate calculation from the public payment, live snapshot, lane and checkpoint sequence. I first proved equality of the pair digest written into the trace and the digest computed directly from the public commitments and occupancy bit. I then identified the [result of the public append](clientproof4/ClientAfter.lean) in the returned statement. I specialised the [two encoders](clientproof4/public.py) to the joint imports and proved [equality of all 2,037 bytes](clientproof4/ClientPublic.lean).

The old byte premise cannot follow from private input validity alone. For example, changing the output lane to 8 preserves private validity. The builder copies the lane, whereas the public encoder masks the first nullifier limb with 7 at byte offset 324. The [new comparison](clientproof4/RequestBound15.lean) requires the arguments to refer to the same public fields as the request and the advertised next tree to agree with a public append. The latter condition refers only to the request. I derive success of the append for matching fields, so an unsuccessful append cannot satisfy the condition vacuously in this comparison.

## Conservation and the remaining rows

I proved that the translated builder writes the input, payment and their difference to row 1,014 and repeats the difference beside the change on row 1,015. In the [induction over the difference bits](clientproof4/ClientDifference.lean) I tracked the first 16 bits in the first row and the remaining 14 in the second. I proved that the occupancy write and the late append preserve both rows. For a natural number \(x\), the sum of its low \(n\) bits with their binary weights is \(x-2^n\lfloor x/2^n\rfloor\). Since the difference is below \(2^{30}\), I obtained the [conservation equations](clientproof4/ClientConservation.lean) and equality of the two copies of the difference at link 14, numbering from zero.

I reduced the previous 769 rows to [at most 717](clientproof4/ClientFamilies.lean). In each of 57 blocks I retain the seven Poseidon lanes at offsets 0 to 10 and the payment lanes at offsets 0 and 12. At offset 11 I retain only the three packed digest lanes for up to six blocks. I also retain six lanes on each of the 24 path rows and the amount lanes on rows 1,008, 1,010 and 1,012, including the public amount on withdrawal. The [comparison](clientproof4/FamilyBound15.lean) still requires these equations and equality at the enabled endpoints among the other 137 links.

## Hash buffers and reduction

For both commitment ranges I proved [independence of the old contents](clientproof4/buffers.py) of the block hashes and subtree hashes. Their lengths must match. At every iteration of a leaf loop the initial segment ending just before the next write agrees. At the end all hashes agree. The other two phases' leaf arrays may differ arbitrarily.

I proved [success of leaf hashing](clientproof4/leaves.py) for any starting index, with 512 bytes available per C1 leaf and 160 per C2 or active folded leaf. The inactive folded branch requires no leaf bytes. For the [binary reduction](clientproof4/ClientReduce.lean) I bounded both reads at step (i) by the available length, since the indices are (2i) and (2i+1). Each write preserves length. I used this invariant for [all eight levels](clientproof4/ClientLevels.lean) and proved [success of the four subtree reductions](clientproof4/ClientProgress.lean) in a block with 1,024 hashes, a 256 element subtree buffer and room for 128 output bytes. These statements require that each hash call return a digest.

## The scheduled comparison

I proved [the two buffer lengths](clientproof4/ClientWidths.lean) for each returned worker. For [C1 and C2](clientproof4/ranges.py) and [folded ranges](clientproof4/ClientFoldRange.lean) I proved that every prefix succeeds and preserves those lengths and the shared table, subject to the following conditions.

* The submitted data have length 131,072, 49,152 and 12,288 bytes respectively. I used the decoding results from CLIENTPROOF3.
* On each reached commitment block, domain construction and the evaluation and packing loop succeed and supply enough leaf bytes. On the first 2,048 folded subtrees I require the corresponding evaluation of the three channels and the packing of at least 40,960 bytes. The other 6,144 folded subtrees need no evaluation premise.

I instantiated the hash calls with the same function as in the [comparison](clientproof4/ClientScheduled.lean). I proved success of all hash calls in this model. I derived the length requirement for every inactive ticket. For each active ticket I reset the block and subtree hashes and discarded the unused leaf arrays. I still require equal output on resetting the domain, channels, evaluation workspace and current leaf bytes. The [new job condition](clientproof4/ClientReady.lean) quantifies over successful session submissions and all corresponding full outputs. I proved full output existence from the conditions above.

I separated both translated computations at the call to `deterministic_spend_fixture`. I checked [both factorisations](clientproof4/resume.py) against the original definitions under the common hash. I used the [equal prefix](clientproof3/prefix.py) on the actual public bytes and proved agreement on failure and divergence in that prefix. For each of the eight seeds and every plan I proved [conditional equality](clientproof4/ClientAttempt.lean) with the sequential attempt. For successful prefixes I still require equality from secret construction onward, including the commitment results, error exits, openings and returned bytes. This condition refers to the two extracted continuations and has no disk or plan argument.

I then removed the first condition. I proved [all three packed lengths](clientproof4/ClientSubmission.lean) on successful return of the actual session calls, including both branches of the payment match. For folded jobs I used the successful return from the coefficient packer to prove the length of the output without assuming a minimum input length. In [SubmittedBound15](clientproof4/SubmittedBound15.lean) I combined the [remaining evaluation and independence conditions](clientproof4/tasks.py) with the public statement, trace and seeded results above. I retained the durable storage contract, publication and callbacks, the two successful sequential table allocations and the request budget. I retained the comparison bound
\[
620901/10^{45} + 2^{-211} + \mathrm{discrepancy}.
\]
I count the small failure terms in the failure event.

Target not yet established. In addition to the remaining input, trace and execution conditions, I need the [discrepancy and shared-read bounds](COUPLING15.md#outstanding-work), the connection to the executing wallet and justification of the concrete hash and compiled implementation. I made no new security estimate or CU measurement. The objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement including pool operations in one transaction after staging.

## Sources and measurements

I worked on `v2-128-clientproof4` from `eaa108ba694`. I ran the full-tree [PIN-5](V2-PIN-5.md) and [PIN-5R5](V2-PIN-5R5.md) checks and obtained 38 of 38 and 10 of 10 respectively. The translation hashes begin with `323ccaad` for the verifier, `6dd16b61` for the prover, `5b6689ea` for the pool and `dd53cea7` for the client. I used the same external templates and definitions as in CLIENTPROOF3. I made no release or on-chain changes.

For the worker constructor I checked the [candidate source hashes](xclient/candidate.sha256) before applying the [additional extraction root](clientproof4/root.py). I obtained `0483b3c21ae59cc4005e86cb34092493e9053be50001c66ca641510365a737a3` for the supplemental `Funs.lean`. I compared the constructor definition byte for byte and verified the [four output hashes](clientproof4/raw.sha256). I imported only the constructor definition from this extraction. The reconstruction base remains `43efee80665356da7e07ca4cbb9617f7f1f01cbc`.

I measured the following commands on BUILD_HOST. The first three rows refer to the [extraction](clientproof4/emit.sh) at `60380bb91dd`. For the [127 Lean targets](clientproof4/runs.tsv) I measured 338.79 seconds of summed wall time and peak process RSS of 5,101,968 KiB. The 40 new targets account for 80.50 seconds and a peak of 4,760,988 KiB. I compiled each package in a fresh object directory and ran each target with a 6 GiB high threshold, an 8 GiB limit and swap disabled.

| Target | Exit | Wall seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| versions | 0 | 0.26 | 87,244 | 0 |
| charon | 0 | 51.98 | 774,444 | 0 |
| aeneas | 0 | 0.96 | 127,212 | 0 |
| ClientConstructor | 0 | 1.22 | 2,723,984 | 0 |
| ClientPublic | 0 | 1.63 | 4,712,572 | 0 |
| ClientFamilies | 0 | 3.24 | 4,734,776 | 0 |
| ClientLeafHash | 0 | 2.35 | 4,718,132 | 0 |
| ClientRanges | 0 | 1.83 | 4,710,008 | 0 |
| ClientScheduled | 0 | 2.03 | 4,716,264 | 0 |
| ClientResume | 0 | 2.79 | 4,741,616 | 0 |
| ClientSubmission | 0 | 2.80 | 4,720,648 | 0 |
| SubmittedBound15 | 0 | 2.89 | 4,750,112 | 0 |
| AuditClientFour | 0 | 1.63 | 4,706,284 | 0 |

I excluded development attempts from the sums. I stopped an earlier `ClientResume` run after 38.90 seconds at 7,033,764 KiB RSS with zero swaps and exit 143. The source hash was `36cf1f9eae5548d6c308e13773618d07e28a38e111136330c25f1152279b8e35`. I restricted reassociation of monadic calls to the prefix and unfolded the extracted continuation separately. I kept the memory limits unchanged.

Of [124 public theorem reports from `#print axioms`](clientproof4/axioms.tsv), 76 use at most propositional extensionality, classical choice and quotient soundness. For `V2.Coupling.Fifteen.submittedComparison` I obtained the same 74 additional declarations as for the CLIENTPROOF3 comparison. I found no `sorryAx`.

### Reproduction

For the supplemental extraction use a clean export of the folded workspace at `56d067d9485` with the [PIN-5 tools](pin5/versions.txt). Set `ASPIS_TOOLS_BIN` and `LEAN_BIN_DIR` as in [XCLIENT](XCLIENT.md). Use a separate output directory and private Cargo cache. Run the following from the repository root on BUILD_HOST, with unused directories outside the checkout.

```sh
set -eo pipefail
mkdir "$EXPORT"
git archive 56d067d9485 Cargo.toml Cargo.lock crates programs xtask \
    history/probes/poseidon-pair-probe/program v2-browser-wallet v2-wallet-service \
    docs/v2-128/{hardening,indexer,pin8,pin9,pin10,pin5,extract,coupling14,xclient,pin11} |
    tar -xf - -C "$EXPORT"
bash docs/v2-128/clientproof4/emit.sh "$EXPORT" "$EMISSION" "$CACHE"
```

I ran [check.sh](clientproof4/check.sh) with `--check` from an empty directory after collecting the run receipts. I obtained matching source hashes for all targets, including the generated audit. Use the checkout containing the receipts and set `PIN5_BASE` to the matching package containing the prover source. For compilation omit `--check` in a fresh directory and set `COUPLING15`, `MAIN`, `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as in [CLIENTPROOF3](clientproof3/check.sh). I compiled the targets incrementally, then ran the joint audit once.
