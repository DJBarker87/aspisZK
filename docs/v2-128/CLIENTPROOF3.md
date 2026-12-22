# From payment inputs to the client comparison

I proved successful trace construction for both payment variants, including the late append. For every input satisfying the [private and public input conditions](clientproof3/ClientOutputs.lean), the [translated builder](clientproof3/ClientBuild.lean) returns a statement and a trace with 27 columns of length 1,024. Every word is less than \(2^{31}-1\).

## The comparison before and after construction

In the [previous comparison](clientproof2/ClientBound15.lean) I supplied a trace and a statement for each request. I assumed that the builder returned those values, that the columns had the required lengths and bounds and that the decoded trace satisfied the payment relation.

In the [new comparison](clientproof3/ConstructedBound15.lean) I take the statement and trace from the successful call. I derive the column conditions and reduce the payment relation to the remaining row equations and equalities between the words at the ends of enabled copy links. With those and the other premises below, I obtain the same upper bound on the distance between the joint distributions of the key and the view, \(620901/10^{45}+2^{-211}+\mathrm{discrepancy}\).

I defined validity on the arguments to the private builder. A public payment alone leaves the private opening unspecified. I require the [public field conditions](clientproof3/ClientValidation.lean), a positive payment, an input below \(2^{30}\) and equality of the input with the sum of payment, change and fee in the natural numbers. I derive both checked additions from this equality. The [opening](clientproof3/ClientOpening.lean) includes canonical words, the choice of an occupied slot, the note and nullifier equations and the path to the anchor through 20 local and three upper levels. I use the D1 salt equations for change and, on transfer, for the recipient. The [live snapshot conditions](clientproof3/ClientSnapshot.lean) include space for one append, equality of sequence and index, and the prescribed empty nodes.

These are conditions on the data. I derive the writer calls and their bounds in the order in which the builders execute them. Neither pinned builder calls the separate sentinel writer at row 1,019. The builder copies the output lane and checkpoint sequence. I retain the premise that the returned statement encodes to the public bytes of the request.

## Final trace

I proved by [induction over writes](clientproof3/frame.py) that the late append preserves the 24 state columns from row 912 onwards. In particular the two entries at row 1,017 still encode occupancy and slot selection. I used their values in the [B3 equations](clientproof3/ClientB3.lean), including the implication from selection of the second slot to its occupancy.

I proved all 31 lanes on [255 rows](clientproof3/ClientRows.lean). The other 769 rows comprise offsets 0 to 12 of the first 57 blocks, the 24 path rows and rows 1,008, 1,010, 1,012 and 1,014. For the [138 copy links](clientproof3/ClientCopies.lean) I checked equal widths and the row and column bounds on the link table. I proved equality of the two polynomial evaluations from equality of the corresponding words. I still need the writer equations for those 769 rows and word equality at every enabled pair of endpoints. I used no enumeration of trace cells.

## Workers and seeded attempts

For the 32 active folded tickets I proved [equality of the returned bytes](clientproof3/ClientFolded.lean) on replacing the subtree buffer by any buffer of the same length. The two commitment leaf buffers and block leaves may also differ. The shared table, domain, channels, evaluation workspace and folded leaf buffer must agree. I still need independence from previous writes to the latter four fields and the active replay results for the first and second commitments. The [inactive result](clientproof2/Folded.lean) covers the remaining 96 folded tickets.

I also proved a [limitation of the allocation model](clientproof3/ClientReplay.lean). Given a successful first submission from the session, changing the initial table length to zero makes readiness false and gives the divergence constructor for every schedule. The allocation type permits this change. The [Rust constructor](../../crates/aspis-r1-cost-probe/src/f5w24_prover.rs#L2080) requests the full table. To remove readiness I need to connect its allocation to the model and prove successful evaluation, hashing and reduction on each reached job.

I proved [serialization](clientproof3/encode.py) followed by [successful decoding](clientproof3/decode.py) for arbitrary C1 and C2 coefficient arrays and for a folded coefficient slice with at least 256 entries. The respective byte lengths are 131,072, 49,152 and 12,288. I used the translated coefficient packers and an induction on the byte position. Equality of the decoded coefficients with the sequential prover's inputs remains open.

For each of the eight retry indices I compared the [translated computations](clientproof3/prefix.py) from successful public encoding up to the construction of the attempt secrets. With the same hash I proved equality of the statement digest, mask nonce, 81 context bytes, binding and both entropy inputs. I still assume equality of the complete full-range client result with the seeded sequential attempt, including errors and the returned proof bytes.

## Remaining premises and security

I keep the [durable storage contract](clientproof2/Durable.lean), the publication and callback contracts, successful construction of the two shared tables of lengths 1,024 and 256 and the request budget. The worker and prefix results above are separate from the composed comparison. I have retained its readiness and sequential equality premises.

Target not yet established. In addition to the open trace and execution obligations, I need the [discrepancy and shared-read bounds](COUPLING15.md#outstanding-work), the connection to the executing wallet and justification of the concrete hash and compiled implementation. I retain the existing failure terms. I made no new security estimate or CU measurement. The objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement including pool operations in one transaction after staging.

## Where this comes from

I used branch `v2-128-clientproof3` at `4385026adc6`. The full-tree gates passed 38 of 38 checks for [PIN-5](V2-PIN-5.md) and 10 of 10 for [PIN-5R5](V2-PIN-5R5.md). The translation hashes begin with `323ccaad` for the verifier, `6dd16b61` for the prover, `5b6689ea` for the pool and `dd53cea7` for the client. I supplied definitions for [two Option operations](clientproof3/options.py) and the [owning array iterator](clientproof3/iterator.py) in fresh copies of the client library templates. I kept the translated functions unchanged.

All [88 focused runs](clientproof3/runs.tsv) exited zero with zero reported swaps. I measured 252.89 seconds of summed wall time and peak process RSS of 5,101,912 KiB. The 28 new targets account for 76.23 seconds and a peak of 4,737,340 KiB. The table below includes the final audit.

| Target | Exit | Wall time in seconds | Peak RSS in KiB | Swaps |
|---|---:|---:|---:|---:|
| ClientBuild | 0 | 1.99 | 4,708,312 | 0 |
| ClientRows | 0 | 4.21 | 4,737,340 | 0 |
| ClientCopies | 0 | 1.75 | 4,699,696 | 0 |
| ClientReplay | 0 | 1.76 | 4,673,080 | 0 |
| ClientJobs | 0 | 2.18 | 4,701,060 | 0 |
| ClientPrefix | 0 | 1.95 | 4,690,892 | 0 |
| ConstructedBound15 | 0 | 2.74 | 4,724,704 | 0 |
| AuditClientThree | 0 | 1.68 | 4,692,836 | 0 |

Of [114 reports from `#print axioms`](clientproof3/axioms.tsv), 106 use at most propositional extensionality, classical choice and quotient soundness. These include the builder, conditional trace validity, all three job formats and the seeded prefix. The composed comparison also references 74 external declarations. I found no `sorryAx`.

I ran [check.sh](clientproof3/check.sh) with `--check` from an empty directory on BUILD_HOST to reconstruct and verify the sources. Set `PIN5_BASE` to the matching package containing the prover source. For the focused compilations omit `--check` and supply `COUPLING15`, `MAIN`, `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as in the [previous build](clientproof2/check.sh). Each package has its own object directory. Each target runs under a 6 GiB high threshold, an 8 GiB maximum and a zero swap limit.
