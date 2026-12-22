# Comparing the seeded wallet with the balanced payment model

Target not yet established. For the [R3 payment observation](COUPLING13.md#what-leaves-the-wallet) I proved a conditional bound on statistical distance. For an empty reservation store and a client with \(2^{20}\) payment slots, I obtained

\[
  620901/10^{45} + 2^{-211} + \delta .
\]

Here \(\delta\) is the probability that private sampling succeeds throughout the model run and at least one visited payment fails the branch or byte comparison below. I have no bound on this probability. The negative base-two logarithm of the sum of the first two terms is about 130.24276. This figure excludes \(\delta\) and concerns privacy alone. The overall objective remains more than 128 bits of classical security without grinding and at most 1,300,000 CU for verification and settlement, including pool operations, in one transaction after staging.

## The common experiment

I fixed a family of payments and witnesses conditional on a retained key. The client can ask for payments and oracle replies in any order allowed by its budget. For each key I use a uniform table of oracle replies and an independent vector of uniform 32-byte masters, with one master per request. The table must contain all reachable inputs and every retry key. Both runs use the same table and masters. The client receives the successful attempt index and proof bytes, or the final error. Timing, delivery and operational failures are outside this comparison.

In [the wallet bound](coupling14/Client14.lean) I used the [balanced model inequality](coupling12/Model12.lean) as a premise for a client with one extra bit of memory. This client makes the original requests, remembers whether any result was a private sampling failure and returns a special mark in that case. I proved that the public simulator never sets the bit. On the model side I identified the marked output with the original output whenever sampling succeeded throughout.

For a randomised binary test, assign the mark first the value zero and then the value one. The acceptance probability for any continuation on the marked runs lies between these two probabilities. The simulator gives the same probability for both tests. I [proved](coupling14/Marked14.lean) that the original distance allowance therefore suffices for arbitrary wallet behaviour on those runs. I add the probability of repeated seeds and the probability of disagreement on unmarked runs by the union bound. No independence between these events is needed.

The model premise applies to the particular requests, enumeration, expansion order and oracle domain of the comparison. I used the balanced guard and [generated the read schedule](coupling14/stage.py) from the pinned online definitions. I proved the [adaptive comparison](coupling14/Adaptive14.lean) by induction on the client. To instantiate the premise directly from [COUPLING12](COUPLING12.md), one must identify the requests with its normalised valid witnesses, equate the complete log with its stopped evaluation, and transport the uniform table to a domain covering the wallet reads. I have not checked this identification between the two Lean packages.

## What a seeded attempt must compute

For each live attempt I used the [translated driver calculation](COUPLING13.md#the-translated-attempt-and-its-publication). Write \(B_i\) for the computation up to the certificate call and \(C\) for that call, both with the same oracle and public statement. Suppose the two point tables were constructed successfully. For model bytes \(w\) and winning index \(i\), I [proved both implications](coupling14/Return14.lean) between a matching translated return and the conjunction of three conditions.

1. Each earlier attempt returns `Rejected` from its prefix computation or from the certificate call after a successful prefix.
2. The computation \(B_i\) returns a buffer and ranks, and its bytes equal the first 64,472 bytes of \(w\).
3. Applying \(C\) to a vector made directly from those model bytes succeeds, and the bytes after offset 64,472 equal the remaining bytes of \(w\).

To obtain the third condition I used injectivity of conversion from translated bytes to octets. Equal prefixes give equal slices for the certificate call, independently of how the prover constructed the vector. The two writes preserve the prefix and occupy the last 480 and 420 bytes respectively. For a live attempt with a failed scan the required error is `Transcript`. On exhaustion all eight attempts must reject.

I [proved the balanced form of the bridge](coupling14/Bridge14.lean) for an arbitrary layout relation. Given the single-attempt classification, the three live conditions for rejection, scan failure and emission are equivalent to the reverse implications from each translated return to the balanced decision and, on success, equality of the published bytes. Taking the layout from [the single-attempt refinement](coupling/Attempt.lean#L76-L85) gives the classification used in [COUPLING9](coupling9/Bridge9.lean#L122-L132). The [frame equalities](coupling/Frames.lean#L34-L54) suffice for the byte equality.

There are two distinct premises in that earlier bridge. To get the classification one needs the [execution equations](coupling/Attempt.lean#L42-L57) for mask construction, the noised state, terminal calculation, sum and replay. To get the decision and bytes one also needs agreement on the same oracle history. In particular, a correct layout allows different coefficients, challenges, openings and paths. The [countermodel](coupling9/Gap9.lean#L20-L39) separates the logical implications for the earlier decision rule. It concerns abstract returns. I found no non-negligible wallet counterexample.

The [PROVER14 calculation](PROVER14.md) fixes one withdrawal prefix and verifies the certificate on that prefix. It also checks 13,977 counter equations. It leaves the construction of that prefix open even for the recorded withdrawal. To bound \(\delta\) for canonical inputs I still need to relate the seeded masked arithmetic to the model through the circle draws, query scan and balanced ranks, justify all early exits, and establish the two byte conditions for both variants. I have no basis for assigning those discrepancies to an event below \(2^{-128}\).

## Which builder operations are translated

I [compared the R3 definitions with the three pinned translations](coupling14/inventory.tsv). The numbers in the last three columns are declaration lines in the corresponding `Funs.lean`. A dash means I found no definition under that name. The two copies of each Rust driver function have separate entries.

For \(p=2^{31}-1\), I [proved](coupling14/Canonical14.lean) by induction on the translated pool decoder that every word of a successfully decoded digest is less than \(p\). For a canonical digest the lane is the low byte of the first word masked with 7. In the prover translation I [traced successful statement encoding](coupling14/Input14.lean) through the payment validator. The asset is less than \(p\), the anchor, nullifier, change and any transfer recipient are canonical, and the fee is less than \(2^{30}\). A withdrawal amount is positive and less than \(2^{30}\). Successful transition validation separately implies that the live sequence equals the next pair index and is less than \(2^{20}\).

The R3 entry points in `v2-browser-wallet/src/local_payment_v2.rs` at lines 119, 215 and 370 lie outside the translations. This includes conversion of JSON values, recovery of private inputs and paths, and selection of the live tree. I use the integer values after Rust conversion. The pool decoder theorem concerns the translated decoder. It gives no equality with the browser parser.

In `crates/aspis-statement/src/pool_v1/f5w24_trace.rs` the common and late append builders start at lines 273 and 342. The transfer and withdrawal builders start at 378 and 442. These functions and the permutation, sponge, node, path, amount and occupancy writes at lines 65–263 are absent. The translated prover takes an existing trace, reads its columns and applies hiding noise. The verifier's statement constructor at line 50080 of its translation builds public data. The remaining [canonical trace argument](COUPLING13.md#canonical-inputs) thus requires the correspondence of these Rust writes to the logical rows, including the supplied lane, frontier and checkpoint. The digest used for reservation also requires equality of the encoded public bytes with the request bytes.

## Reservations and parallel execution

On the successful browser storage path I [modelled the append file](coupling14/Reserve14.lean) as an ordered list of 80-byte records. The first 64 bytes identify the statement digest and seed. The checksum covers those bytes and the eight-byte little-endian record number. I proved that rescanning after an append yields exactly the new key followed by the previous keys in reverse chronological order. The comparison with the logical ledger preserves duplicate refusal before the trial, every retry, the result and the final key list. Each payment adds at most eight records.

Starting empty, a refusal for a repeated pair implies repetition among the \(8\cdot 2^{20}\) potential seeds. I reused the [all-slot calculation](coupling7/RetryLaw.lean) and [birthday bound](coupling7/Charge.lean) to charge less than \(2^{-211}\), including unused attempts. The file model assumes successful exclusive access and flushed writes. The [R3 implementation](pin8/nonce.js) also handles legacy records, interrupted writes and recovery. The browser file operations, the CLI store and the entropy source are outside the translation.

I [proved](coupling14/Worker14.lean) that each byte of each 262,144-byte buffer has a unique assigned ticket. The three phases have 128, 64 and 128 tickets, with 16, 32 and 64 units per ticket. If each range supplies the sequential bytes for the same job and salt, any complete order of writes gives the sequential buffer. Induction on the session then gives the same trial result for every such order. I [lifted this equality](coupling14/Parallel14.lean) to random schedules that can depend on the request, seed and file, including the final receipt and subsequent adaptive requests.

This uses the contract that a session supplied with sequential buffers gives the translated trial. In `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` the range functions at lines 2223–2350, session code at 2419–2790 and wallet wrapper at 2819–2894 lie outside the translation. The contract also requires complete worker delivery and correct packing. In the earlier [R3 parity test](pin8/parity.json) the reference, CLI and Chromium runs with 1, 2, 4 and 8 threads agreed on all 65,372 bytes for one synthetic transfer. This measurement does not establish the range or session contract for arbitrary inputs.

## Reads through settlement

I [combined the invocation and campaign bounds](coupling14/Campaign14.lean) under the adopted SDK and oracle assumptions. Let \(q\) count initial reads, \(m\) count committed spend invocations and all attempts in rolled-back transactions, \(c\) count additional terminating verifier calls and \(b\) count all other shared reads. The final history has length at most \(q+1373m+1369c+b\). I kept the order and multiplicity of requests, including repeated binding inputs. I proved that the pool read history remains a sublist of the combined history and retained the funds relation for committed effects. The four reads beyond the verifier allowance cover two bindings, the carrier and the marker seed.

For \(N=2^{20}\), one sufficient allocation has \(q\le2^{96}\), \(m\le N\), \(c\le2N\), at most \(N\) wallet calls and at most \(N\) ordinary store openings. Starting empty, checksumming appends and rescanning on every open costs at most \(8N(1+N)\) reads. This leaves \(260044098N\) other reads within \(2^{96}+1369N+2^{28}N\). I proved the allocation as an inequality. It requires a complete pre-rollback journal, faithful replies and a count of the remaining reads, including SDK operations and any recovery checks. A limit on successful payments alone gives no bound on \(m\). I have no runtime derivation of these journal and budget premises.

## Where this comes from

I used branch `v2-128-coupling14` at `2e27380c927` with [V2-PIN-5](V2-PIN-5.md) and [the R3 overlay](V2-PIN-5R3.md). Both pin checks passed. The verifier, prover and pool translation hashes begin with `323ccaad`, `6dd16b61` and `5b6689ea`. I changed no program or wallet code and made no new CU measurement.

I checked [43 focused Lean targets](coupling14/runs.tsv) with a 6 GiB memory threshold, 8 GiB cap and swap disabled per scope. Successful runs took 101.46 seconds in total with maximum reported RSS 4,774,320 KiB. Every retained exit status and swap count was zero. Of [131 axiom reports](coupling14/axioms.tsv), 55 use at most propositional extensionality, classical choice and quotient soundness. The wallet bound also refers to translated Rust library declarations. The pool calculation includes external account and SDK declarations. No report contains `sorryAx`. Lean reported three unused simplification arguments in the unchanged retry driver.

Run [the check script](coupling14/check.sh) with Bash from an empty directory. Set `R3` to the pinned client source, `MAIN` to the same-pin composition source and object tree and `PIN5_BASE` to the pinned base tree. Set `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as for the pinned replay. I used both sets of imports read-only and a fresh object directory. With `--check` I verified the translation inventory and every staged source hash without compiling again.
