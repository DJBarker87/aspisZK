# The balanced payment model and the seeded prover

I applied the [balanced privacy bound](COUPLING12.md) directly to the adaptive wallet experiment in [COUPLING14](COUPLING14.md). For a client with \(N=2^{20}\) payment slots and an initially empty reservation file, I proved the following conditional upper bound on the difference in acceptance probabilities of any randomised binary test.

\[
  620901/10^{45} + 2^{-211} + \Pr(E).
\]

The test observes the retained key and the client's result. At each request the client sees the winning index and proof bytes or a final error. I allow up to \(2^{96}+1369N+2^{28}N\) external reads, with requests and reads in adaptive order. I assume valid payment traces, successful construction of the two point tables and the three client equations below. I exclude timing, delivery failures and storage faults.

In \(E\), private sampling succeeds throughout the model run and at least one live attempt fails one of the [arithmetic or byte equations](coupling15/Decision15.lean). An attempt is live when its private draws succeed and every earlier attempt in that request drew successfully and rejected. I proved that this event covers the disagreement term in the earlier bound. It may be larger, since different intermediate calculations can produce the same return. I have no numerical bound on \(\Pr(E)\).

## Instantiating the inequality

Conditional on each retained key I used the normalised rows of the valid payment witnesses, a uniform oracle table and an independent vector of uniform 32-byte master seeds. I [extended the table argument](coupling15/Domain15.lean) to any finite superset of the reachable model inputs. This lets me include all retry keys and any additional finite set of wallet inputs without changing the allowance. Application to a concrete wallet requires coverage of its reads.

I [identified the stopped computation](coupling15/Compare15.lean) with the model on the same draws by induction on the client, using the same expansion order and balanced log at each request. I also proved equality of the two public simulations. I then applied the inequality to the client that remembers a private sampling failure. The first term already covers arbitrary continuation after such a failure. The second covers repeated seeds among all eight slots per request, including unused slots. Neither term requires independence from \(E\).

## From a master seed to published bytes

In the PIN-5 prover translation I used the attempt at line 39737 and the master-seed driver at line 40105. For the S2 variant I [proved agreement of the driver](coupling15/Seeded15.lean) given the live comparisons and agreement of the host and fast hash functions with the chosen oracle. A failed scan gives the transcript error, eight rejections give exhaustion, and success fixes both the index and the entire byte string. On private sampling failure the comparison imposes no return condition.

I [split the translated attempt](coupling15/gate.py) immediately before the hiding test, retaining the four computed ranks, two coefficients, point weights, 21 query indices and the remaining computation. I [proved](coupling15/Ranks15.lean) that failure of the joint test skips the column test and returns rejection. On a joint pass, a column rejection propagates and a column pass resumes construction. I matched these cases to the balanced decision conditional on the computed values, including the earlier circle and scan outcomes.

For arbitrary inputs to either payment variant I proved both implications between successful publication and the following construction. The computation up to the three unpadded paths must return a body and paths. The body has 32,440 bytes. The path lengths are at most 11,104, 11,104 and 9,824 bytes respectively. Each path is followed by zeros up to its limit. This gives the 64,472-byte prefix. I [proved the forward construction](coupling15/Prefix15.lean) and [recovered the body length](coupling15/Reverse15.lean) from a successful return, excluding wraparound in the machine-word length calculation. Given a body of that length, an oversized path produces the Merkle error.

I [factored the certificate calculation](coupling15/Builder15.lean) just before its two final writes. On success the working buffer consists of the prefix followed by 900 zeros. For every prefix, [the exact return condition](coupling15/Bytes15.lean) is successful computation of a 480-byte certificate and 420 bytes of hints, with the output equal to the prefix followed by those two vectors in order. This removes the recorded withdrawal from the construction argument. In [PROVER14](PROVER14.md) the interior arithmetic was also checked for that particular prefix. General success of that arithmetic on prefixes produced by the attempt remains open.

## Client hypotheses

I used functions returning the translated result type, with argument and result conversions explicit in the [Lean statements](coupling15/Client15.lean). The [composition](coupling15/Campaign15.lean) uses their converted forms. I made no assumptions about the internal steps of the untranslated functions.

| Boundary | Equation to prove against the client translation |
|---|---|
| Builder | The decoded result is the given public statement and trace. The public encoding equals the request bytes. Each of 27 columns has 1,024 entries, each below \(2^{31}-1\) and equal in the field to its specified row value. |
| Parallel prover | For every plan the decoded trial equals the worker session result. With sequential buffers that session equals the translated attempt on the same inputs and seed. The separate range equation specifies every byte of every ticket for each phase. |
| Reservation | The empty file satisfies the invariant. For every valid file and key the decoded result equals the duplicate refusal or the fresh 80-byte append, including the checksum input list, and preserves the invariant. |

Under these hypotheses I [proved equality of receipts and adaptive results](coupling15/Hooks15.lean) for arbitrary distributions of complete plans. The reservation equation concerns successful exclusive access. Connecting the converted calls to the client also requires the actual argument and return conversions, worker delivery and durable storage semantics.

## Pool reads and rollback

Under the adopted SDK and shared hash assumptions I [derived a successful verifier trail](coupling15/Spend15.lean) from a translated pool spend. I [identified the hash inputs](coupling15/Pool15.lean) at the delivery, marker and two binding calls. Given the outer arguments and a successful delivery check, I [constructed a spend row](coupling15/Outer15.lean) with both binding reads retained when their arguments agree.

For a sequence of [runtime rows](coupling15/Journal15.lean) I required each returned digest to be the result of either the pool or the adapter hash operation on the recorded slices. I derived equality with the shared oracle and [proved exact replay](coupling15/Correspondence15.lean) in chronological order, with the newest entry first in the stored history. The committed effects satisfy the funds relation. Reads from rolled-back invocations remain a sublist of the invocation history. For \(m\) committed spend calls and attempted calls in rolled-back transactions combined, the increase in history length is at most \(1373m\). This is a count of reads.

## Outstanding work

Target not yet established. To bound \(\Pr(E)\) one must link the seeded masks, commitments, transcript, circle draws, scan and rank inputs to the same model draws and prove the opening and certificate equations for both variants. The client equations require the client translation. For the runtime one must identify the actual outer arguments at each spend, account for every call before rollback and bound the remaining shared reads, including SDK and recovery operations. The [overall objective](SECURITY128.md) also requires the concrete hash argument and correspondence with the compiled programs. The target remains more than 128 bits of classical security without grinding, with verification and settlement including pool operations in one transaction after staging within 1,300,000 CU. I made no on-chain changes or new CU measurements.

## Where this comes from

I used branch `v2-128-coupling15` at `0ba0fe40062` for the [composed statement](coupling15/Bound15.lean) and its dependencies. The [PIN-5](V2-PIN-5.md) and [client](V2-PIN-5R3.md) checks passed. The verifier, prover and pool translation hashes begin with `323ccaad`, `6dd16b61` and `5b6689ea`.

I checked [166 focused targets](coupling15/runs.tsv) in separate sequential scopes with a 6 GiB threshold, 8 GiB limit and swap disabled. Successful runs took 679.28 seconds in total. Peak reported RSS was 6,356,140 KiB. All recorded exits and swap counts were zero. Of [484 axiom reports](coupling15/axioms.tsv), 362 use at most propositional extensionality, classical choice and quotient soundness, including the direct balanced inequality. The combined comparison also uses translated library declarations. Pool results include SDK and account declarations. I found no `sorryAx` in any report. Warnings occurred in inherited sources only.

Run [the check script](coupling15/check.sh) with Bash from an empty directory. Set `MAIN` and `PIN5_BASE` to the same-pin composition and base trees, with `LEAN_BIN_DIR`, `BCHLINK_LIB` and `AENEAS_LEAN` as for the pinned replay. I imported both trees read-only and used fresh object directories for the two packages. With `--check` I regenerated the sources in a separate empty directory and verified the target order and all source hashes.
