# G-SIZE additional paired measurement protocol

Status: target not yet established.

Two pilot transfer pairs reversed order in relative wall time: 48.193/53.685
(0.898) and 55.621/49.659 (1.120). All four calls reserved one attempt each.
The second pair exceeds +10%; it is retained as a failing individual result.
This is the identified nondeterminism question justifying additional measurement,
not permission to discard that failure or silently weaken the original gate.

Before the additional run, fix five pairs for each of transfer and withdrawal.
Within each pair use exactly the same compiled semantic request/witness/live
snapshot. Each invocation still gets fresh OS nonce seeds and OS prover entropy,
with the same single per-device durable ledger; reusing nonces is not a benchmark
shortcut. Alternate direct-first and wallet-first rounds. Include wallet key
sampling/retention/ledger checks in wallet time; direct time surrounds the actual
pin's OS publication entry only. Compilation and input acquisition are outside
both clocks. No broadcasts, uploads or funding occur in this benchmark.

Retain every wall time, process CPU tick delta, attempt count and input digest.
No warm-up exclusion, outlier deletion, adaptive stopping or selection of the
best repeat. Report every individual ratio, aggregate wallet/direct total for
each spend type and whether every individual pair meets +10%. The aggregate
measurement diagnoses wrapper overhead; it does not establish a universal
per-call wall-time bound or erase the pilot failure. State both readings of the
gate to the lead if their conclusions differ.
