# Round 90 final exact-source X20 validation

| Target | W/receipts/ | Exit | Wall | Peak RSS KiB | Swaps |
| --- | --- | ---: | ---: | ---: | ---: |
| AspisRR90FirstDefinerCases.lean | rr-r90-cases-1 | 0 | 0:01.70 | 4434404 | 0 |
| AspisRR90DrawnInvocation.lean | rr-r90-invocation-2 | 0 | 0:01.80 | 4436924 | 0 |
| AspisRR90RecoveryResidual.lean | rr-r90-residual-1 | 0 | 0:01.66 | 4439712 | 0 |
| AspisRR90SemanticTransport.lean | rr-r90-semantic-1 | 0 | 0:02.16 | 4450648 | 0 |
| AspisRR90AcceptedWitness.lean | rr-r90-witness-1 | 0 | 0:01.97 | 4449356 | 0 |

All six attempts, commands, source revisions/hashes, expanded LEAN_PATH, admission, cgroup and stdout/time receipts are in RR-LEAN-ROUND90-COMPILES.json. Seven final axiom audits are in RR-LEAN-ROUND90-AXIOMS.json. The failed invocation-1 attempt was an ambiguous namespace/missing direct import, corrected before invocation-2; it is not final validation. No memory kill, limit raise or unchanged compile rerun.

Every compile checked HOLD and used one 8 GiB scope, MemoryHigh 6 GiB, MemorySwapMax 0, lean -j1 -M7000 -DElab.async=false. Existing X20 objects reused by reference; no package, Rust, emission or frozen-manifest replay.
