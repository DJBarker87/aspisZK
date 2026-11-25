# WALLET-4 host receipts

Status: target not yet established.

Exact commands, source revision, admission state, limits, memory events, wall, RSS, swap and output are retained in receipts/. No Lean work; #print axioms is not applicable.

| Attempt | Exit | Wall | RSS KiB | Cgroup peak bytes | Swaps |
| --- | ---: | --- | ---: | ---: | ---: |
| WALLET4-build-01 | 101 | 0:00.02 | 26532 | 10600448 | 0 |
| WALLET4-build-03 | 0 | 0:58.47 | 543908 | 875421696 | 0 |
| WALLET4-local-02 | 101 | 12:08.49 | 2331436 | 4873932800 | 0 |

build-01 failed on missing staged docs path dependency before compilation/tests. build-03 used the corrected complete inputs and executed the unit suite once. local-02 is the sole fresh-pool E2E. Missing exit is never a PASS.
