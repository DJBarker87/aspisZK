# Host attempts

Status: target not yet established.

All jobs: implementation revision `b6603e5b334e0ac64e0715dd056fe8243eefe22f` (full hash in source-revision.txt), parent `3f0d1069bd0`. Exact wallet bytes: wallet-source.sha256. Plant hashes: plant-{cap,wipe,panic}.sha256, mutations in host-test.sh. Each plant starts by restoring the three mutable files from the final source. Plants use their own source tree/target, separate from final. No unchanged suite/gate/timing was rerun.

Outer command: `FV_CAP_G=4 bash W/wallet-6/fv_slot.sh ATTEMPT 1800 bash W/wallet-6/host-test.sh ARG`. Arguments: cap-01 → cap; wipe-02 → wipe; panic-03 → panic; final-04 → final. The exact argv is in each receipt/argv.txt; host-test.sh records the cargo commands. Rust 1.94.1, release, locked. Expected time: optimized compilation/test execution, no proof generation. The existing real OS nonce-refusal unit test refuses before proving work.

| Attempt | Scope exit | Wall | Peak RSS KiB | Swaps | Cgroup peak bytes |
|---|---:|---|---:|---:|---:|
| WALLET6-cap-01 | 0 | 3:45.92 | 542092 | 0 | 880259072 |
| WALLET6-final-04 | 0 | 3:59.17 | 541976 | 0 | 876236800 |
| WALLET6-panic-03 | 0 | 0:04.09 | 240092 | 0 | 132288512 |
| WALLET6-wipe-02 | 0 | 0:01.68 | 229180 | 0 | 137842688 |

MemoryHigh = MemoryMax = 4 GiB, MemorySwapMax=0; admission and exact limits retained per scope. Plant cargo commands exit **101**, intentionally; scope exit **0** means the script verified the intended failure. Final scope exit **0** covers the one unit suite, one harness-free subprocess test and release example compilation. GNU time -v peak RSS and aggregate cgroup peak are both retained; #print axioms is not applicable.

Host workspace is `~/project-offloads/future-version-20261111/wallet-6`. Setup copied WALLET-5's source and cached target to private wallet-6 directories (no symlink/hardlink sharing), staged the wallet with rsync, and copied the private source to plants. These were file-staging operations, not tests/gates; no computation was run in them. Disk availability was checked first (190 GiB). One initial pinned-manifest check used a wrong relative path and exited 1 before checking anything; the corrected check succeeded, retained in pinned-check.log. No source or artifact gate failed in that setup. A transient SSH read timed out during monitoring; after one successful TCP probe the receipt read recovered, without restarting any host job. Driver: host-chain.sh.
