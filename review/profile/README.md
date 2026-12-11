# Compute units for verification and settlement

In the [devnet withdrawal](../devnet.json#L44-L56) the pool called the verifier and paid 0.005 SOL to the destination and 0.003 SOL to the relayer. Compare the [account order](../../crates/aspis-wallet/src/terminal.rs#L139-L156) with the balances before and after the transaction. The pool used 1,200,345 CU including 1,148,227 CU in the verifier. Solana charged 1,200,779 CU for the whole transaction.

## Inside the verifier

To measure individual operations I ran the two public test proofs in LiteSVM. The [measurement program](../../programs/r1-cost-probe/src/lib.rs#L118-L146) reads the proof and public statement from accounts and calls the verifier directly. I used the arithmetic features of the devnet build and a 256 KiB heap. You can reproduce the table from the [counter readings](measurements.txt) with `python3 review/profile/phases.py`.

| Operation | Transfer CU | Withdrawal CU |
| --- | ---: | ---: |
| [Statement and proof format](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L930-L933) | 23,632 | 23,573 |
| [Expansion and spend checks](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L976-L987) | 353,484 | 352,823 |
| [Opening transcript and powers](../../crates/aspis-r1-cost-probe/src/verifier.rs#L89-L104) | 91,049 | 91,045 |
| Query geometry and coefficients | 28,209 | 28,215 |
| [First fold, base columns](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L355-L369) | 137,912 | 137,912 |
| First fold, extension columns | 69,771 | 69,696 |
| [Second fold](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L374-L379) | 61,117 | 61,178 |
| Fold equality and relation | 10,945 | 10,940 |
| [Final sumcheck and evaluations](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L621-L647) | 156,051 | 156,060 |
| [Merkle authentication](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L918-L929) | 203,031 | 200,479 |
| Entry and exit | 1,525 | 1,525 |
| **Total with phase counters** | **1,136,726** | **1,133,446** |
| **Total without phase counters** | **1,127,449** | **1,124,162** |

I subtracted successive readings of the remaining budget. For example, the withdrawal had 467,607 CU left before authentication and 267,128 afterwards. The difference of 200,479 CU includes traversal of the three trees and the SHA-256 calls. Entry and exit cover the rest of the simulated transaction outside the measured intervals. I kept the cost of logging in the intervals where it occurred.

## Changing one optimisation at a time

I rebuilt the measurement program three times without phase counters. Each time I disabled one feature and kept the other two. Both proofs verified in every run. Each figure is the increase in the transaction total compared with the same proof in the last row above.

| Disabled feature | Transfer CU | Withdrawal CU |
| --- | ---: | ---: |
| [Accumulate all 26 base columns together](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L417-L490) | +13,072 | +13,088 |
| [Evaluate the six factors in pairs](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L727-L755) | +11,729 | +11,724 |
| [Reuse products in the second fold](../../crates/aspis-r1-cost-probe/src/one_tx.rs#L309-L337) | +10,591 | +10,561 |

The [six runs](variants.txt) measure each change against the same baseline. To measure the cost of disabling all three together you would need a fourth build.

## Repeating the measurements

From the repository root on a Linux build host use Python 3.11 or later, Rust, GNU time and the [devnet toolchain](../../build/programs/build-programs-devnet.sh#L12-L15). The two SBF builds and the first Rust compilation take most of the time. Reserve 8 GiB for one job at a time and use a fresh output directory.

```bash
set -e
work=$(mktemp -d)
run_profile() {
  systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 /usr/bin/time -v "$@"
}
run_profile bash review/profile/build.sh "$work/out"
run_profile bash review/profile/build.sh "$work/out" --variants
run_profile cargo run --locked --release -j3 --manifest-path review/profile/Cargo.toml -- "$work/out" > "$work/measurements.txt"
run_profile cargo run --locked --release -j3 --manifest-path review/profile/Cargo.toml -- "$work/out" --variants > "$work/variants.txt"
python3 review/profile/phases.py "$work/measurements.txt" "$work/variants.txt"
(cd "$work" && sha256sum -c "$OLDPWD/review/profile/programs.sha256")
```

The [driver](src/main.rs) uses a local simulator with signature checks disabled. It calls instruction 14 in the measurement program. The [five program hashes](programs.sha256) identify these local builds. For the deployed verifier and pool use [the devnet comparison](../README.md#programs).
