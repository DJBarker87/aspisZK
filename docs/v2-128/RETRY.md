# Eight-attempt retry failure bounds on V2-PIN-5

On V2-PIN-5, I proved in Lean 4.36.0-rc2 that the translated Rust prover driver `prove_f5w24_with_master_seed` (`AspisV2Prover/Funs.lean`, SHA-256 `6dd16b61...`) matches the model stopping function `stop` on arbitrary statements, traces, and master seeds, and I bounded the probability that all eight attempts fail to publish under the model randomness law. Under the unconditional four-minor bound certified for the 213-active-row Option B3 schedule (`811` inactive rows and `138` copy links), a single attempt publishes with probability strictly above `9102557 / 10^7` (`0.9102557`) and all eight attempts fail to publish with probability strictly below `4208 / 10^12` (`4.208 × 10^-9`), which is more than `784,220` times smaller than the V1 completeness exhaustion bound of `33 / 10,000` recorded in [COVERAGE.md](../COVERAGE.md).

## Comparison of proved retry bounds

Three distinct bounds appear across the repository, and keeping them separate corrects a common rounding error. An earlier conditional three-minor model (`Priv3/P5/Liveness.lean` and `P5/Rate.lean`) sets the line-node degree to `128,520`, yielding a single-attempt failure probability below `612911 / 10^7` (`0.0612911`), a first-attempt publication probability strictly above `9387089 / 10^7` (`0.9387089`), and an eight-attempt failure probability below `1992 / 10^13` (`1.992 × 10^-10 < 2 × 10^-10`). In [Bounds.lean](retry5/Bounds.lean), `three_minor_first_lt_094` proves that both `9387089 / 10^7` and even the bare line-node complement `1 - 128520 / (2^21 - 20)` lie strictly below `94 / 100`, so `0.94` is a two-decimal rounding rather than a strict lower bound.

The unconditional four-minor bound (`Priv3/Priv/P12/Certificates.lean` and `Priv3/Priv/P13/Publication.lean`) discharges all four minor-nonvanishing obligations (`Trace` rank `119`, `Helper` rank `209`, `Mask` rank `91`, and `D` rank `319`) using exact `GF(2^31 - 1)` right-inverse certificates against the V2-PIN-5 Option B3 active-row mask (`213` active rows, `811` inactive rows, verified bit-for-bit against `build_copy_schedule_24_pin5`). The sum of the four ranks is `119 + 209 + 91 + 319 = 738`, and multiplying by `255` produces the line-node polynomial degree `188,190`. Adding the remaining challenge and sampling terms gives `Trial.Four.cost < 8974429 / 10^8` (`0.08974429`), so a single attempt publishes with probability above `9102557 / 10^7` (`0.9102557`), and eight attempts fail to publish with probability below `4208 / 10^12` (`4.208 × 10^-9`, with the tighter proved rational inequality `(8974429 / 10^8)^8 + 8 / 2^679 < 4207796 / 10^15`). Adding a per-attempt discrepancy `ε ≤ 2^-130` (matching the `|S| ≤ 2^97` hash-table comparison loss in `Priv3/Priv/P13/Publication.lean`) leaves the eight-attempt upper bound strictly below `4208 / 10^12`.

| Bound | Model scope | First-attempt publish lower bound | Eight-attempt failure upper bound | Ratio vs V1 (`33 / 10,000`) | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| V1 completeness ([COVERAGE.md](../COVERAGE.md)) | Fresh-wallet retry loop | — | `≤ 33 / 10,000` (`3.3 × 10^-3`) | `1×` | Proved (V1) |
| V2 three-minor (`Priv3/P5/Liveness.lean`) | Conditional on `Certificate`, degree `128,520` | `> 9387089 / 10^7` (`0.9387089 < 0.94`) | `< 1992 / 10^13` (`1.992 × 10^-10 < 2 × 10^-10`) | `> 16,566,265×` smaller | Proved |
| V2 four-minor (`Priv3/Priv/P12/Certificates.lean`) | Unconditional, Option B3 (`213` active rows, `811` inactive), degree `188,190` | `> 9102557 / 10^7` (`0.9102557 < 0.94`) | `< 4208 / 10^12` (`4.208 × 10^-9`) | `> 784,220×` smaller | Proved |
| V2 four-minor with `2^-130` per-attempt loss (`Bounds.lean`) | Unconditional plus `ε ≤ dy 130` (`|S| ≤ 2^97`) | `> 9102557 / 10^7` | `< 4208 / 10^12` | `> 784,220×` smaller | Proved |

All rational inequalities and probability bounds in the table are **proved** in Lean (`three_minor_eight_lt_2e10`, `three_minor_first_lt_094`, `four_minor_eight_tight`, `four_minor_eight_with_hash_loss_lt`, `four_minor_first_lt_094`, `v2_vs_v1_exhaustion`, and `pin5_four_model_bounds`).

## Connecting the translated driver to the model stopping rule

In [PROVER7.md](PROVER7.md), `Retry7.lean` proved the stopping rule for one specialised withdrawal fixture. In [Driver.lean](retry5/Driver.lean), I proved the corresponding equations directly against the pinned `AspisV2Prover/Funs.lean` (`6dd16b61`) for arbitrary `PairForestTerminalStatement24`, `Trace24`, and `master : Array U8 32`, covering both private transfers and withdrawals. Given successful allocations of the two precomputed tables (`SharedLoPoints.new 1024` and `SharedLoPoints.new 256`), `driver_stop` equates `PMF.pure (prove_f5w24_with_master_seed p tr .S2 master)` to `V2.ZK3.Hybrid.Lazy.stop classify finish 8 (schedule p tr master lo hi 0 8 _) []`, and `driver_failure_eq_stop` applies the Boolean failure indicator `isFailure` (which returns `false` solely on `Result.ok (Ok _)` and `true` on every rejection, terminal error, Aeneas failure, or divergence).

Two operational facts follow from the loop body. First, `driver_attempts_exhausted_iff` proves that when no individual attempt itself returns `Error::AttemptsExhausted`, the loop returns `Error::AttemptsExhausted` if and only if all eight attempts `0..7` return `Error::Rejected`; if any individual attempt returns `Error::AttemptsExhausted`, the match arm returns that error immediately. Second, `driver_with_ranks_of_fill_ok` and `driver_with_ranks_of_fill_err` connect the OS-entropy entrypoint `prove_f5w24_with_ranks` to `prove_f5w24_with_master_seed` when `getrandom.fill` succeeds and to `Error::Entropy` when `getrandom.fill` fails. Both `first_attempt_success_driver` and `all_eight_rejected_driver` require no termination premise on unused suffix attempts.

In [Bounds.lean](retry5/Bounds.lean), `RefinesAttemptAt g u a` states the minimal soundness link between a model guard evaluation `g a` and a translated attempt `u`: whenever the model publishes (`g a = .inr (some t)`), the translated attempt publishes (`Result.ok (Ok _)`), and whenever the model retries (`g a = .inl r`), the translated attempt either rejects for retry (`Result.ok (Err .Rejected)`) or publishes. No condition is imposed when the model reports a scan abort (`g a = .inr none`), because `noPublication` already charges probability `1`. Induction over the remaining attempts yields `stop_le_model_stop` and its quantitative variant `stop_le_model_stop_with_bad`, where each attempt failing a predicate `¬ bad (x i)` adds at most `1` to the indicator sum. Averaging over `uniformOfFintype (Fin 8 → A)` via `V2.ZK3.Hybrid.Lazy.attempts` and the coordinate marginal `uniform_fin_marginal` gives `driver_failure_le_retry_with_loss`, yielding:

- `pin5_four_driver_failure_lt`: under the exact `V2-PIN-5` Option B3 four-minor model, the eight-attempt failure probability of `prove_f5w24_with_master_seed` is strictly below `4208 / 10^12`;
- `pin5_four_driver_failure_lt_with_hash_loss`: with a per-attempt discrepancy predicate of marginal probability at most `2^-130`, the failure probability of `prove_f5w24_with_master_seed` remains strictly below `4208 / 10^12`;
- `pin5_three_driver_failure_lt`: under `V2.ZK3.Honest.Certificate` for the earlier three-minor model, the failure probability is strictly below `1992 / 10^13` (`< 2 × 10^-10`).

Non-vacuity witnesses prove that `RefinesAttempt` is satisfiable for every guard `g` (`exists_refinesAttempt`), that a publishing attempt `0` produces failure probability `0` (`nonvacuous_first_ok`), and that eight rejecting attempts produce failure probability `1` (`nonvacuous_all_rejected`).

## What remains

Target not yet established. Achieving more than `128` bits of classical security without grinding and settling within `1,300,000` CU in one Solana transaction after proof staging still requires several obligations outside this note. For the retry theorem itself, the remaining gap is discharging `RefinesAttemptAt` unconditionally for the concrete Rust execution `prove_f5w24_attempt` (and deriving `seedOf` from the concrete SHA-256 retry schedule `"UNPROVED:V2:F5W24:RETRY" || master || [a]` over the real random-oracle cache, removing the independence assumption between attempts and between attempts and prior oracle history). In addition, the `V2-PIN-5` single-attempt prover refinement ([PROVER7.md](PROVER7.md), [PROVER8.md](PROVER8.md), [PROVER9.md](PROVER9.md)) still carries external-function contract hypotheses and concrete-oracle obligations, and overall security requires composing soundness, privacy, concrete hash bounds, and runtime correspondence across the pinned SBF ELFs (`72256713` verifier, `48502802` Pool). No on-chain code was modified and no new CU measurement was taken; the pinned worst-case measured `ASQ2` cost in [V2-PIN-5.md](V2-PIN-5.md) remains `1,274,148` CU.

## Where this comes from

All checks ran against `V2-PIN-5` (`bash docs/v2-128/pin_check5.sh .`, `38/38` passed) with Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) in a fresh working directory on `BUILD_HOST` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, loading the precompiled `V2-PIN-5` base library via read-only `LEAN_PATH` after verifying both pinned `Funs.lean` SHA-256 digests (`323ccaad...` verifier and `6dd16b61...` prover). No Lean package caches were copied or symlinked, and the temporary scratch directory on `BUILD_HOST` was removed after collecting the logs.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `Driver` ([Driver.lean](retry5/Driver.lean)) | `0` | `2.33` | `3,913,012` | `0` | `97e395c1cc85b499db4f1be3c256bda519aae2431445e07a577c0b29920e205a` |
| `Bounds` ([Bounds.lean](retry5/Bounds.lean)) | `0` | `3.23` | `4,713,948` | `0` | `865b7e25abfbfb1634a968389a66130a32113b0a7158b80d78f4d370e37ff3d9` |

Full measured timings and axiom reports are recorded in [retry5/runs.tsv](retry5/runs.tsv) and [retry5/axioms.tsv](retry5/axioms.tsv) (zero `sorryAx`, zero custom axioms). All pure arithmetic, model, and transport theorems depend solely on `[propext, Classical.choice, Quot.sound]`; the translated driver theorems add the `35` pinned `AspisV2Prover` external declarations (`38` total), and the two `prove_f5w24_with_ranks` theorems add `getrandom.fill` and `getrandom.error.Error` (`40` total). To reproduce from a fresh working directory:

```sh
bash docs/v2-128/pin_check5.sh .
# Set PIN5_BASE, AENEAS_LEAN, BCHLINK_LIB, and LEAN_BIN_DIR to the V2-PIN-5 base build.
mkdir -p "$FRESH" && cd "$FRESH"
bash /path/to/repo/docs/v2-128/retry5/check.sh
```
