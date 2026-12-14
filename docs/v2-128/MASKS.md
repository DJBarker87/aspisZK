# Which mask values can we choose freely?

Suppose that the sum of three entries must be zero. We can choose the first two independently and put the negative of their sum in the third. We cannot count all three as independent draws.

In the 25-query experiment we need twelve more rows in each of nine columns and twelve more for padding. The sum constraint applies only to rows outside the copy schedule. We call these rows inactive. The prover balances the trace columns at row 1023 and the mask and padding columns at row 0. For padding it also fixes every active row to zero.

## The fixed choice of rows

[The Rust check](mask25.rs) reads the tables from the generated prover used for the [second seed](ESTIMATES.md). It compares the active rows in the opening code with the copy schedule and computes the last inactive eligible row in each trace column, in sampler order.

| Columns | Result |
| --- | --- |
| Trace, 0 to 15 | 3,757 eligible cells after excluding row 1023 in each column |
| Local masks, 16 to 24 | 9 × 124 distinct coordinates, of which 926 are inactive and 190 active |
| Semantic correction, 16 to 24 | 1,080 further coordinates, all distinct and disjoint from the local masks |
| Padding | 106 distinct inactive rows other than row 0 |

Two columns can use the same row because the prover samples a different value in each. For example, columns 20 and 21 use the same twelve [additional row numbers](chart.txt). The two sets of draws are disjoint.

## The calculation in Lean

Let D be the inactive rows and d the balancing row. If we change the free entries by t, the change at d is

```math
-\sum_{r\in D\setminus\{d\}} t_r.
```

In particular a change at an active row has no effect on d. In [MaskBalance.lean](MaskBalance.lean), `zero_sum` and `translate` prove these identities. The theorem `joint_after_balance` compares any two prescribed lists of values at selected cells. Each cell must use a distinct draw plus a fixed offset, and none may be a balancing cell. Adding the difference between the lists to the corresponding draws gives a bijection between the two sets of inputs. Hence the lists have equal probability under uniform draws. This argument applies separately to M31 and to the extension field used for padding.

The Rust check establishes the row conditions for this chart. The Lean proof takes the draw assignment as a hypothesis. To apply it to the real prover we still need to connect the sampler to that distribution and show how to translate the openings and semantic messages together for every accepted query pattern. In particular, conditioning on successful retries needs its own argument.

## Reproduction

Use the [mixed scratch build](MIXED.md#reproduction) at base revision `43efee80665356da7e07ca4cbb9617f7f1f01cbc` with the [fixed chart](chart25.py) from `1f88ba51f6d`. Copy the four files below into the scratch root. Set BASE_ROOT to the prepared Aeneas backends/lean directory. Run each command separately.

```sh
systemd-run --user --scope -p MemoryHigh=4G -p MemoryMax=6G -p MemorySwapMax=0 bash mask25.sh
systemd-run --user --scope -p MemoryHigh=4G -p MemoryMax=6G -p MemorySwapMax=0 bash check_balance.sh
```

The inputs are [mask25.sh](mask25.sh), [mask25.rs](mask25.rs), [check_balance.sh](check_balance.sh) and [MaskBalance.lean](MaskBalance.lean). Regenerating the prover locally gave the same SHA-256 as the build host. The Rust check used the cached release dependencies and Rust 1.94.1. The focused Lean 4.36.0-rc2 check of `MaskBalance.lean` (SHA-256 `b10a9a6dba440099c0a2da8baffc37b805971b59c32631b3bb868335d67a1d6a`) exited 0 in 1.27 s, peak RSS 1,803,412 KiB, zero swaps. All four printed axiom lists contained only propext, Classical.choice and Quot.sound.
