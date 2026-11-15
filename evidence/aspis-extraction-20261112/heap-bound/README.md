# Lane HB: successful-path heap accounting and measurement

Status: target not yet established

Tool record, nothing proved. This is source allocation accounting plus LiteSVM measurement; no proof was written and no allocation-failure behavior was added to the emitted Lean. LF-2 is retained. Source/SDK assumptions and the complete derivation are in [allocation-accounting.md](allocation-accounting.md).

Source pin at task start: `origin/aspis/r2i-returndata-20261115`, **d634ff96a62d499a5d9553e1fef4983efbc4b9ef** (R2I-B already pushed). Crates match **677d4b17d78c19f2841d8f564bea8f485e5591d4**. The supplied f75314f3394 LLBC/Lean was used, with the small production delta to d634 accounted explicitly. The removed `emit_result` `to_vec` is a separate inventory row, 792 bytes at f753 and zero at d634. No code outside this evidence directory is changed by this lane.

## Result

Bytes consumed include entrypoint deserialization, alignment, SDK instruction/return-data allocations, and every old vector block left by reallocations. They exclude stack and the runtime's account-input region. Each CPI program has its own heap. The Pool's allocator still uses only 32 KiB even in a transaction requesting a 256 KiB frame.

| Program / successful handler | Source-derived bound | Measured maximum | Allocator length | Nominal headroom at bound |
|---|---:|---:|---:|---:|
| Verifier settlement, either payment kind | 103,876 | 103,876 | 262,144 | 158,268 |
| Verifier checkpoint close | 240 | 240 | 262,144 | 261,904 |
| Pool initialize | 25,351 | 25,351 | 32,768 | 7,417 |
| Pool checkpoint | 8,088 | 8,088 | 32,768 | 24,680 |
| Pool deposit | 13,174 | 13,174 | 32,768 | 19,594 |
| Pool settlement | 13,788 | 13,788 | 32,768 | 18,980 |

The allocator reserves eight bytes at the bottom for its cursor; subtract eight from each nominal headroom for usable bytes. This is the same cursor convention as Stream C/R2G. All source schedules are below the allocator lengths. No successful input exhausting either heap was found; the accounted successful shapes do not reach the limits. This is an engineering conclusion under the pinned compiler/SDK/runtime boundary behavior, not a formal universal heap theorem.

The old 23,983-byte initialize maximum was a fixture maximum, not the all-successful-shapes maximum. The new maximum is reached with the master, all eight lanes and the vault each prefunded one lamport: all ten creations need Transfer + Allocate + Assign. It is 1,368 bytes above the previously largest master-only-prefunded initialize. A deposit into a 255-leaf lane with its new page prefunded one lamport reaches 13,174. A checkpoint with its account prefunded one lamport reaches 8,088. The accepted N255/seed60/full-page/one-lamport-marker withdrawal reaches 13,788 in the Pool.

The verifier does not allocate in proportion to distinct queries on this deployed path: merged schedules use fixed arrays of length 22. Measurement-only query telemetry found successful proofs with 22 distinct initial and 22 distinct folded queries; their heap remains 103,876. The telemetry creates no heap objects. Both two real proof fixtures attain the schedule.

## Scope and measurement controls

- The 90 replay specs comprise Stream C/R2F's 77-case set, four F2 sequence boundary specs and nine worst-case settlement specs. Every spec was run with the head's measurement copies. The native verifier's Aspis-id build and the PIN2/measurement-id build are separate artifacts. All accepted replay settlements were measured; rejected cases are retained too.
- The other 254 F2 sequence fixtures were run, completing initialize + deposits at every count 0..255 + checkpoint. The 12 F2 round-2i adversarial return-data fixtures were also run; they reject. The full R2I F3 set ran through its unchanged runner: 15 scenarios at the raised and the real 1,400,000 budgets. Only its named deployed results are counted in the F3 table; its additional comparison copies are not counted again.
- The round-2i native test's full 258 mutant cases were reproduced through the actual verifier SBF entry, with exactly 46 transaction successes. These are **two underlying real proofs plus accepted mutations**, not 46 independently generated proofs. All 258 were also packed back into their Pool settlements: **42 of the 46 native successes succeed through the Pool**. The other four mutate the lane's stored root (account 3, byte 107 or 112) and the Pool rejects them with `StateHistoryMismatch`, `0x41532003`; they are not successful full settlements. [results/final/native-to-pool.tsv](results/final/native-to-pool.tsv) lists all 46. The unmutated two proofs succeed in both settings.
- Checkpoint close was exercised with 9- and 32-byte seeds. A zero-byte seed is rejected by the route guard. The first close scaffold had insufficient rent remaining in the base account: the handler succeeded but LiteSVM rejected the transaction. Those two cases are not counted as successful closes; the funded replacements succeed.
- Each measurement-only entry wrapper logs the exact SDK bump cursor after the handler returns, then makes a live 4,096-byte allocation with alignment one, writes through its pointer, and logs again. Every completed probe reports an exact 4,096-byte difference. The plant is after the original handler and is excluded from the measured original high-water mark. Logging uses `sol_log_64`, which allocates nothing.
- A second measurement build wraps the same SDK bump allocator and logs every requested `(size, alignment, cursor)`. It leaves default realloc and no-op dealloc behavior intact. Its cursor readings agree with the cursor-only build on the shared cases. The source-derived ordered schedules match the full layouts for the verifier, initialize, rollover deposit and maximum settlement; checkpoint's schedule is checked on the prefunded trace too.
- The layout comparator was first challenged with a planted extra byte and the plant-delta comparator with 4,095 instead of 4,096. They reject those controls before comparing the actual records. The graph walk's direct-edge sentinel is a traversal self-test, not a completeness proof.

The builders use cargo-build-sbf 3.1.13, deployed features (`aspis`; Pool `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`), release overflow behavior and four build jobs. Pool trace builds additionally enable only `custom-heap` to install the SDK allocator wrapper. No production feature is replaced by a cheaper path. Source trees and targets are under `W/hb`; caches were removed after the build steps, generated program key files retained with mode 0600. No devnet transaction, wallet funding, deployment or key cleanup was performed.

## Inventory, provenance and limits

- [results/graph](results/graph): entry-rooted LLBC closure (610 verifier functions; 433 Pool functions), trait-method implementation over-approximation, and source syntax candidates. The source spans used for dependencies are body spans; item metadata may contain only the signature. Types, spans and trait refs have separate hash-cons tables.
- [results/inventory.tsv](results/inventory.tsv): all 183 candidate source sites classified, including zero-cost numeric `push`, Rc clones, reserved-capacity pushes, inactive cfg arms, and the R2I-B removal. Every row has its LLBC call path. [results/sdk-inventory.tsv](results/sdk-inventory.tsv) expands opaque SDK/runtime leaves; [allocation-accounting.md](allocation-accounting.md) describes the accepted input length guards.
- [results/bounds.tsv](results/bounds.tsv) and [results/bound-layouts.tsv](results/bound-layouts.tsv): source schedules and their arithmetic. [results/trace-layouts.tsv](results/trace-layouts.tsv) and trace logs are the independent measured allocation layouts.
- [results/final/measurements.tsv](results/final/measurements.tsv), F3 table, query table and case counts: outcomes and cursor readings. The source/ELF/SDK hashes, fixture input/output hashes and generated fixture mapping are retained beside them. Full raw replay files remain under `W/hb/runs` and `W/hb/f3`; no private program key file is in this evidence directory.
- [results/final/receipts.tsv](results/final/receipts.tsv): host attempt, command, exit, wall, peak RSS and cgroup peak. Raw receipts are retained. Build caps were 4 GiB; scan/run caps 2 GiB. No cap was raised and no job was memory-killed.

Failed scaffolding attempts are retained: build-1 lacked auxiliary workspace members; build-2 then reached the Pool's no_std instrumentation error (`std::alloc`); pool-build-3 fixed it to `alloc::alloc`. Replay-1's specs had an overriding old Pool ELF and only the measurement-id subset survived source pruning; replay-2 regenerated the intended 90 specs but stopped before the measurement-id ELF was ready. Replay-3 ran only the missing outputs and the new traces. Summary-1 tried the old incomplete spec directory for initialize; the corrected generator uses Stream C's retained inputs. Query-build-1 referenced an unavailable solana_program dependency in the verifier crate; query-build-2 uses the existing runtime log syscall directly. Early graph runs lacked trait edges, dependency body spans or source text fallback; only graph-7 is the final inventory. These failures were not treated as heap failures or successful coverage.

Not done: no formal heap bound, no new Charon/Aeneas emission for d634, no proof of SDK/compiler behavior, no exhaustive enumeration of proof bytes, no bound for arbitrary rejection paths or transaction-wide runtime memory, no devnet/mainnet action. No older, superseded F2 fixture directories beyond the named sets were replayed. A source/SDK/compiler/configuration change invalidates the corresponding allocation schedule and requires review. The next formal deliverable is a heap-resource refinement/cost obligation for this accepted-path inventory; LF-2 is not discharged by these tool records.
