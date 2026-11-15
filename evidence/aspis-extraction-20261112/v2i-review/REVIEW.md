# V2I independent reading of round 2i

Status: target not yet established

Session zk-73. This is a reading, not a proof. References to runs below describe the author's **tests on listed inputs**, not new executions by V2I. No build host was used, no gate script was run, and no Rust/Lean build or runtime test was run by this reviewer. Local Python performed token/body comparisons and line alignment on `git show` text. Only this review directory was written. No keys were created, removed, or altered.

Pins read: base `677d4b17d78c19f2841d8f564bea8f485e5591d4`; all four messages and source changes through `6d34780d5d0b7c490fb7b13817c0105915e9d16f`, `21257e92f27a0c80791fe0d48db14b3c2d2b42da`, `7f9d3f9205bddf0f01ea44f544bc7f3d1c389b1d`, and final `f75314f33946a170d44430cc4575102a6a034b53`. Author record: `origin/aspis/r2i-record-20261115` resolved to `d979647b7adb6cddf042ad719e0bfe02613c4545`. Decision: `82900be03b2ffe4042e4399d8f1b81565e94fe55`, its changed ASPIS-TRUST-ROWS file. Also read `/Users/dominic/aspis-lead-infra/prompts/r2i-returndata.txt`. Source readings used the requested main-repository `git show`/`git diff`, without switching branches.

## (A) Findings, ordered by on-chain relevance

1. **Resource-qualified behavior remains an open obligation; no differing successful output or logical rejection was found.** New `emit_result` ends in `encoded.to_vec()`: a fresh 792-byte allocation/copy after all former validation. The new vector crosses the handler frames to the entry. The deployed verifier has a fixed 256 KiB bump allocator. An allocation failure is a new possible failure point in the text; none of the recorded native comparisons constrains its SBF heap availability for every accepted proof. I did not construct a proof exhausting the old heap within 792 bytes of its limit, so this is an unresolved resource issue, not a demonstrated accepted-proof regression. An allocation failure would abort the instruction/CPI before its new set. Recommendation: establish headroom for every accepted verification path, or carry the fixed-size encoded array as the output value instead.

   CU also actually changes. The table's successful totals fall by 12 CU; hence a sufficiently tight common compute budget is a candidate for a changed success/failure outcome (or changed budget available to later instructions). This is an inference from measurements, not a replayed counterexample. The author's one-below cases choose each build's own limit, not a common budget between their success thresholds. Treat an all-input claim as conditional on resources, and add a common-budget sweep if identical budget-bound behavior is required. The brief permits differences on paths where the transaction aborts anyway; neither a new allocation failure nor one-build-only budget failure establishes that both versions abort.

2. **The changed failure sets do not expose stale data to an on-chain caller.** With seven accounts and the ASQ8 prefix, a subsequent snapshot, clock, authentication, proof, or result-validation failure formerly followed an empty set; now it makes no set. Earlier length/prefix/admission failures make no set in either text. The verifier makes no intervening CPI or return-data read. Runtime initialization already supplies empty return data, and a failing callee does not return control to the CPI caller. Thus I found no route from the omitted clear to a different settlement decision. This conclusion is about executing programs; it is not a blanket claim that failed transactions have no RPC metadata or logs.

3. **New gate claims need their stated syntactic scope.** R2I-sites does not establish absence of effects throughout an arbitrary deployed program: it scans fixed source-file lists and particular SDK spellings, plus selected emitted names. Another source module, an alias, or a direct syscall is not challenged by its plants. Canonically resolved aliases may still be caught by the emitted-name check, but direct syscall names are absent from its forbidden lists. Current changed production text uses the expected spellings and I found no such hidden call. R2I-RAC coverage only requires at least one matching inventory row; it does not require exactly one or authenticate the row's instruction/accounts. These are evidence limitations, not current on-chain defects. Expand inventory/binding checks before treating these gates as general exclusion checks.

4. **Known non-outcome differences:** successful stage2 changes sets from `[empty, encoded792]` to `[encoded792]`; its final bytes and returned program are unchanged in this reading. Source spans shift as listed in C. The new value/trait interfaces and opaque effect assumptions change the emitted model's obligations. None of those interface facts is a discharged runtime contract.

## (B) Three lists

**Differences found**

- Verifier handler result types now carry `Vec<u8>` / `Option<Vec<u8>>`; output setting moves to entry. Success and failure set histories change as in A. No successful stage2 branch bypasses `emit_result` at this pin.
- The new allocation/copy and measured CU changes are real textual/measured differences; an on-chain resource counterexample was not executed.
- Pool runtime clear/invoke/get methods become a single method and SDK-only boundary. Pool checks and their errors remain, in order: invocation error propagation; `MissingVerifierReturnData`; `InvalidVerifierReturnProgram`; length `InvalidVerifierReturnData`; decode mapped to `InvalidVerifierReturnData`.
- Historical reference copies are not all copies of the round's base. The newly introduced R2I references are, as detailed in D; older frozen one-tx references retain earlier `.ok_or(...)` text and module-path substitutions.

**Could not decide**

- All-input heap sufficiency and panic identity after the new allocation; exact common-budget success boundaries; internal helper CU limits.
- Fidelity of the fresh emission, runtime comparisons and run receipts beyond reading the supplied source/scripts/tables. They were not independently rerun.
- The retained runtime/output contracts as hypotheses for eventual Lean work. Nothing here establishes the target.

**New properties of the new text**

- Deployed verifier `set_return_data_v1` is inline-never and its body is precisely the single SDK set of its input. Entry has one conditional call, only after successful `process`.
- `None` and `Some(empty)` are distinct values. Current deployed stage2 only returns a nonempty encoded result on success; successful close returns `None`; stage1 rejects. There is no current successful stage2 empty-output branch to preserve or exercise.
- Pool boundary is inline-never and precisely clear, `invoke(instruction, account_infos)?`, `Ok(get_return_data())`. Its production runtime method only forwards its arguments. The Pool's own output sets at processor base lines 1092/1113 and pair_forest base line 2158 are untouched.

### Per-function attempts to find a difference

These are source counterexample attempts, not additional tests on listed inputs. With resources available, no new arithmetic, indexing condition, account mutation, or error mapping was introduced other than the output allocation.

| Changed/new non-test function at deployed features | Attempt and reading |
|---|---|
| Verifier `process_r1_cost_probe_instruction` | Empty/unadmitted bytes still fail before any account inspection. `[3,10]`/`[3,11]` still reach the rejecting stage1. Valid/invalid close routes still perform the same close checks/writes before returning; `None` suppresses the set. Accepted ASQ8 now sets the returned bytes. No successful set/no-set reversal found. |
| Adapter `process` | Tried close, stage1, default ASQ8 and failures in each. Match priority is unchanged at `one-tx`; lifecycle arms removed here were already cfg-disabled. `?` preserves errors. The intermediate `map` spelling is replaced by explicit `?` in 7f9d3f9205b. No added account write. |
| Adapter `emit_result` | Tried malformed statement, validation/encoding errors and accepted transfer/withdrawal statements. Same validation, encoder, short-circuit length/magic check and error mappings; then the new allocation rather than a set. Existing slicing panic conditions are unchanged. Resource failure is the unresolved difference in A. |
| Owned `stage2_owned` | Tried wrong account count/magic, checked-add overflow, bad proof size, validation and verification error. Body tokens apart from signature are unchanged, including `checked_add`, slices and errors; final call now returns bytes. Every success reaches that call. No writes in this verification path. |
| Owned `stage2` | Seven accounts plus `ASQ8` with otherwise invalid request reaches the old clear then fails; new text fails without clearing. Wrong count/prefix fails before clear in both. Snapshots and Clock access retain their order. Existing snapshot borrow failures/panics occur at the same operations, subject to resource/CU qualifications. |
| New verifier `set_return_data_v1` | Empty and 792-byte values forward unchanged. The entry's actual data is 792 bytes; no new length check or error mapping. It adds a call frame, not a validation branch. |
| Pool `invoke_pair_forest_terminal_with_runtime_v1` | Tried malformed verifier/proof/checkpoint/registry inputs before invocation and each of the six mock return cases. Pre-call checks, vector/array construction and account order are unchanged. After the new call, rejection order above is unchanged. No account writes are moved across checks. |
| Pool `SolanaPairForestVerifierRuntimeV1::invoke_for_return_data_v1` and removed three methods | Tried SDK preflight borrow error, callee failure, success with no set, empty set, and encoded result. The forwarding method adds no computation/check/copy of account data. Old three effects occur in the same order in the new boundary. |
| Pool `account_write::invoke_for_return_data_v1` | Same attempts: preflight error still follows the clear, returns unchanged and skips get; failing callee stops execution; successful invocation returns SDK get unchanged. No additional account read/write, copy or check. |

### CPI runtime facts used

The pinned [solana-cpi 2.2.1 source](https://docs.rs/solana-cpi/2.2.1/src/solana_cpi/lib.rs.html), lines 40–42, 70–91, 358–370 and 375–397, specifies reset before invocation, no reset after return, no-set returning `None`, and zero-length get returning `None`. It distinguishes SDK preflight borrow errors (returned to Rust) from a callee error (the caller does not resume). The Pool still propagates preflight errors unchanged.

[Agave v2.2.1 invoke_context.rs](https://github.com/anza-xyz/agave/blob/v2.2.1/program-runtime/src/invoke_context.rs#L517-L519) resets the return-data pair to the current program and an empty vector before executing it. [The CPI syscall](https://github.com/anza-xyz/agave/blob/v2.2.1/programs/bpf_loader/src/syscalls/cpi.rs#L1063-L1071) propagates `process_instruction` failure out of the syscall. These support the on-chain caller conclusion, rather than an assumption that arbitrary Rust callers can catch a failing callee. They are version-pinned runtime sources, not a measurement of the currently deployed cluster binary.

The [loader](https://github.com/anza-xyz/agave/blob/v2.2.1/programs/bpf_loader/src/lib.rs#L1550-L1558) can log nonempty return data before interpreting failure status. Thus “failed instructions have no observable output” is too broad as a general runtime statement. For the actual removed clears here, initialization already made the buffer empty and no nested call can refill it. There is no byte difference to expose on these ordinary verifier error paths. Successful checkpoint close sets nothing on both sides; successful stage2 sets the same encoded bytes on both sides; no successful no-set/set reversal was found.

## (C) Checks 3, 5, 6 and 7

### 3. Features

Verifier manifest `aspis` enables `pool-adapter`, `one-tx`, `private-leaf-salts`, `fast-kmul`, `fast-prepared`, `fast-square`, `validated-decode`, `merkle-single-pass`, `tight-base`, `tight-weights`, `lazy-boundary`, `final-pair-expansion`, `merkle-in-place`, `lazy-horner`, `fold-shared`; default `custom-heap` remains enabled. `cu-profiling`, `detail-phases`, `no-entrypoint` are absent from deployed builds. Thus the new value-returning emit/process/stage2 variants and `verify_unobserved` compile; legacy not-one-tx variants and profiling logs do not. Solana target selects the SBF digest/allocator branches. Overflow checks are off in the emission config; no new arithmetic needs a different overflow interpretation.

Pool `fv_pool_build.sh` and `results/out/pool-f75314f3394/cmd.txt` specify `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`. Closure adds `pair-forest-verifier-lane-invariant-audit,pair-forest-account-evidence`. Both split-checkpoint and registry branches compile: seven metas and eight infos in the fixed array. The non-split proof-owner branch and conditional push/insert branches are out. CU-profile, heap-measure/custom-heap, direct-result, deposit-invariant, history-page, full-ASF8 and aggregate candidate features are not enabled by this build list. The renamed runtime method and boundary are active.

The Pool differential module requires `test` and `r1-split-checkpoint`: active for the recorded native command, absent in production. New verifier R2I references/tests require `test`/`one-tx`. The final real-proof test additionally requires `no-entrypoint`: absent from ordinary `--features aspis` tests, but present in the exact final `host/r2i_real_builds.sh` command (`aspis,no-entrypoint`). That final claim is consistent. The earlier focused native command runs the earlier R2I tests, not this later real-proof test. The latter's helper applies the new boundary around stage2; it does not exercise the real entry's dispatch on accepted proofs.

### 5. Line shifts above production code

Line numbers below are base → final, from textual alignment. These change panic/source-location strings, not behavior for this review's classification. Test-only additions at file ends cannot shift preceding deployed code.

| File under programs/ | Shifts |
|---|---|
| r1-cost-probe/src/lib.rs | Entry insertion adds 8 lines: matching old lines 80–281 → 88–289. New boundary appended at 291–295; no preceding code shifted by that append. |
| r1-cost-probe/src/r1_pool_adapter.rs | New cfg emit body adds 24 lines before old 987–1058 → 1011–1082; `close_checkpoint` 1025 → 1049. New process variant adds another 21 lines; matching old 1059–1211 → 1104–1256 (+45). Deployed new `process` begins 1085; its old implementation began 1060. |
| r1-cost-probe/src/r1_pool_adapter_owned.rs | Active signatures stay at 523/620. Removing clear shifts old 625–639 to 624–638 (also matching comments/test header through 649 shift -1). All later added bodies are tests and have no deployed successor. |
| aspis-pool/src/pair_forest_dispatch.rs | Removed import shifts old 23–269 by -1. Trait/implementation edits yield matching old 272–274 by -2, 277–281 by -3, 287–289 by -7, 296–420 by -11; invocation starts 299 → 288. Old 423 → 410 and matching production 425 onward by -13; following dispatch starts 443 → 430. Further shifts within old test module are -17/-16/-20/-23/-27, with no production code below it. |
| aspis-pool/src/account_write.rs | New boundary appended; no existing production line shifts. |

The other changed files (`adapter_rw_tests.rs`, differential-tests file, real fixtures) contain only test edits. No upstream production span shifts there.

### 6. New emission scripts: reading only

Read the retained final grammar checker/driver, configs, R2I-sites, CPI teeth, RAC coverage/teeth, and the relevant write-sequence/RAC registration code, including the before-registration control. No script was executed.

| Gate | What it checks and plant strength/limits |
|---|---|
| Form 5 | `check_5` consumes the complete tokenized named function: inline-never, one slice parameter, precisely fully qualified SDK set of that parameter and nothing else. Wrong-empty-argument plant fails the same argument rule. A changed body statement cannot fit this grammar; the test does not resolve Rust name bindings or establish a runtime contract. |
| Form 6 | `check_6` requires the exact clear/invoke-with-original-parameters/`?`/get sequence and result type. Whole account_write module is also parsed. Changed-error plant adds `map_err`, so the grammar rejects it. Swapped args, extra branches/checks/copies also fail its literal sequence. As with form 5, module `use` binding meaning is outside the token grammar. |
| R2I-sites | Cfg-filters three verifier files and four Pool files for host/SBF; counts one verifier SDK set, forbids literal verifier invoke/invoke_signed/get, counts one Pool get. Asserts boundaries are opaque and counts one emitted named-boundary occurrence with no selected direct SDK names. The body grammar supplies the location/shape independently. Second source site, second emitted call and direct emitted SDK plants are appended text and check these counters. Source aliases/unlisted modules evade the source counter, though a canonical emitted SDK name could catch them. Direct syscall names such as `sol_set_return_data` are not forbidden on either side, so these plants can pass without testing that violation class. Unknown cfg predicates are discarded by `active`, rather than rejected there. Fully qualified/renamed emitted spellings also require care. This gate is bounded, as its docstring says. |
| R2I-CPI teeth | Copies real raw Lean, renames the one trait call, then actually invokes the unchanged frozen-sequence comparator. Requires exit 1, gate-v FAIL, the missing selected-verifier CALL text, no traceback. Stronger than a string-only negative; exercises detection of this lost call classification. It does not validate every possible instruction/account abstraction or SDK boundary body. A plant can pass while a different modeling defect leaves the expected CALL unchanged. |
| R2I-RAC coverage | Removes matching textual inventory lines and verifies no match; real run must have at least one. It checks inventory presence, not completeness or exactly-one count. Its “plant rejected” wording overstates the negative: it never runs a separate validator on the altered inventory; `assert not seen(plant)` asserts successful removal. Multiple rows, or a matching row for an incorrectly modeled call, can still pass. |
| R2I-RAC teeth | Loads actual checker functions, calls `external_model` directly on a synthetic instruction/infos state, records an owner/key read. Old missing registration yields zero calls and incorrectly treats writable owner as pre-call; new registration yields one call and two Result alternatives, rejects writable owner, preserves readonly/not-passed/key exemptions. Actual code registers the return boundary in external and unresolved-trait handling, and models its payload as TOP rather than AccountCopy. These are useful unit controls. They bypass actual LLBC argument/trait resolution; a bug there could survive the synthetic plant. The coverage check partly addresses reachability, not argument accuracy. |

These gates do not by themselves link an opaque boundary result to actual verifier bytes. That remains exactly the runtime contract chosen by the trust-row decision. No current text violation of forms 5/6 was found.

### 7. Compute table

Read all 28 data rows of `results/compute-final.tsv`. Every delta is -12. Maximum is withdrawal-N255-seed60-full/marker-one-lamport: head 1,264,035, round 1,264,023. Against frozen 1,262,410 the increase is 1,613, approximately 0.12777%; against head approximately -0.000949%. These support the stated +1% heaviest and +2% cumulative caps for these measurements. Populated verifier changes are roughly -0.002801% to -0.002775%; Pool-own changes +0.028190% to +0.044490%, within +5%.

The table contains no individual Rust-helper CU measurements and no frozen per-case rows; the frozen maximum is a supplied baseline. The author's `r2i_compute.py` gates verifier invocation and Pool-own subtraction, not every internal function, and its total maximum for gating is over successful runs. Seven one-below rows have no component fields. Thus the figures support the explicitly measured claims, not the literal every-function or every-input version. No compute run was repeated.

## (D) Test gaps and reference fidelity

Local lexical body comparison removed comments/whitespace, preserved literals and punctuation, and compared brace-delimited function bodies. New `owned::r2i_reference::{emit_result,stage2_owned,stage2}` match the base body tokens exactly (base adapter emit line 988; owned lines 523/620). The extra emit copies in `differential_p2` and `differential_adapter::frozen` also match base emit. Pool `r2i_differential::reference` matches base `invoke_pair_forest_terminal_with_runtime_v1` body tokens exactly; function/trait names in signatures necessarily change. The nested verifier reference's unchanged `super::super::*` names resolve through the new test-only imports of `SolanaDigest`, `observer`, `error`; these point to the crate implementations.

Older frozen differential bodies are explicitly pinned to 2c4e41d232e, not 677d4b17d78. In particular their one-tx owned function uses `.ok_or(...)` where the current base has explicit `match`, and replaces `super::super` with `crate`. They are not token-exact round-base references. R2I's new exact copies avoid relying on those old bodies for this round's focused comparison.

- The six Pool return cases have admissible verifier/proof/checkpoint setup and a two-account registry slice, so they reach the call and intended return checks: valid, None, wrong program, short length, all-ff bad decode, invoke error. Instruction/meta/info order is compared. The calls plant removes the first clear. Results are compared old/new, but the focused loop does not independently assert each named expected error; earlier ControlledRuntime tests provide additional checks. Only one short length and one malformed decode are used; mixed faults do not explicitly challenge precedence (wrong program plus bad length, length plus malformed bytes).
- The Pool Recording clear logs a clear but does not actually empty its stored value; its injected `value` is effectively a canned post-invocation result. This tests dispatch composition, not actual reset semantics or the production SDK boundary. Real runtime evidence remains separate.
- Author reports 2,400 fixture/mutant handlers (2,340 failures omit clear), six encoding fixtures, five no-set errors, and 258 real-proof inputs/mutants (46 accepted). The source contains the relevant comparisons and set-history assertions. Native no-entrypoint test wrappers reproduce the output set around stage2; they do not call accepted proofs through the real entry. Plants flip a result/output or delete a clear in observed values; they do not run changed program bodies.
- The five no-set inputs are errors with zero accounts. They do not test successful checkpoint close preserving no-set, its refund/write post-state, or preservation of an already seeded mock buffer. Close's implementation is untouched and its call remains in the same match arm, so this is a coverage gap rather than an identified changed refund. No successful stage2 no-emit path exists. The explicit-empty test calls the boundary directly; it does not establish a current handler path returning `Some(empty)`.
- New allocation failure, tight common CU budgets, and allocator high-water extremes are not exercised by these focused native tests. Reviewer ran no new Rust harness, so neither overflow-on nor overflow-off reviewer harness results are claimed. The new non-test code adds no arithmetic whose overflow-on interpretation would repair the resource gap.
- The requirement for the same sequence of sets cannot hold literally: accepted stage2 intentionally loses the clear and later errors lose it too. Tests correctly assert the intended changed histories rather than asserting identical histories. Successful final instruction/CPI bytes, errors, and account state are the useful comparisons.

Status: target not yet established
