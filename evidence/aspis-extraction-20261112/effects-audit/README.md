# EFX: external effects at the candidate pin

Status: target not yet established

Session zk-73; 15 November 2026. Review of model fidelity, not a proof. Source pin
`677d4b17d78c19f2841d8f564bea8f485e5591d4`. No gate, trust map, trust row or source was changed.

The Pool's return-data consumer has a missing state connection. The other effects in this inventory
have an existing boundary, fixed-invocation interpretation, or named effect contract. That classification
credits the *existence of a contract*, not its discharge, and does not establish full trace or resource fidelity.

## Inputs and provenance

`inputs/{verifier,pool}` are unedited copies of the five requested files from
`W/y1/final/runs/pin-677d4b17d78/`. `inputs/gate-run` preserves the existing manifest and selected gate
outputs; these are reused evidence, not gates run by EFX. `inputs/rust` contains files read with
`git -C /Users/dominic/ZK show 677d4b17d78:<path>`. `inputs/sdk` contains selected local Cargo registry
sources of the versions named in the emissions, for inspecting the boundary wrappers, not a validator rebuild.
`SHA256SUMS.tsv` hashes all these inputs and the authored scripts.

The three trust files were read with `git show origin/research:<path>`, at research
`c293f2d2d3839e7bdfad0ca16149a37ea237982f`. The supplied short paths do not exist in that ref.
Their actual prefix is `docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/`.
The map files are the requested 80a44547ef4 maps. They cover all 45/74 pinned external rows exactly
by Rust path; no class was invented to fill a missing map entry.

Unedited input files, original receipts, and the full planted copy retain their original bytes and original
status text. This README's status governs them as collected evidence; their original claims are not EFX conclusions.

## Tables and classification

`effects.tsv` has every external row, including types: Rust path, Lean name and full signature, map trust
class, kind, principal mechanism, and the reason. `calls.tsv` lists all **direct** Funs calls of changing
externals: verifier 12; Pool 177. Repeated dynamic calls through a helper are represented by their one textual
site, not enumerated as executions. Trait call-chain use is additionally in `dependencies.tsv`.

| Program | pure | constant in invocation | changes in invocation | other (types) |
|---|---:|---:|---:|---:|
| verifier | 28 | 1 | 9 | 7 |
| Pool | 36 | 3 | 26 | 9 |

| Program | a: state threaded | b: CPI copies | c: account boundary | d: constant | e: effect contract | f: unaccounted | inapplicable |
|---|---:|---:|---:|---:|---:|---:|---:|
| verifier | 0 | 0 | 5 | 1 | 4 | 0 | 35 |
| Pool | 0 | 5 | 6 | 3 | 14 | 1 | 45 |

One principal mechanism per row makes counts additive. For c, read-side accessors and Ref dereference rely
on S2TrustedSdkBorrow as well as the write/read-after-call gates; c does not mean the accessor writes.
For b, the emitted value contains the post-CPI account copies; the runtime contract still supplies their
meaning. Opaque types have no execution and are `other`, not an assertion of pure reference cells.
Iterator state supplied/returned explicitly is deterministic argument state, not a hidden runtime effect.
Box slice-to-array TryFrom retains the same allocation and is classified pure.

The kind `pure` describes returned-value semantics at the concrete uses. Universal instruction metering,
compiler/ABI behaviour and runtime aborts are not thereby declared pure or modelled. There is no compute-meter
reader in either emission; no emitted `sol_log_compute_units`, `sol_remaining_compute_units`, RNG or raw
`sol_get_return_data` call. Runtime calls, hashes and address derivations consume compute; ordinary generated
code does too. No compute-state signature, compute-exhaustion equivalence or budget result is supplied here.

`rust_source_range` is the emitted declaration's Rust source range, expanded to its body when Charon gives
only its header. `rust_call_line_candidates` lists explicit source occurrences in that body, excluding the
method declaration. Multiple candidates are intentionally not claimed to be an exact instruction mapping.
Empty candidates are implicit Ref::deref calls, whose source ranges identify the borrowing source. The flagged
sites below have exact source lines obtained by reading the pinned Rust, not the older map's caller lines.

## Class f and dependent sites

One class-f row: Pool `solana_program::program::get_return_data`, Lean
`AspisX2.solana_program.program.get_return_data`. Its axiom is
`Result (Option (solana_pubkey.Pubkey × (alloc.vec.Vec Std.U8)))`, with **no arguments**
(`inputs/pool/FunsExternal_Template.lean:330`).

- Direct use: Pool `Funs.lean:23521`, Rust `programs/aspis-pool/src/pair_forest_dispatch.rs:295`.
  The concrete wrapper returns `(o, self)`; `self` is ignored by the external.
  `Types.lean:1779` emits `SolanaPairForestVerifierRuntimeV1 := Unit`.
- Dependent generic use: Pool `Funs.lean:23431`, Rust same file `:424`. The generic path clears return data
  (`Funs:23416`, Rust `:421`), invokes the selected verifier (`Funs:23421`, Rust `:422`), then uses the get
  result to reject missing data, check returned program and byte length, decode the ASR8, and return its exact
  bytes (`Funs:23432-23478`, Rust `:425-438`). The concrete invoke at `Funs:23534`, Rust `:291`, returns
  the unchanged Unit runtime. Passing `runtime2` through the generic trait does not restore state in that instance.

These are two locations of the same missing connection, not two independent external rows. No duplicate
get site is needed for this defect: even the one get's result must depend on the preceding CPI. Different
instructions/returned results are not inputs to that axiom. A pure constant can represent one chosen outcome
but cannot represent the family of concrete CPI-dependent outcomes under the stated argument interface.

**Trust-row issue for the soundness lead:** RuntimeReturnData at trust-rows line 109 says the contract is the
SBF runtime's, excluding host stubs. It does not provide state or an invocation-indexed relation connecting this
get to the selected verifier's output. RuntimeCpi's account-post-state clause (line 103) likewise does not join
verifier return bytes to this get. A named row alone cannot make a fixed zero-argument term vary. A state-bearing
interface or a combined invoke/read byte boundary needs the lead's decision; this record changes neither.

## Other effects and use review

- Return-data writes: verifier `Funs:37343,37574`, Rust `r1_pool_adapter.rs:1006` and
  `r1_pool_adapter_owned.rs:624`; Pool `Funs:23024,23545,29805,29826`, Rust `pair_forest.rs:2158`,
  `pair_forest_dispatch.rs:283`, `processor.rs:1092,1113`. All return Unit with no output-store result.
  They are e because RuntimeReturnData explicitly assigns the runtime output effect; they are not evidence
  of a Lean output trace. Pool's read following clear/CPI is the separate f finding above.
- Logs: verifier `Funs:34020`, Rust `programs/r1-cost-probe/src/lib.rs:55`, `msg!(error_log(e))`.
  RuntimeLog (trust-rows line 96) explicitly states a transaction-log effect; no emitted consumer reads logs.
  The error string is data dependent and is an observable output. No log-transcript privacy statement follows
  from the Unit signature; the effect must remain in the observable contract. Pool has no direct log external.
- Heap: verifier `Funs:2643` (`r0/heap.rs:7`) uses try_reserve_exact's result to select Allocation error;
  `Funs:23616` (`r1_semantic.rs:47`) shrinks/boxes. Pool `Funs:17130,23476`
  (`pair_forest.rs:886`, `pair_forest_dispatch.rs:438`) boxes data. SDK AccountMeta/System builders also
  allocate. AllocatorABICompilerSourceToELF, SdkInstructionBuilders and LF-2 (trust-rows lines 111-112,
  182-188) explicitly leave failure/abort and availability outside the accepted-run value model. Equal
  explicit arguments need not have equal resource outcomes; this is an existing directional limitation,
  not evidence of heap-state threading. The two parameterless/Unit concrete runtime structs do not model a heap.
- Account data/lamports and Rc/Ref bookkeeping: c/e rows in the table. Reused viii and viii-prime say pass;
  the latter lists 190 post-call reads with reasons and no uncovered read. Form-C copies account post-state,
  **not return data**. Reused xi confines mutable borrows; its three review marks are conservative call-closure
  marks. Verifier close_checkpoint takes both lamport reads before its three writes
  (`r1_pool_adapter.rs:1048-1056`). Pool's marker accessor is in the non-creation branch
  (`processor.rs:1068-1074`); the creation branch reads marker_copy and returns first (`:1048-1066`).
  These marks supply no extra hidden-state flag on the inspected code.
- Clock::get is fixed within the instruction; Pool Rent::get is also fixed. Rent arithmetic takes the Rent
  value explicitly. The manifest's cluster binding remains an obligation, as trust-rows lines 87-91 say.
  Stack height (`Pool Funs:29806`, Rust `processor.rs:1098`, wrapper `:1248-1257`) is constant for the
  current invocation: nested CPI depth is restored on return. RuntimeStackHeight's accepted-run-only
  direction (trust-rows lines 77,105) is retained. No rejection equivalence is claimed.

## Entry roots and completeness

Verifier: `Funs.lean:37884` emits `process_r1_cost_probe_instruction`, matching Rust `lib.rs:72` and
`entrypoint!` at `:36`. Manifest features are `aspis`; host/SBF resolved feature maps are identical.
The emitted entry checks `pool_route.admitted`, then dispatches `r1_pool_adapter.process`. The profiling
observer and measurement entry paths are disabled at these features.

Pool: `Funs.lean:29798` emits `processor.process_instruction`, matching Rust `processor.rs:1087` and
`entrypoint!` at `:62`; the `lib.rs:92` re-export is not a separate dispatcher. Pool has **no feature named
aspis** in its Cargo manifest. Its gate-run/deployed list is
`r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit`, with identical
host/SBF resolved features. The emitted entry resets return data, checks depth, dispatches the instruction
magic and clears return data on error, matching the pinned source.

Reused gate (ii) reports zero FAILURE rows for both programs. Its reason tables are retained, including
builtins, derived impls and not-in-ordered-decls items; no new missing deployed **Aspis** generic/trait
body was identified by this review. The important PairForestVerifierRuntimeV1 generic helper and concrete
trait methods ARE emitted; their bad state interface is not a missing-body finding. Reused gate (vii)
restricts target differences to declared boundaries/allocator/entry/test code.

Literal machine entry wrappers are outside these roots: SDK `entrypoint!` invokes
`solana_program_entrypoint::deserialize<'a>` (SDK 2.3.0 lib.rs:133,457), its account/instruction deserializers
(:384,:371), then the named process function. `GlobalAlloc for BumpAllocator::{alloc,dealloc}` (:342-363)
is also absent from the emission (verifier installs it at its lib.rs:32-34; Pool gets SDK default heap).
These deployed lifetime-generic/trait functions are named SDK/allocator/compiler/ABI boundaries, not emitted
Aspis logic or independently verified functions. Thus this is a process-dispatch review, not a claim that every
instruction of the ELF, allocator, SDK serialization or entry deserializer is translated. No new source-to-ELF
closure was constructed here.

## Planted check and attempts

`audit.py` inventories all rows, lists direct external call sites, and performs a **bounded textual** duplicate
result-call scan. It compares exact normalized call text in one declaration, requires the result to be used,
skips pairs separated by branch delimiters, and requires an intervening write/CPI for account rereads.
It does not do alias analysis, symbolic argument equality, loop unrolling, interprocedural execution or path
satisfiability. Its silence alone is not a fidelity verdict. `dependencies.tsv` separately reports the real
clear/invoke/get generic sequence; the duplicate-only scan's silence must not be read as silence on that finding.

The positive control is run before unchanged negatives. It copies Pool Funs under W/efx, inserts a first
get and an empty set before the existing get, and branches on the first result while returning the second.
The scan flags the reads at planted Funs lines 23521/23524. An SBF get before clear may differ from the one
after clear; the model's zero-argument term cannot. Both unmodified duplicate scans have zero flags.
The full planted file is in `results-5/`; it was neither compiled nor used as an emission or proof base.

All host jobs used `FV_CAP_G=2 bash $W/fv_slot.sh <attempt> 120 python3 $W/efx/audit.py
$W/efx/inputs $W/efx/results-<n> --plant`. Commands/limits/exit/time/cgroup peaks are in `receipts/`
and summarized in `attempts.tsv`. All reported swaps are zero.

| Attempt | exit | wall seconds | peak RSS KiB | result |
|---|---:|---:|---:|---|
| EFX-scan-1 | 1 | 0.49 | 37836 | parser did not accept axiom name on next line |
| EFX-scan-2 | 1 | 1.82 | 39604 | naive scan included branch-separated builders and unaffected repeated dereferences |
| EFX-scan-3 | 0 | 2.63 | 38632 | positive control fires; both unchanged duplicate controls silent |
| EFX-scan-4 | 0 | 3.17 | 39568 | same controls; expanded Rust spans and added dependency report |
| EFX-scan-5 | 0 | 3.78 | 40140 | include scalar-bound Result Unit payloads in duplicate scan; controls unchanged |

Historical script versions `audit-v1.py` through `audit-v4.py` preserve the scripts for attempts 1-4;
`audit.py` is attempt 5. The final expansion includes calls such as fallible allocation, whose Result
payload contains Unit but whose error result is used. The second scan's findings were examined, not suppressed by name: branch-exclusive
SDK constructors cannot both execute along that straight-line path, and repeated Ref dereferences without a
write/CPI see the same account contents. The bounded rule and those limitations are explicit in the final script.

## Not done

No proof, Rust change, map/trust-row change, gate change, Lean compile, emission, SBF build, validator replay,
devnet transaction, budget/availability test, full observable-trace model, or exhaustive alias/path analysis.
No keys were created or removed. The remaining next step belongs to the soundness lead: decide and repair the
return-data interface/contract, then rerun the pin's gates and fidelity exercise with an appropriate negative
control. This lane does not authorize proof work or declare the pin clean.
