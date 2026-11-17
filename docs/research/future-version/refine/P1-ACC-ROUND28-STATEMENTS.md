# P1-ACC Round 28: computed Pool runtime log

Status: target not yet established. The logging instance, generic monadic simulation,
exact successful Pool-runtime log and proposed owner contract compile. The requested
ALL-root-CPI bridge is not established: verifier-host CPIs use a separate runtime.
No row was adopted. The settlement corollary is proved for present withdrawal plans;
private terminal transfers have no settlement plan and are not silently removed.

## Every theorem: full statement and source location

### `projects_refl` — `docs/research/future-version/lean/refine/AspisPoolLoggedRuntime28.lean:72`

```lean
theorem projects_refl {A : Type} (x : Result A) : Projects id x x
```

### `projects_return` — `docs/research/future-version/lean/refine/AspisPoolLoggedRuntime28.lean:75`

```lean
theorem projects_return {A B : Type} (erase : A → B) (a : A) :
    Projects erase (.ok a) (.ok (erase a))
```

### `projects_bind` — `docs/research/future-version/lean/refine/AspisPoolLoggedRuntime28.lean:80`

```lean
theorem projects_bind {A B C D : Type} (erase : A → B) (out : C → D)
    (x : Result A) (y : Result B) (f : A → Result C) (g : B → Result D)
    (head : Projects erase x y)
    (tail : ∀ a, Projects out (f a) (g (erase a))) :
    Projects out (x >>= f) (y >>= g)
```

### `appendCall_projects` — `docs/research/future-version/lean/refine/AspisPoolLoggedRuntime28.lean:92`

```lean
theorem appendCall_projects {R A : Type} (r : R) (log : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) :
    Projects eraseState (appendCall r log call record) call
```

### `appendCall_returned` — `docs/research/future-version/lean/refine/AspisPoolLoggedRuntime28.lean:99`

```lean
theorem appendCall_returned {R A : Type} (r s : R) (log : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (a : A)
    (h : call = .ok (a,s)) :
    appendCall r log call record = .ok (a,(s,log ++ [record r s a]))
```

### `seed_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:27`

```lean
theorem seed_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R))
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) :
    Projects eraseState
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst)
        (r,log) payer account base seed system size owner seeds rent)
      (processor.create_or_allocate_with_seed_copy_with_rent_v1 inst
        r payer account base seed system size owner seeds rent)
```

### `marker_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:40`

```lean
theorem marker_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (program : solana_pubkey.Pubkey)
    (master : solana_account_info.AccountInfo) (seeds : Slice (Slice U8))
    (marker payer system : solana_account_info.AccountInfo)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent) :
    Projects eraseState
      (processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst)
        (r,log) program master seeds marker payer system planned rent)
      (processor.create_pair_forest_nullifier_marker_if_needed_v1 inst
        r program master seeds marker payer system planned rent)
```

### `prepare_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:54`

```lean
theorem prepare_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) :
    Projects eraseState
      (pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r,log))
      (pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r)
```

### `settle_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:65`

```lean
theorem settle_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) :
    Projects eraseState
      (pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start plan)
      (pair_forest.settle_terminal_withdrawal_v1 inst r accounts master start plan)
```

### `handler_host_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:79`

```lean
theorem handler_host_simulation {R H : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) (host : H) :
    Projects eraseHost
      (pair_forest.process_pair_forest_terminal_with_host_v1 (logged inst) hostInst
        program accounts data slot rent (r,log) host)
      (pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst
        program accounts data slot rent r host)
```

### `handler_simulation` — `docs/research/future-version/lean/refine/AspisPoolLoggedSimulation28.lean:98`

```lean
theorem handler_simulation {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r : R) (log : List (CallRecord R)) :
    Projects eraseState
      (pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent (r,log))
      (pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r)
```

### `appendCall_inv` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:7`

```lean
theorem appendCall_inv {R A : Type} (r s : R) (log out : List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (a : A)
    (h : appendCall r log call record = .ok (a,(s,out))) :
    call = .ok (a,s) ∧ out = log ++ [record r s a]
```

### `handler_success_logged` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:25`

```lean
theorem handler_success_logged {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r =
      .ok (answer,s)) :
    ∃ log, pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log))
```

### `handler_runtime_stages` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:44`

```lean
theorem handler_runtime_stages {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts
      data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtimeOut) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ())
```

### `settlement_log` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:75`

```lean
theorem settlement_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start (some p) =
      .ok (.Ok (),(s,out))) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize) (poolBytes : Slice U8)
      (v d : account_write.AccountCopyV1),
      inst.invoke_signed_copy_two_v1 r p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize = .ok (.Ok (v,d),s) ∧
      out = log ++ [.invoke_signed_copy_two_v1 r s p.instruction (Array.to_slice infos)
        (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (v,d))]
```

### `settlement_none` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:94`

```lean
theorem settlement_none {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r : R) (log : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize) :
    pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start none =
      .ok (.Ok (),(r,log))
```

### `settlement_log_nonempty` — `docs/research/future-version/lean/refine/AspisPoolLoggedCalls28.lean:102`

```lean
theorem settlement_log_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (r s : R) (log out : List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r,log) accounts master start (some p) =
      .ok (.Ok (),(s,out))) : out ≠ []
```

### `seed_trace_log` — `docs/research/future-version/lean/refine/AspisPoolLoggedSeed28.lean:51`

```lean
theorem seed_trace_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (initial final : R × List (CallRecord R))
    (copy : account_write.AccountCopyV1)
    (trace : SeedCreationCalls (logged inst) payer account base system seed size owner seeds initial copy final) :
    ∃ calls, final.2 = initial.2 ++ calls ∧
      LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy final.1 calls
```

### `seed_creation_log` — `docs/research/future-version/lean/refine/AspisPoolLoggedSeed28.lean:89`

```lean
theorem seed_creation_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R)) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) initial
      payer account base seed system size owner seeds rent = .ok (.Ok copy,final)) :
    ∃ calls, final.2 = initial.2 ++ calls ∧
      LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy final.1 calls
```

### `marker_log` — `docs/research/future-version/lean/refine/AspisPoolTerminalLog28.lean:24`

```lean
theorem marker_log {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (master : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (marker payer system : solana_account_info.AccountInfo)
    (planned ready : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R)) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) initial program
      master seeds marker payer system planned rent = .ok (.Ok (ready,created),final)) :
    ready = planned ∧ MarkerLog inst program master seeds marker payer system rent initial final created
```

### `settlement_log_split` — `docs/research/future-version/lean/refine/AspisPoolTerminalLog28.lean:53`

```lean
theorem settlement_log_split {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged inst) initial accounts master start plan =
      .ok (.Ok (),final)) : SettlementLog inst initial final plan
```

### `terminal_log_exact` — `docs/research/future-version/lean/refine/AspisPoolTerminalLog28.lean:70`

```lean
theorem terminal_log_exact {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (out : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (.Ok (),(s,out))) :
    ∃ inputs layout ready plan created middle master marker payer system planned,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 (logged inst) program accounts inputs rent (r,[]) =
        .ok (.Ok (layout,ready,plan,created),middle) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) (r,[]) program
        master (terminalMarkerSeeds inputs) marker payer system planned rent =
          .ok (.Ok (ready,created),middle) ∧
      MarkerLog inst program master (terminalMarkerSeeds inputs) marker payer system rent
        (r,[]) middle created ∧
      SettlementLog inst middle (s,out) plan
```

### `bodyOfLog_children` — `docs/research/future-version/lean/refine/contracts/RuntimeCpi_children28.lean:55`

```lean
theorem bodyOfLog_children {R : Type} (empty : PhysicalAccountState)
    (frames : CallRecord R → FrameData) (log : List (CallRecord R)) :
    directCalls22 (bodyOfLog empty frames log) = log.map (frameCall frames)
```

### `children28_satisfier` — `docs/research/future-version/lean/refine/contracts/RuntimeCpi_children28.lean:90`

```lean
theorem children28_satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (frames : CallRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log))) :
    AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
      (.call ix accounts signers empty empty true (bodyOfLog empty frames log))
```

### `children28_erased_violator` — `docs/research/future-version/lean/refine/contracts/RuntimeCpi_children28.lean:109`

```lean
theorem children28_erased_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (frames : CallRecord R → FrameData) (empty : PhysicalAccountState)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (answer : core.result.Result Unit solana_program_error.ProgramError) (log : List (CallRecord R))
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent
      (r,[]) = .ok (answer,(s,log))) (nonempty : log ≠ []) :
    ¬ AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
      (erasedRoot24 ix accounts signers empty)
```

### `present_settlement_nonempty` — `docs/research/future-version/lean/refine/contracts/RuntimeCpi_children28.lean:127`

```lean
theorem present_settlement_nonempty {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (h : SettlementLog inst initial final (some plan)) : final.2 ≠ []
```

## Classification, assumptions, and limits

- `projects_refl`, `projects_return`, `projects_bind`: generic mathematical monad
  projection laws. `head` and `tail` in bind are local composition premises, proved
  at every concrete call site; they are not assumed for the handler.
- `appendCall_projects`, `appendCall_returned`, `appendCall_inv`: local authored
  logging-runtime helpers. Arbitrary underlying Result computations are preserved,
  including visible effects and divergence. `h` is exactly the displayed returned
  primitive equation, not a claim of runtime fidelity.
- `seed_simulation`, `marker_simulation`, `prepare_simulation`, `settle_simulation`,
  `handler_host_simulation`, `handler_simulation`: local emitted-source refinements,
  generic over R, inst, inputs and initial log (and H/hostInst/host where relevant).
  No behavioral hypotheses, PlatformWord64, clone contract, or runtime trust row.
  Erasure is equality of the full X20 Result computation. The host computation and
  H trajectory are unchanged; the host is NOT instrumented by the Pool instance.
- `handler_success_logged`: successful-result corollary for the exact public emitted
  handler, starting with an empty log; `answer` may be Ok or ProgramError. The only
  premise is the displayed original emitted returned evaluation. Log existence and
  final R equality are proved, not supplied. A separate successful pinned input is
  not constructed. Intermediate R endpoints and actual primitive equations are
  retained by CallRecord and the derived LoggedSeedCalls/SettlementLog, not inferred
  merely from final-state equality.
- `handler_runtime_stages`: local source control-flow theorem from successful emitted
  evaluation (`h`); final runtime is exactly the settlement endpoint. No external
  behavior assumed.
- `settlement_log`, `settlement_none`, `settlement_log_nonempty`: local source
  refinements, exact some/none split. Nonempty requires the some-plan successful
  branch explicitly displayed in h. The instruction, five ordered account infos,
  literal signer seed slices, 0/2 copy indices and returned copies are recorded.
- `seed_trace_log`: local conversion of the existing source-derived SeedCreationCalls
  trace to its exact record list and underlying primitive equations. Its trace
  premise is discharged by seed_creation_calls in seed_creation_log.
- `seed_creation_log`, `marker_log`, `terminal_log_exact`: local source refinements
  of returned successful execution. Retained named boundary:
  `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` only, exactly as in accepted
  seed_creation_calls. This is the S2TrustedSdkBorrow clone row: Rust AccountInfo
  Clone preserves key/owner/flags and shares Rc lamport/data cells; it is needed
  to name the creation infos as [payer,account,base,system]. It carries no call order
  or whole-handler conclusion. No new behavioral boundary is added. Without this
  row, the logger/simulation still records exact actual clone outputs, but the
  existing source trace's original-AccountInfo naming is conditional on the row.
- `bodyOfLog_children`: synthetic tree/list construction theorem, not validator
  validity, endpoint threading, privilege derivation or physical effects.
- `children28_satisfier`: synthetic framed tree satisfies the proposed row for each
  supplied returned source run. The h premise fixes a successful returned Result
  computation, with arbitrary inner answer; a new actual successful input and a
  validator-valid synthetic tree are NOT claimed. frames/empty/ix/signers are DATA.
- `children28_erased_violator`: the exact erasedRoot24 from realised_without_cpi24
  violates the proposed row when the computed source log is nonempty. h and
  nonempty are explicit; nonempty is not silently inferred for all terminal runs.
  This is a conditional exclusion, not an adopted source-to-validator bridge.
- `present_settlement_nonempty`: pure list consequence of the proved present-plan
  SettlementLog conclusion; its local h is that conclusion, not a new trust row.

All other parameters are arbitrary typed input/result/frame data. No structure
or class stores an unproved call-log theorem. FrameData has only signers, physical
endpoints and child-body data; it asserts no relation or validity. The proposed
children28 Prop is intentionally the open owner row, never an axiom or an adopted
hypothesis in any simulation or log-characterization theorem.

## Required scope findings

PoolCpiRuntimeV1 (pinned Types.lean:1609) has exactly seven invoking methods and
no non-invoking method. logged calls the corresponding inst method once and
appends a singleton with method constructor, complete arguments, typed result,
and before/after R. Successful calls and returned ProgramError calls both append.
An Aeneas outer failure/divergence returns no (R, log) in this interface; therefore
there is no returned log claiming to retain that non-returning prefix. Full
Result/effect equality under erasure is nevertheless proved by monad laws.

The complete Pool-method log is computed. Successful terminal control flow gives
zero/one/two/three marker records followed by zero/one settlement records, exactly
as the existing three source-call modules specify. Existing-marker preparation
has zero Pool calls; a private transfer's planner returns Ok none (accepted
transfer_plan_none), and settle_terminal_withdrawal_v1 none returns success without
any runtime call (fresh settlement_none). No full successful pinned private-transfer
fixture is constructed here. Accordingly this record does not claim an unconditional
settlement-transfer or nonempty-log theorem for ALL successful terminal requests.
The whole log's present-plan branch contains the exact settlement as its final
record; nonemptiness is proved for that branch.

The real public host is separate: pinned Funs.lean:25326 calls the terminal
verification dispatch; Funs.lean:23419 calls PairForestVerifierRuntimeV1's
invoke_for_return_data_v1; Funs.lean:23512-23521 calls the opaque
account_write.invoke_for_return_data_v1. This invocation is outside all seven
PoolCpiRuntimeV1 methods. At Rust pin 3df10bfced17, pair_forest_dispatch.rs:278-285
implements that separate runtime and delegates to the account_write boundary.
A Pool-only logger cannot record the verifier-host invocation merely by substituting
logged inst in process_pair_forest_terminal_v1. The same host is intentionally
preserved by the generic simulation. Thus the proposed equality to ALL validator
root children cannot be claimed as the one real-runtime row for this incomplete
instrumentation. No call is fabricated in the logger, no validator child is
silently filtered, and no model/emission change is made to force equality.

The next concrete deliverable is to instrument the independent verifier runtime /
terminal-host verification call as well and prove the combined ordered log, then
present that complete-log row to the owner. This extends the instrumentation route;
it does not require revising the probability bound or adding whole-handler order
as an unproved theorem premise. Per-CPI effects can then read actual complete
records and adopted frames.

## Validation and reuse

- `AspisPoolLoggedRuntime28`: `P1-ACC-r28-runtime-3`, exit 0, wall 0:01.19, peak RSS 2756676 KiB, swaps 0.
- `AspisPoolLoggedSimulation28`: `P1-ACC-r28-simulation-4`, exit 0, wall 0:03.63, peak RSS 2790896 KiB, swaps 0.
- `AspisPoolLoggedCalls28`: `P1-ACC-r28-calls-4`, exit 0, wall 0:01.36, peak RSS 2761836 KiB, swaps 0.
- `AspisPoolLoggedSeed28`: `P1-ACC-r28-seed-5`, exit 0, wall 0:01.16, peak RSS 2743020 KiB, swaps 0.
- `AspisPoolTerminalLog28`: `P1-ACC-r28-terminal-1`, exit 0, wall 0:01.18, peak RSS 2746988 KiB, swaps 0.
- `contracts/RuntimeCpi_children28`: `P1-ACC-r28-children-2`, exit 0, wall 0:01.90, peak RSS 4691708 KiB, swaps 0.
- `AspisPoolLoggedAudit28`: `P1-ACC-r28-audit-2`, exit 0, wall 0:01.75, peak RSS 4664184 KiB, swaps 0.

Each launch checked HOLD absent, used FV_CAP_G=8 fv_slot.sh, timeout 240,
-j1 -M7000 -DElab.async=false, MemoryHigh=6 GiB, MemoryMax=8 GiB,
MemorySwapMax=0. Exactly one lane scope at a time. No memory failure or cap raise.
COMPILES records all failed development attempts and final outputs with command,
source hash/revision, LEAN_PATH, wall/RSS/swap, admission, cgroup peak and events.
FINAL names one clean receipt per committed new Lean source. EXTERNALS freshly
maps every final fully qualified printed axiom to the unchanged pinned trust rows;
no unapproved axiom. INPUTS freshly checks unchanged refinement sources, cites
accepted receipts, and records all four emission pins and X20 path hash.

No unchanged full regression, frozen-manifest replay, runtime/adversarial suite,
SBF rebuild, native history or package build ran. The one final audit consumes the
compiled new dependency closure and prints every full theorem and axiom list.
The original probability theorem and all inherited files are unchanged.

Out of scope: per-CPI effects (round 29); revising the bound; native history;
POOL-VAULT-CONFIG21. No Rust, emitted Lean, Aeneas/library, keys/accounts or
runtime trust-adoption status changed. Only this branch is pushed.

## Final full-name statement and axiom audit

```text
@AspisRefine.Pool.Logged28.projects_refl : ∀ {A : Type} (x : Aeneas.Std.Result A),
  AspisRefine.Pool.Logged28.Projects id x x
'AspisRefine.Pool.Logged28.projects_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.Pool.Logged28.projects_return : ∀ {A B : Type} (erase : A → B) (a : A),
  AspisRefine.Pool.Logged28.Projects erase (Aeneas.Std.Result.ok a) (Aeneas.Std.Result.ok (erase a))
'AspisRefine.Pool.Logged28.projects_return' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.Pool.Logged28.projects_bind : ∀ {A B C D : Type} (erase : A → B) (out : C → D) (x : Aeneas.Std.Result A)
  (y : Aeneas.Std.Result B) (f : A → Aeneas.Std.Result C) (g : B → Aeneas.Std.Result D)
  (head : AspisRefine.Pool.Logged28.Projects erase x y)
  (tail : ∀ (a : A), AspisRefine.Pool.Logged28.Projects out (f a) (g (erase a))),
  AspisRefine.Pool.Logged28.Projects out (x >>= f) (y >>= g)
'AspisRefine.Pool.Logged28.projects_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
@AspisRefine.Pool.Logged28.appendCall_projects : ∀ {R A : Type} (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)) (call : Aeneas.Std.Result (A × R))
  (record : R → R → A → AspisRefine.Pool.Logged28.CallRecord R),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisRefine.Pool.Logged28.appendCall r log call record) call
'AspisRefine.Pool.Logged28.appendCall_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Logged28.appendCall_returned : ∀ {R A : Type} (r s : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)) (call : Aeneas.Std.Result (A × R))
  (record : R → R → A → AspisRefine.Pool.Logged28.CallRecord R) (a : A) (h : call = Aeneas.Std.Result.ok (a, s)),
  AspisRefine.Pool.Logged28.appendCall r log call record = Aeneas.Std.Result.ok (a, s, log ++ [record r s a])
'AspisRefine.Pool.Logged28.appendCall_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Logged28.seed_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (payer account base system : AspisX2.solana_account_info.AccountInfo) (seed : Aeneas.Std.Str)
  (size : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (rent : AspisX2.solana_rent.Rent),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisX2.processor.create_or_allocate_with_seed_copy_with_rent_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log)
      payer account base seed system size owner seeds rent)
    (AspisX2.processor.create_or_allocate_with_seed_copy_with_rent_v1 inst r payer account base seed system size owner
      seeds rent)
'AspisRefine.Pool.Logged28.seed_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.marker_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)) (program : solana_pubkey.Pubkey)
  (master : AspisX2.solana_account_info.AccountInfo) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (marker payer system : AspisX2.solana_account_info.AccountInfo)
  (planned : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1) (rent : AspisX2.solana_rent.Rent),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log)
      program master seeds marker payer system planned rent)
    (AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 inst r program master seeds marker payer system
      planned rent)
'AspisRefine.Pool.Logged28.marker_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Logged28.prepare_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (rent : AspisX2.solana_rent.Rent) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisX2.pair_forest.prepare_terminal_marker_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts inputs rent
      (r, log))
    (AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r)
'AspisRefine.Pool.Logged28.prepare_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Logged28.settle_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisX2.pair_forest.settle_terminal_withdrawal_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log) accounts master
      start plan)
    (AspisX2.pair_forest.settle_terminal_withdrawal_v1 inst r accounts master start plan)
'AspisRefine.Pool.Logged28.settle_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.handler_host_simulation : ∀ {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)) (host : H),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseHost
    (AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 (AspisRefine.Pool.Logged28.logged inst) hostInst
      program accounts data slot rent (r, log) host)
    (AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts data slot rent r host)
'AspisRefine.Pool.Logged28.handler_host_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.handler_simulation : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)),
  AspisRefine.Pool.Logged28.Projects AspisRefine.Pool.Logged28.eraseState
    (AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
      slot rent (r, log))
    (AspisX2.pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r)
'AspisRefine.Pool.Logged28.handler_simulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.appendCall_inv : ∀ {R A : Type} (r s : R)
  (log out : List (AspisRefine.Pool.Logged28.CallRecord R)) (call : Aeneas.Std.Result (A × R))
  (record : R → R → A → AspisRefine.Pool.Logged28.CallRecord R) (a : A)
  (h : AspisRefine.Pool.Logged28.appendCall r log call record = Aeneas.Std.Result.ok (a, s, out)),
  call = Aeneas.Std.Result.ok (a, s) ∧ out = log ++ [record r s a]
'AspisRefine.Pool.Logged28.appendCall_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Logged28.handler_success_logged : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent r =
      Aeneas.Std.Result.ok (answer, s)),
  ∃ log,
    AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
        slot rent (r, []) =
      Aeneas.Std.Result.ok (answer, s, log)
'AspisRefine.Pool.Logged28.handler_success_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.handler_runtime_stages : ∀ {R H : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (hostInst : AspisX2.pair_forest.PairForestTerminalHostV1 H) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (runtime runtimeOut : R) (host hostOut : H)
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts data slot rent runtime
        host =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut, hostOut)),
  ∃ inputs layout marker plan created runtime1 host1 verified master markerImage,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, marker, plan, created), runtime1) ∧
        AspisX2.pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, host1) ∧
          accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
            AspisX2.pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), runtimeOut) ∧
              AspisX2.nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker =
                  Aeneas.Std.Result.ok markerImage ∧
                AspisX2.pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage
                    created =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())
'AspisRefine.Pool.Logged28.handler_runtime_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.settlement_log : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (r s : R)
  (log out : List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.settle_terminal_withdrawal_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log) accounts master
        start (Option.some p) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s, out)),
  ∃ infos poolBytes v d,
    inst.invoke_signed_copy_two_v1 r p.instruction infos.to_slice (AspisRefine.Pool.terminalSettlementSeeds poolBytes p)
          0#usize 2#usize =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (v, d), s) ∧
      out =
        log ++
          [AspisRefine.Pool.Logged28.CallRecord.invoke_signed_copy_two_v1 r s p.instruction infos.to_slice
              (AspisRefine.Pool.terminalSettlementSeeds poolBytes p) 0#usize 2#usize
              (Aeneas.Std.core.result.Result.Ok (v, d))]
'AspisRefine.Pool.Logged28.settlement_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.settlement_none : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R) (r : R)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize),
  AspisX2.pair_forest.settle_terminal_withdrawal_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log) accounts master
      start Option.none =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), r, log)
'AspisRefine.Pool.Logged28.settlement_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.settlement_log_nonempty : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (r s : R) (log out : List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (p : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.settle_terminal_withdrawal_v1 (AspisRefine.Pool.Logged28.logged inst) (r, log) accounts master
        start (Option.some p) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s, out)),
  out ≠ []
'AspisRefine.Pool.Logged28.settlement_log_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.seed_trace_log : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (payer account base system : AspisX2.solana_account_info.AccountInfo) (seed : Aeneas.Std.Str)
  (size : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R)) (copy : AspisX2.account_write.AccountCopyV1)
  (trace :
    AspisRefine.Pool.SeedCreationCalls (AspisRefine.Pool.Logged28.logged inst) payer account base system seed size owner
      seeds initial copy final),
  ∃ calls,
    final.2 = initial.2 ++ calls ∧
      AspisRefine.Pool.Logged28.LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy
        final.1 calls
'AspisRefine.Pool.Logged28.seed_trace_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer]
@AspisRefine.Pool.Logged28.seed_creation_log : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (payer account base system : AspisX2.solana_account_info.AccountInfo) (seed : Aeneas.Std.Str)
  (size : Aeneas.Std.Usize) (owner : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (rent : AspisX2.solana_rent.Rent) (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_with_seed_copy_with_rent_v1 (AspisRefine.Pool.Logged28.logged inst) initial
        payer account base seed system size owner seeds rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, final)),
  ∃ calls,
    final.2 = initial.2 ++ calls ∧
      AspisRefine.Pool.Logged28.LoggedSeedCalls inst payer account base system seed size owner seeds initial.1 copy
        final.1 calls
'AspisRefine.Pool.Logged28.seed_creation_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.marker_log : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (program : solana_pubkey.Pubkey)
  (master : AspisX2.solana_account_info.AccountInfo) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (marker payer system : AspisX2.solana_account_info.AccountInfo)
  (planned ready : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1) (rent : AspisX2.solana_rent.Rent)
  (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R)) (created : Option Aeneas.Std.Usize)
  (h :
    AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst) initial
        program master seeds marker payer system planned rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (ready, created), final)),
  ready = planned ∧
    AspisRefine.Pool.Logged28.MarkerLog inst program master seeds marker payer system rent initial final created
'AspisRefine.Pool.Logged28.marker_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
@AspisRefine.Pool.Logged28.settlement_log_split : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (master : AspisX2.solana_account_info.AccountInfo) (start : Aeneas.Std.Usize)
  (plan : Option AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h :
    AspisX2.pair_forest.settle_terminal_withdrawal_v1 (AspisRefine.Pool.Logged28.logged inst) initial accounts master
        start plan =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), final)),
  AspisRefine.Pool.Logged28.SettlementLog inst initial final plan
'AspisRefine.Pool.Logged28.settlement_log_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
@AspisRefine.Pool.Logged28.terminal_log_exact : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice Aeneas.Std.U8)
  (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (out : List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
        slot rent (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), s, out)),
  ∃ inputs layout ready plan created middle master marker payer system planned,
    AspisX2.pair_forest.load_terminal_inputs_v1 program accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      AspisX2.pair_forest.prepare_terminal_marker_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts inputs
            rent (r, []) =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (layout, ready, plan, created), middle) ∧
        AspisX2.processor.create_pair_forest_nullifier_marker_if_needed_v1 (AspisRefine.Pool.Logged28.logged inst)
              (r, []) program master (AspisRefine.Pool.terminalMarkerSeeds inputs) marker payer system planned rent =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (ready, created), middle) ∧
          AspisRefine.Pool.Logged28.MarkerLog inst program master (AspisRefine.Pool.terminalMarkerSeeds inputs) marker
              payer system rent (r, []) middle created ∧
            AspisRefine.Pool.Logged28.SettlementLog inst middle (s, out) plan
'AspisRefine.Pool.Logged28.terminal_log_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.bodyOfLog_children : ∀ {R : Type} (empty : AspisX2.PhysicalAccountState)
  (frames : AspisRefine.Pool.Logged28.CallRecord R → AspisRefine.Pool.Logged28.FrameData)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R)),
  AspisRefine.Payment.directCalls22 (AspisRefine.Pool.Logged28.bodyOfLog empty frames log) =
    List.map (AspisRefine.Pool.Logged28.frameCall frames) log
'AspisRefine.Pool.Logged28.bodyOfLog_children' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisRefine.Pool.Logged28.children28_satisfier : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (frames : AspisRefine.Pool.Logged28.CallRecord R → AspisRefine.Pool.Logged28.FrameData)
  (empty : AspisX2.PhysicalAccountState) (ix : AspisX2.solana_instruction.Instruction)
  (signers : List solana_pubkey.Pubkey)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
        slot rent (r, []) =
      Aeneas.Std.Result.ok (answer, s, log)),
  AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
    (AspisRefine.Payment.Execution21.call ix accounts signers empty empty Bool.true
      (AspisRefine.Pool.Logged28.bodyOfLog empty frames log))
'AspisRefine.Pool.Logged28.children28_satisfier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.children28_erased_violator : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (program : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (slot : Aeneas.Std.U64) (rent : AspisX2.solana_rent.Rent) (r s : R)
  (frames : AspisRefine.Pool.Logged28.CallRecord R → AspisRefine.Pool.Logged28.FrameData)
  (empty : AspisX2.PhysicalAccountState) (ix : AspisX2.solana_instruction.Instruction)
  (signers : List solana_pubkey.Pubkey)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError)
  (log : List (AspisRefine.Pool.Logged28.CallRecord R))
  (h :
    AspisX2.pair_forest.process_pair_forest_terminal_v1 (AspisRefine.Pool.Logged28.logged inst) program accounts data
        slot rent (r, []) =
      Aeneas.Std.Result.ok (answer, s, log))
  (nonempty : log ≠ []),
  ¬AspisContracts.RuntimeCpi.children28 inst program accounts data slot rent r frames
      (AspisRefine.Payment.erasedRoot24 ix accounts signers empty)
'AspisRefine.Pool.Logged28.children28_erased_violator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
@AspisRefine.Pool.Logged28.present_settlement_nonempty : ∀ {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
  (initial final : R × List (AspisRefine.Pool.Logged28.CallRecord R))
  (plan : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
  (h : AspisRefine.Pool.Logged28.SettlementLog inst initial final (Option.some plan)), final.2 ≠ []
'AspisRefine.Pool.Logged28.present_settlement_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
@AspisContracts.RuntimeCpi.children28 : {R : Type} →
  (inst : AspisX2.processor.PoolCpiRuntimeV1 R) →
    (program : solana_pubkey.Pubkey) →
      (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
        (data : Aeneas.Std.Slice Aeneas.Std.U8) →
          (slot : Aeneas.Std.U64) →
            (rent : AspisX2.solana_rent.Rent) →
              (runtime : R) →
                (frames : AspisRefine.Pool.Logged28.CallRecord R → AspisRefine.Pool.Logged28.FrameData) →
                  (root : AspisRefine.Payment.Execution21) → Prop
'AspisContracts.RuntimeCpi.children28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]

```

Status: target not yet established.
