# Lane F2: fidelity run of ASPIS-PIN-RULES section 3 for the Pool program

Status: target not yet established. This is a test record. Nothing in it is a proof, and an emitted definition
that reproduces the Rust on an input is not a verified definition.

Branch `aspis/f2-fidelity-pool-20261114` (from `future-version` f8c521f75ed). Host directory `W/f2`
(`W` = `~/project-offloads/future-version-20261111`). Every host job ran in one `fv_slot.sh` scope (MemoryMax 8G,
no swap); attempt names start with `F2-`.

## S0. Design

### What is executed

The emitted Pool definitions of the X7 run on 4dceeaab48e (`W/x7/runs/4dceeaab48e/pool/aeneas/raw/AspisX2`; the
Pool and statement sources it translates are unchanged at the head 0e08c52c3ca):

| File | sha256 | Use |
|---|---|---|
| `Types.lean` | e6acdb393f1da8540629560a15507944f06340417167a146369347fc5a59eca5 | byte copy, compiled unedited |
| `Funs.lean` | 6504610852b86a06f549ac542fd65b438109a1a65294f1220d6faef14e332bd7 | byte copy, compiled unedited |
| `TypesExternal_Template.lean` | cc468c968a4196ad6cb03695ca11e41ef5bdef38d3229bf83263ad2badba4e8c | interface; realised by `pkg/AspisX2/TypesExternal.lean` |
| `FunsExternal_Template.lean` | bd5f7c40ee27b0c3a391972e530cf47de1b1f4bd771c96066a9e31d035666edb | interface; realised by `pkg/AspisX2/FunsExternal.lean` |

`Funs.lean` is the same text as X2d's emission `X2d-pool-2` (same sha256). The compile script copies the two
emitted files and refuses to run if a copy differs from the raw file by hash (`bin/f2_compile.sh`); the hashes
of every compiled input are in each build's `inputs.sha256`.

### Entry points

The four instruction handlers are reached from one entry, `AspisX2.processor.process_instruction` (Funs.lean line
28980), through `processor.dispatch_pool_instruction_v1` (28878), which passes the runtime instance
`processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1` (28852) to each:

| Tag | Handler (Funs.lean line) |
|---|---|
| `AS8I` initialize | `pair_forest.process_pair_forest_initialize_with_runtime_v1` (28436) |
| `AS8C` checkpoint | `pair_forest.process_pair_forest_checkpoint_with_runtime_v1` (28658) |
| `AS8D` deposit | `pair_forest.process_pair_forest_deposit_with_runtime_v1` (20259) |
| `ASQ8` settlement | `pair_forest.process_pair_forest_terminal_v1` (27138) |

The harness calls the entry point, never a handler directly, so the dispatch is part of what is executed.

### Runtime boundary items reached

`s0/s0-externals.tsv`: the 69 rows of the X7 `externals.tsv`, with the realisation kind and, per handler, whether
the text-level call graph of `Funs.lean` reaches the item (`bin/f2_reach.py`; a handler generic in its runtime is
taken together with the runtime instance the dispatcher passes; raw output `s0/s0-reach.txt`). From the entry: 67
of 69 (not reached: `Shared0Slice.Insts.CoreCmpPartialEqArray.eq`, `core.mem.maybe_uninit.MaybeUninit`). The
runtime boundary items:

- account reads: `AccountInfo.impl.lamports`, `data_len`, `data_is_empty`, `try_borrow_data` (all four handlers);
  the `owner`, `key`, `is_signer`, `is_writable`, `executable` fields are read directly from the `AccountInfo`
  structure (Types.lean 1166-1174);
- the write boundary `account_write.write_account_data_v1` (all four handlers); there is no lamports boundary in
  the Pool (write-boundary.md);
- the stack-height wrapper `processor.runtime_stack_height_v1` (entry);
- sysvars: `Rent.Insts.Solana_sysvarSysvar.get` (dispatch and `create_or_allocate_pda`), `Clock...get`
  (dispatch, settlement);
- cross-program calls: `solana_program.program.invoke` and `invoke_signed` (all four handlers, through the
  runtime instances), `set_return_data` and `get_return_data` (entry; settlement's verifier call).

### The package

`pkg/` (copied to the host as `W/f2/pkg`): the two emitted modules are imported unedited; the package supplies

- `AspisX2/TypesExternal.lean`, `AspisX2/FunsExternal.lean`: one executable definition for each of the 69
  externals, same name and namespace as the template, each citing the Rust source it realises;
- `F2/Base.lean`: SHA-256, base58, the ed25519 curve test, program-derived addresses, `create_with_seed`, UTF-8
  validation (sources cited in the file);
- `F2/Runtime.lean`: the fixture reader, the run's state, the runtime's CPI checks, the System program and the
  SPL Token instructions the Pool calls, the write boundary's byte contract;
- `F2Main.lean`: the driver.

Signature check (`bin/f2_sigcheck.py`, run on the Mac against the raw templates): every template declaration has
a package definition with the template's signature text, and nothing else is declared at the root.
TypesExternal: 9 of 9, 4 identical, 5 with `Type _` written `Type`; FunsExternal: 60 of 60, 57 identical, 3 with
`Type _` written `Type`. The check was first run on a planted copy (one signature changed to `Std.U32`, one
declaration removed, one universe changed on a name not in the allowed list): it reported exactly those three
and exited 1 (`s0/sigcheck-planted.txt`).

### Realisation rules

- Value model. `alloc.rc.Rc T`, `core.cell.RefCell T` and `core.cell.Ref T` are realised as `T`: an
  `Rc<RefCell<&mut [u8]>>` field of an `AccountInfo` is the bytes it holds. A read of an account by the emitted
  code is a function of the `AccountInfo` value it passes; the emitted signatures give it nothing else.
- Account state is one value (`F2.State`: every account of the instruction by key, the return data, the effects
  in order). The emitted externals return no state (`write_account_data_v1 : AccountInfo -> Usize -> Usize ->
  Slice U8 -> Result (Result Unit ProgramError)`), so the harness threads the state value through the run in one
  reference cell, updated in call order by the four effectful realisations (`invoke`, `invoke_signed`,
  `set_return_data`, the write boundary); these are `@[implemented_by]` unsafe functions marked `never_extract`
  and `noinline`, and their logical bodies are `fail .undef`, never executed.
- The write boundary executes the section 5 contract: the account's data becomes the old data with the bytes
  spliced in at `start..end`; nothing else changes; a range outside the data or of another length than the
  bytes is the Rust text's panic. A write to an account the Pool does not own or that is not writable is recorded
  as the runtime error it causes when the instruction ends. A failed borrow cannot occur in the value model (no
  borrow is ever live), which is recorded as a limit.
- Cross-program calls: the runtime's checks (callee and every account in the caller's instruction, privilege
  escalation, signer seeds through `create_program_address` with the Pool's id), then the callee on the state:
  the System program (create_account, transfer, allocate, assign and the seeded forms) and SPL Token
  (InitializeAccount3, TransferChecked, Transfer), following the cited sources. The verifier program is not
  executed: its result is a fixture value. A failing callee aborts the instruction (the runtime's behaviour).
- Constants of the run from the fixture: the Clock and Rent sysvars, `get_return_data` (a constant in the
  emission), the stack height.
- Outcome: an error, a panic of the emitted code (`fail`, the runtime's `ProgramFailedToComplete`), an aborted
  call or a recorded runtime error discards every change; the post-state is then the pre-state.

### Fixtures and the Rust side

`bin/f2_fixtures.py` writes one spec per case from `W/devnet/PIN2_TRANSACTIONS.json` (the file the round gate's
replay steps read). `bin/f2_pool_replay.rs` (built in a copy of X2d's tool tree, recipe of
`fv_x2d_tool_build.sh`) runs the spec's instruction on the head Pool ELF
(6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a, `W/out/PL-nx7/artifacts/aspis_pool.so`) in
LiteSVM 0.16.0 with X2d's settings and writes both the Lean fixture (every account of the instruction as the
runtime holds it when the instruction starts, the fee payer after the fee; the Clock and Rent sysvars) and the
Rust outcome (result, every account's post-state, return data, the Pool's cross-program calls). The Lean run
reads the same fixture. `bin/f2_compare.py` compares the two outputs field by field.

### Reads after a cross-program call (text analysis of the emission, not an execution)

In the emission every account read is a function of an `AccountInfo` value, and a cross-program call returns no
account values (`invoke : Instruction -> Slice AccountInfo -> Result (Result Unit ProgramError)`). In the Rust on
Solana the runtime writes the callee's changes (lamports, data, data length, owner) back into the caller's
`AccountInfo` memory, and the Pool reads some accounts again after a call. X2d's `fv_emit_read_after_write.py`,
unchanged, with the two call externals given as its "write" names and the four account-read externals as its
"read" names, lists these places (`s0/read-after-cpi.txt`, exit 1 for every handler):

| Handler | Read after a call (Funs.lean line) | Call before it |
|---|---|---|
| initialize | `processor.require_initialized_empty_vault` (27867) | System create of the vault, Token InitializeAccount3 |
| initialize | `pair_forest.create_initialize_lane_if_needed_v1` (27979) | creation of the master and earlier lanes (other accounts) |
| initialize | `pair_forest.require_initialize_accounts_zeroed_v1` (inside 28496) | creation of the master and lanes |
| checkpoint | `pair_forest.require_program_owned_zeroed` (28725) | creation of the checkpoint account |
| deposit | `pair_forest.require_program_owned_zeroed` (18038) | creation of the root page |
| deposit | `vault.validate_exact_deposit_delta_v1` (19295) | Token transfer into the vault |
| settlement | `nullifier.recheck_pair_forest_nullifier_marker_v1` (26108) | creation of the nullifier marker |
| settlement | `vault.validate_exact_withdrawal_delta_v1` (25622) | Token transfer out of the vault (withdrawal) |

The script does not distinguish accounts, so a row can be a read of an account the call did not touch (the lane
row is such a read). The script also does not see field reads: `require_program_account` reads `account.owner`
directly from the structure (Funs.lean 13048-13060), and the owner is what a System create changes. This table is
a reading aid for the runs below, not a result.

### Program ids in the emission and in the fixtures

The lead's note of 14 November: the emission configuration's deployment ids are the Aspis devnet run's (Pool
4hxEyoU8…, of 12 November), while the round gate's measurement builds and replays use the PIN2 Pool 37hdATMk….
Checked for the Pool emission:

- The Pool emission's configuration (`host/fv_emit_cfg_pool.json`) sets no environment (`extra_env: {}`); the
  deployment ids `ASPIS_R1_POOL_PROGRAM_ID` / `ASPIS_R1_REGISTRY_PROGRAM_ID` of the run's `constants.json` belong to
  the verifier program's `r1_pool_adapter` statics.
- The three crates of the Pool emission contain no `option_env!`/`env!` outside tests and the build-script tables of
  `aspis-core/src/circle_fri.rs`; `Funs.lean` contains no `deployment_id`; its two 32-byte literal arrays are the
  format bindings `POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING` and the pair-tree profile binding.
- Program-id constants in the Pool emission: `vault.LEGACY_SPL_TOKEN_PROGRAM_ID` (`from_str_const` of
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA") and the SDK ids (system, native loader, the three BPF loaders).
  The Pool's own id is the entry argument; the registry and verifier ids come from instruction data and accounts.

So a recording of either Pool deployment is a valid input for the Pool emission. The recorded inputs are the
Aspis devnet run of 12 November (future-version `evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend`,
`<name>-recording.json`, commit 0bc75915fae; Pool 4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1, verifier
8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC, registry 9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q), copied to
`W/f2/inputs` (hashes in `W/f2/inputs-aspis-devnet.sha256`). The PIN2 recordings (Pool
37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt, same registry) are also generated, named `pin2-<name>`. Every spec
records the ids it carries (`source.ids`), and the LiteSVM reference places the Pool ELF at the spec's Pool id.
The Pool ELF (6302e355…) has no compiled-in id either (same crates).

## S1. Native executable and one recorded transaction

### Build (all on the host, one `fv_slot.sh` scope each; receipts in `receipts/<attempt>/`)

| Attempt | Step | Exit | Wall | Peak |
|---|---|---|---|---|
| F2-cobj-1 | `bin/f2_cobj.sh`: the C files Lake produced for the 1,769 modules of the `Aeneas` import closure (`build/closure-Aeneas.tsv`, from `bin/f2_closure.py`) compiled to objects, `leanc -c -O3 -DNDEBUG`, four at a time, under `W/f2/obj-closure` (150,351,912 bytes) | 0 | 7:21.04 | RSS 203,096 kB; cgroup 628,817,920 B |
| F2-compile-1 | `bin/f2_compile.sh`: `lean -o -i -c` per module, X3's library by reference | 1 | | `F2/Runtime` 47 errors: a structure field named `name` parses as a token in this environment, and `Inhabited` was missing for `CalleeAcct` |
| F2-compile-2 | from `F2/Runtime` | 1 | | `F2/Runtime` 0 errors; `AspisX2/FunsExternal` 3 errors: inside `def core.result.Result.ok` (and later definitions of that namespace) a bare `ok` names the definition itself |
| F2-compile-3 | from `AspisX2/FunsExternal` | 0 | 1:19.15 | RSS 2,733,576 kB |
| F2-link-1 | `bin/f2_link.sh`: the package's C at `-O2`, then one link of 1,776 objects | 0 | 0:51.02 | RSS 1,154,116 kB; cgroup 1,156,026,368 B |

Per module (`build/compile-exit.txt`, `build/link.txt`): `AspisX2/Funs` 0 errors, 1:08.54, 2,210,636 kB, C file
10,117,518 bytes, its C compile 36.97 s and 271,368 kB; `AspisX2/Types` 10.46 s, 1,673,504 kB; `F2Main` 3.72 s,
2,733,576 kB; every other module under 7 s. The emitted `Funs.lean` is `noncomputable section`, which compiles
every definition it can: with the package's computable externals, `processor.process_instruction` and everything
it reaches compiled (the driver, which calls it, compiled). Executable `W/f2/build-1/f2run`, 148,500,080 bytes,
sha256 01438bdd1c0fe65077a8bcb374d688145d3edb317b4592f1ed12e7f4c91db316. Inputs by hash: `build/inputs.sha256`
(the copies of Types.lean and Funs.lean equal the raw emission). It fits the 8 GiB scope with room; nothing had to
be restructured.

Replay tool: F2-tool-1 failed in 0.37 s (the tool crate has path dependencies under `docs/`, which the first copy
of the tree left out); F2-tool-2, the same recipe with `docs` and `xtask` copied: exit 0, 5:25.22, RSS 633,784 kB,
binary sha256 13d9b45a8339346883a8fecd0c0b88d25d2ab91651e47db89a28b187fadac1e9 (source
`bin/f2_pool_replay.rs`, 63f78063c39cd19466430edf1e2827cd8f015945224eefae1fc3b1783e92c0c4).

Rust side, F2-rust-1 (`bin/f2_rust_side.sh`, exit 0, 0:00.47): 20 specs generated (`fixtures/specs.txt`), 12 run on
the head Pool ELF 6302e355… (`fixtures/replay.txt`): Aspis `pool-initialize`, `deposit-0`, `deposit-1`,
`forest-checkpoint` and the PIN2 four: ok; `pool-initialize-precreated`: ok; `-short-data`:
InvalidInstructionData; `-precreated-master-short` and `-precreated-lane3-short`: Custom(1095966773)
(0x41532035, InvalidFreshAccount). The eight Aspis settlement specs were generated and not run (the replay of a
settlement needs the verifier program and the upload accounts set up as `one_tx_replay` does; not done).

### The run: Aspis devnet `pool-initialize` (F2-s1-1)

Input: `fixtures/pool-initialize.fixture` (written by f2_pool_replay from `fixtures/pool-initialize.spec.json`,
itself generated from `pool-initialize-recording.json` of the Aspis run: Pool 4hxEyoU8…, signature and slot in
the spec). `bin/f2_run.sh`, driver flag `--probe-init`. Scope: exit 1 (the comparison differs), wall 0:00.95,
RSS 81,052 kB, cgroup peak 19,001,344 B; the handler itself 599 ms (`wall_ms`, inside the process).

| | Rust (head Pool ELF in LiteSVM) | Emitted definitions (this harness) |
|---|---|---|
| result | ok | **err Custom(1095966743)** = 0x41532017, `PoolV1ProgramError::InvalidVaultTokenAddress` |
| cross-program calls of the Pool | 11 | 11, **identical** in program, account keys and data bytes: ten System `CreateAccount` (master 384 bytes, lanes 0 to 7 768 bytes, vault 165 bytes owned by Token) and the Token `InitializeAccount3` of the vault |
| post-state | master, eight lanes and vault created and written | the pre-state (the instruction failed) |

`s1/compare.txt` lists the twelve differences (the result, and the eleven accounts the Rust run created or paid
from). Where the emitted handler stops: after the vault's `InitializeAccount3` call, `processor.initialize_vault_account`
(Funs.lean 27804-27880) calls `processor.require_initialized_empty_vault … vault_account` (27649), which compares
`vault_account.owner` with the Token program id. `vault_account` is the `AccountInfo` value the handler received;
its `owner` field is the System program, the owner before the two calls. In the Rust on Solana the same check reads
`*vault_account.owner` after the runtime has written the callee's change (owner Token) back into the caller's
account memory, and passes.

Probe (`--probe-init`, diagnostic only), the same emitted check functions on two inputs:

| Emitted function | on the `AccountInfo` values of the call | on `AccountInfo` values rebuilt from the run's state after its calls |
|---|---|---|
| `processor.require_initialized_empty_vault` (the vault) | err Custom(1095966743) | ok |
| `pair_forest.require_initialize_accounts_zeroed_v1` (master and lanes; the next check of the handler) | err IncorrectProgramId | ok |

So the harness's System and Token realisations produce the accounts the emitted checks accept, and the emitted
handler cannot see them: no value it holds changes when a call returns.

### Major finding: stop

The emitted Pool definitions do not reproduce the Rust Pool on the recorded Aspis `pool-initialize`: the Rust
accepts; the emission rejects with InvalidVaultTokenAddress. Input: `fixtures/pool-initialize.fixture` (sha256 in
`s1/inputs.sha256`), recorded transaction `pool-initialize` of
`evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend` (future-version).

Cause, as far as this run shows it: the emission models an `AccountInfo` as a value (`owner : Pubkey` a plain
field; `lamports` and `data` behind `Rc`/`RefCell`, external types read by functions of the value), and its call
externals return no account values. Every read of an account after a cross-program call that changed it therefore
sees the account as it was before the call, under any realisation of the externals in which `Pubkey` equality is
byte equality: for the owner this does not depend on the realisation at all, since `create_or_allocate_pda_with_rent`
requires the owner to be System before the call (processor.rs 343) and `require_program_account` requires it to be
the Pool after it (history.rs 69). The text analysis above lists eight such read sites across all four handlers
(creation then re-check in initialize, checkpoint, deposit, settlement; the token balance delta checks after the
deposit and withdrawal transfers). By that analysis (not run) the recorded deposits, the checkpoint and both
recorded settlements take one of these paths. ASPIS-PIN-RULES section 5 makes the writes a named boundary; the reads
after a call are not covered by it, and gate (viii) checks reads after a write boundary only.

Per the brief, S2 stopped here. What ran after the stop is only the harness control below.

### Harness control after the stop (F2-ctl-1): constructed initialize inputs that make no cross-program call

Run to tell a harness fault from an emission fault, not as part of S2. Same executable; fixtures from the same
recorded initialize with the stated change (`bin/f2_fixtures.py`); Rust outcomes from F2-rust-1. Scope exit 0,
wall 0:01.41, RSS 79,100 kB (`controls/`, `receipts/F2-ctl-1/`).

| Fixture | Rust | Emitted definitions | Comparison (result, all 14 accounts' lamports, owner and data, return data, calls) |
|---|---|---|---|
| `pool-initialize-precreated` | ok | ok, nine boundary writes: master `0..384`, lanes 0 to 7 `0..768`, in the frozen order | identical |
| `pool-initialize-precreated-master-short` (master 383 bytes) | Custom(1095966773) | Custom(1095966773) | identical (nothing changed) |
| `pool-initialize-precreated-lane3-short` (lane 3 767 bytes) | Custom(1095966773) | Custom(1095966773) | identical (nothing changed) |
| `pool-initialize-short-data` (3 data bytes) | InvalidInstructionData | InvalidInstructionData | identical |

On the accepting path without calls, the emitted handler, the write boundary executed by its section 5 contract and
the state threading reproduce the Rust post-state of every account byte for byte. The two malformed-length inputs
are rejected with InvalidFreshAccount by both; the error does not show which check fired (by X2d's table the
length check of `require_initialize_accounts_zeroed_v1` comes before the round-2d range check, which these inputs
then do not reach). The comparison script was first shown to fire on planted differences in the result, an
account's data, an account's lamports and a call's data (`s1/compare-planted.txt`).

## S3. Coverage

Run through both the emitted definitions and the Rust Pool (5 inputs, all initialize):

- initialize, recorded creation path: the dispatch, the account and instruction checks, planning, ten System
  creations, the vault's Token `InitializeAccount3` (calls identical to Rust), then the emitted vault check:
  disagreement (above). The handler's zeroed check and its nine writes were not reached by the emitted run.
- initialize with master and lanes precreated and the vault already initialized (no call): accept path, nine
  writes, agreement.
- initialize, malformed master length; malformed lane length: rejection before any write, agreement.
- the entry's rejection of instruction data shorter than 4 bytes: agreement.

Generated, with the Rust outcome, and not run through the emitted definitions (stopped): Aspis `deposit-0`,
`deposit-1` (genesis page created), `forest-checkpoint` (checkpoint created); the PIN2 initialize, deposits and
checkpoint. Generated as specs only (neither side run): the eight Aspis settlements (accepted transfer and
withdrawal, the two recorded replay rejections NullifierAlreadyConsumed, the four recorded verifier rejections of
a mutated certificate or node).

Not covered by any fixture: the checkpoint, deposit and settlement handlers in the emitted definitions; same-page
and rollover deposits and settlements; a precreated page, checkpoint or nullifier marker; a stack height other
than 1 (CpiInvocationForbidden); a failing cross-program call; a rejection at a check that follows a former write
point (ASPIS-PIN-RULES section 5 asks for one; not constructed); the round-2d range checks themselves
(`write_range_fits_v1`, unreachable after the earlier length checks); a failed borrow (impossible in the value
model).

## Limits of the harness

- Account reads are functions of the `AccountInfo` value (the emitted signatures allow nothing else); this is the
  modelling choice the finding is about, and the realisation that a proof would use.
- The verifier program is not executed; its result and `get_return_data` are fixture values (not exercised: no
  settlement ran).
- The System and Token callees implement the instructions the Pool sends; their error paths were not exercised.
- Runtime checks at the end of an instruction are limited to the Pool's own writes (writable, Pool-owned); the
  sum of lamports and rent-state transitions are not checked by the harness (LiteSVM checks them on the Rust side).
- The four effectful externals rely on the compiler keeping their calls in program order (`never_extract`,
  `noinline`, results consumed by the following `match`); the identical call sequence and write sequence in the runs
  above are consistent with that, not a proof of it.

## Not done

- S2 beyond the stop: the deposits, the checkpoint and the settlements through the emitted definitions; the
  settlement LiteSVM replays (verifier program and upload accounts setup); a constructed rejection after a former
  write point.
- The head's own emission (`W/sc-*`): not checked for, not rerun.
- F1's externals were not compared with these.

## Rerun

On the host, in `W/f2` (copies of `bin/` in `W/f2/bin`, of `pkg/` in `W/f2/pkg`): `fv_slot.sh <A> 5400 bash
bin/f2_cobj.sh closure-Aeneas.tsv obj-closure` (once); `fv_slot.sh <A> 3600 bash bin/f2_compile.sh pkg
<raw emission dir> build-<n>`; `fv_slot.sh <A> 3600 bash bin/f2_link.sh build-<n> obj-closure build-<n>/f2run 2`;
`fv_slot.sh <A> 3000 bash bin/f2_tool_build.sh` (once); `fv_slot.sh <A> 1800 bash bin/f2_rust_side.sh rust-<n>
<pool.so> <names>`; `fv_slot.sh <A> 1800 bash bin/f2_run.sh build-<n>/f2run rust-<n>/fx <out> <names> [--probe-init]`.

# Round 2f (15 November): rerun on the emission with the CPI read boundaries

The lead's request: rerun the harness on round 2f (lane R2F, commit 17ac974ab2e on aspis-next cfcb11d3f2a), whose
Pool reads every account after a cross-program call through one of three CPI read boundaries
(`account_write.invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_two_v1`, opaque in the emission) or before
the first call; S1, then S2 in full, stopping at any disagreement. Record: future-version
`evidence/aspis-extraction-20261112/r2f-cpi-read/README.md` (merge 4ed3422039f). Everything for this rerun is under
`r2f/`.

## What changed in the harness

- Emission: `W/r2f/x7/runs/r2f-17ac974ab2e/pool/aeneas/raw/AspisX2`, `Funs.lean`
  6f33fd6f12c935a15f848fb243a9df526c7091e65418302ffd86944d7374c559, `Types.lean`
  a185b8ee77dffa224428853f7ee1c481b42254977c658987e4c7ab40ecc31e18, `FunsExternal_Template.lean`
  5cc42cf2d2f43086a27ebbd0aca8ef458cc684c0d0020bc75378fc1c816e722b (63 functions), `TypesExternal_Template.lean`
  unchanged (cc468c96…). Compiled as byte copies (`r2f/build/inputs.sha256`).
- `r2f/pkg/` = `pkg/` with two changes. `AspisX2/FunsExternal.lean` realises the three new externals: the call
  through the same runtime checks and System/Token execution as `invoke`/`invoke_signed` (factored into
  `F2X.cpiRun`), then for each given index the owner, lamports and complete data, in the threaded state after the
  call, of the account whose key is `account_infos[index].key` (the contract in account_write.rs 30-43 at
  17ac974ab2e); an index outside `account_infos` is the Rust index panic, a failing call aborts the instruction as
  before. `F2Main.lean` drops the 4dceeaab48e-only probe. Signature check against the round 2f templates: 72 of 72,
  64 identical, 8 differing only by `Type _` written `Type` (`r2f/sigcheck-package.txt`).
- Replay tool (`bin/f2_pool_replay.rs`, binary 5017e0df9fe4dcedae72253e3e69f1226d5ecdb564457d480a85997012f6b851): a
  settlement spec may load the verifier program and request a 256 KiB heap frame (as `one_tx_replay` does); the
  verifier's result and its return data, read from the LiteSVM log, are written into the Lean fixture as the oracle
  values; the log length limit is lifted (logs only).
- Fixtures (`bin/f2_fixtures_r2f.py`): lane R2F's `r2f_fixtures.py` (F2's generator plus twelve constructed cases)
  copied unchanged, plus F2's additions: the eight Aspis settlement specs with the deployed devnet verifier ELF
  (6f53dc5a923ad2beecc9ee11f59ce2f1c16ac388a82a5cfcd7855f31994d5890, `W/out/frz-a-dev`, at 8EEVxFAX…) and two
  constructed rejections meant to reach a check after a former write point (see below).
- Rust reference: the round 2f Pool ELF 827e5020c74a29f2642d3bc23aab5609ac2a5737f15357e8b6ab19cb5ccc3ed0
  (`W/r2f/out/r2f-pool-1`), built from 17ac974ab2e.

## Runs (`r2f/receipts/`)

| Attempt | Step | Exit | Wall | Peak RSS |
|---|---|---|---|---|
| F2-r2f-compile-1 | all seven modules, 0 errors (`Funs` 0:32.37, 2,230,440 kB, C 10,756,227 bytes) | 0 | 0:51.81 | 2,712,656 kB |
| F2-r2f-link-1 | executable `W/f2/build-r2f-1/f2run`, 148,714,696 bytes, sha256 8cef99abc7c1d08c8128162af5d989cefed22c5ce563a5a34dc5b05c718cf32e (closure objects of F2-cobj-1 reused) | 0 | 0:33.66 | 1,151,344 kB |
| F2-r2f-tool-1 | replay tool rebuilt (incremental) | 0 | 0:02.50 | 273,948 kB |
| F2-r2f-rust-1 | 34 fixtures on the round 2f Pool ELF (`r2f/fixtures/replay.txt`) | 0 | 0:00.58 | 41,816 kB |
| F2-r2f-s1-1 | S1: recorded Aspis `pool-initialize` | 0 | 0:00.60 | 74,096 kB |
| F2-r2f-s2-1 | S2: the other 33 fixtures, `F2_STOP=1` (stop at the first difference) | 0 | 0:38.64 | 81,096 kB |

## Result: no disagreement on 34 of 34 fixtures

`r2f/s1/compare.txt`, `r2f/s2/compare.txt`: for every fixture the emitted definitions and the round 2f Pool ELF give
the same result (Ok or the same error) and the same post-state of every account of the instruction (lamports,
owner, executable flag, complete data), the same return data, and the same cross-program calls of the Pool
(program, account keys in order, data bytes), in order.

| Fixture | Result (both) | Calls | Path |
|---|---|---|---|
| `pool-initialize` (S1), `pin2-pool-initialize` | ok | 11 | master, 8 lanes and vault created, vault initialized, 9 writes |
| `deposit-0`, `deposit-1`, `pin2-deposit-0`, `pin2-deposit-1` | ok | 2 | genesis page created; Token transfer into the vault; lane write, page `0..128` |
| `forest-checkpoint`, `pin2-forest-checkpoint` | ok | 1 | checkpoint created; checkpoint and master writes |
| `transfer-settle` | ok | 2 | marker created with seed, verifier call; lane write, same-page append (`128..160`, `56..58`), marker |
| `withdrawal-settle` | ok | 3 | as transfer, plus the Token transfer out of the vault |
| `transfer-replay`, `withdrawal-replay` | Custom(0x41532026) NullifierAlreadyConsumed | 0 | recorded rejections |
| `transfer-cert-settle`, `transfer-node-settle`, `withdrawal-cert-settle`, `withdrawal-node-settle` | InvalidInstructionData | 2 | recorded rejections by the verifier (marker creation, then the failing call) |
| `pool-initialize-short-data` | InvalidInstructionData | 0 | entry |
| `pool-initialize-precreated` | ok | 0 | nothing created, 9 writes |
| `pool-initialize-precreated-master-short`, `-lane3-short` | Custom(0x41532035) InvalidFreshAccount | 0 | malformed account length |
| `r2f-init-master-prefunded-1` | ok | 13 | master topped up, allocated, assigned |
| `r2f-init-lane2-prefunded-rent` | ok | 12 | lane 2 allocated and assigned |
| `r2f-init-mixed` | ok | 6 | master and lanes 4-7 precreated |
| `r2f-init-lane5-low-rent` | InvalidFreshAccount | 10 | rejected at the zeroed check after the creations |
| `r2f-init-payer-short` | Custom(1) (System ResultWithNegativeLamports) | 2 | a creation call fails |
| `r2f-init-vault-uninitialized` | Custom(0x41532015) InvalidTokenAccount | 0 | plan |
| `r2f-deposit0-page-prefunded-1` | ok | 4 | page topped up, allocated, assigned |
| `r2f-deposit0-page-precreated` | ok | 1 | Token transfer only |
| `r2f-deposit0-page-precreated-low-rent` | InvalidFreshAccount | 0 | |
| `r2f-checkpoint-prefunded-1` / `-precreated` / `-precreated-low-rent` | ok / ok / InvalidFreshAccount | 3 / 0 / 0 | |
| `f2-deposit0-source-empty` | Custom(0x41532019) InsufficientDepositFunds | 0 | rejected by the transfer plan, before any call |
| `f2-withdrawal-vault-empty` | Custom(0x41532031) InsufficientVaultFunds | 0 | rejected by the withdrawal plan, before any call |

What the settlement agreement rests on: the verifier program is not executed by the harness; its result and its
return data are the fixture's oracle values taken from the same LiteSVM run. The agreement covers the Pool's own
decisions, writes and calls given the verifier's response, not the verifier.

## A rejection after a former write point: not obtained

Section 5 asks for a rejection at a check that follows a former write point. The two cases constructed for it were
rejected earlier than intended: the Pool's transfer plans check the token balances before any call
(`InsufficientDepositFunds`, `InsufficientVaultFunds`). The checks that follow the frozen handlers' former
write points (where the frozen deposit and settlement took their mutable borrows, before the token transfer) are
the token transfer itself, the delta checks after it and the round 2d range checks; the plans and the decoders
before them already require what those checks require (state, mint, authority, amounts, lengths). The one input
found by reading that could pass the plan and fail in the token call is a source authority that is a Token
multisig account; the harness's Token realisation does not model multisig accounts, so that case would test the
harness, not the emission. Not done; open.

## S3 (round 2f)

Run through both sides: every handler (initialize, deposit, checkpoint, settlement), the entry's dispatch rejection;
account creation by a fresh create, a top-up of a prefunded account (transfer, allocate, assign), allocate and
assign of a funded account, and no creation (precreated); deposits and checkpoint with page or checkpoint
created, prefunded, precreated; the settlement's marker created with seed, the verifier call (accepted and
rejected), the withdrawal's token transfer, the same-page append; rejections: the nullifier replay, the verifier's
rejections, malformed account lengths, rent below the exemption after the creations and on precreated accounts, a
failing creation call, an uninitialized vault, insufficient deposit and vault funds.

Not covered: the deposit to an existing page and the rollover (both recorded deposits create a genesis page); the
settlement's genesis and rollover page modes (both recorded settlements append to the page); a precreated or
prefunded nullifier marker (lane R2F's round gate runs prefunded markers with `one_tx_replay`, not here); a stack
height other than 1; a rejection after a former write point (above); a token delegate, native or multisig account;
a failed borrow (impossible in the value model); the round 2d range checks themselves.

## Not done

- The head's own emission was not rerun.
- Nothing in the harness checks the verifier.

## Token multisig: a limitation of the Token realisation, not modelled

By the lead's decision of 15 November, the harness does not model SPL Token multisig accounts. `F2/Runtime.lean`'s
`tokenTransfer` treats the source's authority as a single key: the authority account given must equal the
source's owner field and be a signer. What a multisig source authority would exercise on chain:

- In the Pool (deposit, `vault::plan_legacy_deposit_transfer_from_identity_v1` at 17ac974ab2e): the source authority
  account must be a signer, not writable and not executable (`InvalidSourceAuthority`), and the source's owner
  field must equal its key (`InvalidTokenAccount`). A multisig account has no private key, so on a real cluster the
  deposit stops at the signer check, before any call.
- In the Token program, reachable only where signatures are not verified (a LiteSVM run with signature verification
  off): `TransferChecked` from the deposit, with the multisig account as authority. `Processor::validate_owner` then
  takes its multisig branch: the authority account is owned by the Token program and holds an initialized `Multisig`
  (355 bytes), and it counts the instruction's accounts after the authority that are signers and are among the
  multisig's signer keys, requiring at least `m` (`MissingRequiredSignature` otherwise). The Pool passes exactly five
  accounts to the call (mint, source, authority, vault, Token program; `exact_transfer_account_infos_v1`), none after
  the authority, so the call fails. It fails after the Pool's former write point (the frozen deposit took its
  mutable borrows before the transfer). That is why this is the one input found that reaches a check after a former
  write point.
- Withdrawals: the vault's authority is the Pool's program-derived address, never a multisig; the destination's
  owner is not checked by the transfer.

# Round 2f: fixtures extended to the uncovered paths (15 November)

The lead's request: on 17ac974ab2e, generated inputs for the settlement page modes and marker variants (the round
gate's worst-case tool) and for deposits into an existing page and at rollover (lane F3's sequence), not
hand-built. Everything is under `r2f-ext/`; the emitted definitions, the package and the executable are the round 2f
ones above (`W/f2/build-r2f-1/f2run`, 8cef99ab…); the reference is the same Pool ELF 827e5020.

## Generators (`r2f-ext/tools/`, `bin/f2_gen_build.sh`, `bin/f2_gen_run.sh`)

A copy of lane R2F's tree `W/r2f/src-17ac974ab2e` (17ac974ab2e) at `W/f2/src-r2f`, with three files under
`tools/r1-cost-probe/src/bin`, built with the tool recipe and `--features trace` (F2-gen-build-1, exit 0, 5:41.47,
631,872 kB):

- `one_tx_worst.rs`: the round gate's tool, unchanged except one block (`one_tx_worst.vs-17ac974ab2e.diff`): with
  `F2_SPEC_DIR` set, every run at the real limit writes, before its transaction is sent, the fixture spec of that run
  (its instruction, every account the run set as LiteSVM holds it, the slot, the verifier program and ELF). Binary
  59cc61f1….
- `f2_pool_seq_specs.rs`: lane F3's `f3_pool_seq.rs` (`f3-analysis.patch` with `f3-analysis-fix1.patch`), unchanged
  except one block (`f2_pool_seq_specs.vs-f3.diff`): with `F2_SPEC_DIR` set, the first ELF's run writes, before each
  step, the spec of that step (its instruction, every account it names and the fee payer, as LiteSVM holds them in
  the sequence state; F3's raised compute limit 40,000,000). Binary 7dd5f302….
- `f2_pool_replay.rs`: F2's tool, plus `compute_budget_limit` (LiteSVM's compute budget raised as F3's tool raises
  it). Binary f392c5ce….

Generation, F2-gen-run-1 (exit 0, 0:34.23, 284,272 kB; `r2f-ext/fixtures/steps.txt`):

- `one_tx_worst` with `PIN2_TRANSACTIONS.json` (its input; ids: Pool 37hdATMk…, verifier BLgzrkDi…, as in the round
  gate), the round 2f Pool ELF and the verifier ELF 33d66a28 (`W/r2f/out/r2f-meas-1`), scenarios
  `withdrawal:0:1:genesis,withdrawal:255:60:full,transfer:255:1:full`: nine specs (each scenario with marker absent,
  prefunded with one lamport, prefunded with full rent). The tool's own success checks hold for all nine and its
  below-limit runs fail with nothing changed but the fee (`r2f-ext/fixtures/worst.json`).
- `f2_pool_seq_specs` with the Aspis recordings (Pool 4hxEyoU8…): 258 specs, the sequence pool-initialize, 256
  deposits of deposit-0's request into lane 2 holding 0, 1, …, 255 leaves (genesis, same page, rollover), the
  forest checkpoint; the tool's own run: 258 steps, no failure (`seq.json`).
- `f2_pool_replay` on the 267 specs: every one accepted by the Pool ELF (`replay.txt`). Its compute for the nine
  settlements equals the worst-case tool's own figures (for example 1,264,849 for the withdrawal at 255 with a
  one-lamport marker, the heaviest case of the round gate).

## Result: no disagreement on 267 of 267

F2-ext-run-1 (`F2_STOP=1`; exit 0, 3:24.38, 81,432 kB; `r2f-ext/runs/compare.txt`): all 267 identical in result,
every account's post-state, return data and calls.

| Fixtures | Path (from the run's events) |
|---|---|
| `withdrawal-N0-seed1-genesis-*` (3) | settlement at genesis: page 0 written `0..128` |
| `withdrawal-N255-seed60-full-*`, `transfer-N255-seed1-full-*` (6) | settlement at rollover: the next page written `0..96` |
| `*-marker-absent` (3) | marker created with seed (System CreateAccountWithSeed) |
| `*-marker-one-lamport` (3) | System Transfer, AllocateWithSeed, AssignWithSeed |
| `*-marker-full-rent` (3) | AllocateWithSeed, AssignWithSeed |
| withdrawals (6) | plus the Token transfer out of the vault |
| `seq-001-deposit-into-0` | genesis page created |
| `seq-002` … `seq-255` (deposits into 1 … 254 leaves) | same page: root slot and counter written, Token transfer |
| `seq-256-deposit-into-255` | rollover: page 1 created and written `0..96` |
| `seq-000-pool-initialize`, `seq-257-forest-checkpoint` | as recorded |

Not a fidelity finding, recorded for completeness: the deposits into lanes that already hold leaves need more than
1,400,000 compute units on this Pool ELF (lane F3's finding at the head); these fixtures run at F3's raised limit on
both sides, and the emitted definitions have no compute meter.

Files: the nine settlement specs, fixtures and Rust outcomes in `r2f-ext/fixtures/worst/`; nine of the sequence's
258 (steps 0 to 4 and 254 to 257) in `r2f-ext/fixtures/seq-selected/`; the hashes of all 267 specs, fixtures and
outcomes in `r2f-ext/fixtures/outputs.sha256` (files on the host under `W/f2/gen-1`); the Lean outputs of the
same eighteen in `r2f-ext/runs/`.

## Coverage after the extension (round 2f, 301 fixtures)

Now covered on both sides, in addition to the round 2f list above: the settlement at genesis and at page rollover,
the nullifier marker absent, prefunded with one lamport and prefunded with full rent, for transfers and
withdrawals; deposits into an existing page (lanes holding 1 to 254 leaves) and at rollover (255).

Still not covered: a precreated (Pool-owned, zeroed) nullifier marker; a stack height other than 1; a rejection
after a former write point (by reading, only a multisig source authority with signature verification off reaches
one, see the multisig note); token delegate and native accounts; a failed borrow; the round 2d range checks
themselves. The deposit sequence uses one request and one lane; settlements on a lane holding 1, 3 or 254 leaves
were not generated (the worst-case tool runs them; the lead asked for the three scenarios above).

## Next

When lane R2F's fix commit lands, the full set (the 34 of round 2f and these 267) is regenerated on it and rerun;
that rerun is the one for the pin.

# The round 2f fix, 43f80fd9d67 (15 November): all fixtures, the five boundaries, Stream C's cases

The lead's request: realise the two new boundaries and test each boundary on its own first; regenerate every
fixture against the fix's Pool ELF and run them through the emitted Lean; add the cases Stream C named in its review
(`sc-r2ffixreview-20261115/`); keep the generation scripted so that the rerun on the final head is one command.
Everything is under `fix43/`.

- Emission: `W/r2f/x7/runs/r2f-43f80fd9d67/pool/aeneas/raw/AspisX2`, `Funs.lean`
  af5a4a8635e126a469db0981c2fbc17049aa917a4eb3ef35ddeee489e9708d29, `Types.lean`
  7c5dfb0095657157d8de7c7209415e167561ee04dcb400db2181a4bcc417ca19, `FunsExternal_Template.lean`
  8f60e8a1841a127098d10260e20ac080d3b3532e9a6a92c85c400aa384be1afc (65 functions), types template unchanged;
  compiled as byte copies (`fix43/build-2/inputs.sha256`). Its Pool sources equal aspis-next 66997aaeea6's (the lead).
- Reference: the fix's Pool ELF 5527d9504aac3b415131f1a326067f148a9af357a11054baa58e8d939b7c8c9d
  (`W/r2f/out/r2f-43f80fd9d67-pool-1`); the recorded Aspis settlements with the deployed devnet verifier 6f53dc5a…;
  the worst-case settlements with the measurement verifier 33d66a28… (the verifier is unchanged by round 2f and its
  fix; `W/r2f/out/r2f-meas-1`).
- Package `fix43/pkg/` = `r2f/pkg/` plus the two new boundaries, realised as the first three:
  `invoke_signed_copy_v1` (the call as `invoke_signed`, then the copy of `account_infos[index]` from the threaded
  state) and `invoke_signed_copy_owner_and_account_v1` (the call, then the owner of `account_infos[owner_index]` and
  the copy of `account_infos[index]`); an index outside the infos is the text's index panic. Signature check: 74 of 74
  (65 functions and 9 types), 66 identical, 8 differing only by `Type _` written `Type` (`fix43/sigcheck-2.txt`).

## One command

`bin/f2_full.sh <label> <raw emission dir> <pool.so> <source tree> <package dir> <verifier for worst> <revision>`,
each step one `fv_slot.sh` scope, stopping at the first failure or disagreement:

1. the signature check;
2. the package compile (the default 8 GiB cap);
3. the link, reusing the closure objects (`FV_CAP_G=4`);
4. the generators and reference tools from the source tree (`bin/f2_tools_build.sh`, `FV_CAP_G=4`). The tree is
   copied to `W/f2/src-<label>`, with its own `CARGO_TARGET_DIR` `W/f2/target-<label>`. F2's spec dump is inserted
   into the tree's own `one_tx_worst.rs` (`bin/f2_patch_worst.py`, which fails if its anchor is not found exactly
   once). The added binaries are `f2_pool_seq_specs`, `f2_pool_replay` and `f2_boundary_unit`;
5. every fixture and its Rust outcome (`bin/f2_gen_all.sh`, `FV_CAP_G=2`);
6. the boundary unit tests;
7. S1;
8. every other fixture, `F2_STOP=1`.

`bin/f2_full_runs.sh` repeats steps 2, 3, 6, 7 and 8 in an existing run directory, for a driver change that does not
touch the fixtures.

## The boundaries on their own (`fix43/unit/`, `fix43/run-unit-2/`)

`bin/f2_unit_specs.py` writes twelve unit specs. Each names one boundary, the callee instruction it carries (the
System and Token instructions the Pool sends through it, encoded in the script), the caller's account infos and
the indices.

- Reference: `bin/f2_boundary_unit.rs` (binary 7673c9b6…) runs the callee instruction at transaction level in
  LiteSVM from the spec's pre-state (a dedicated fee payer, so no account pays a fee). The expected result is what
  the boundary's text returns from the infos after the call. On Solana those infos hold the state the runtime wrote
  back, which is LiteSVM's post-state of those accounts. A failing call gives the callee's error. An index outside
  the infos gives a panic.
- Lean: F2Main `--unit` calls the realisation directly with no signer seeds; the fixture marks the signers among the
  caller's accounts.

All twelve identical (F2-fix43-unit-2, exit 0, 0:03.80, 84,056 kB):

| Unit | Boundary | Result (both) |
|---|---|---|
| signed-copy-create | `invoke_signed_copy_v1`, CreateAccount (192 bytes, Pool-owned) | ok, copy of the created account |
| signed-copy-assign-prefunded | the same, Assign of a funded allocated account | ok |
| signed-copy-create-with-seed | the same, CreateAccountWithSeed (208 bytes) | ok |
| signed-copy-index-outside | the same, index 5 of 3 infos | panic |
| signed-copy-already-in-use | the same, CreateAccount on an account holding lamports | err Custom(0) |
| owner-and-account-create | `invoke_signed_copy_owner_and_account_v1`, CreateAccount (384 bytes) | ok, the payer's owner and the copy |
| owner-and-account-assign-data-payer | the same, a payer holding 40,000 bytes, Assign of a prefunded account | ok |
| owner-and-account-create-data-payer | the same payer, CreateAccount | err InvalidArgument |
| copy-initialize-account3 | `invoke_copy_v1`, InitializeAccount3 | ok |
| copy-two-transfer | `invoke_copy_two_v1`, TransferChecked | ok, copies of source and destination |
| signed-copy-two-transfer | `invoke_signed_copy_two_v1`, the same | ok |
| copy-two-transfer-insufficient | `invoke_copy_two_v1`, more than the source holds | err Custom(1) |

The first unit run, F2-fix43-unit, stopped at `copy-two-transfer-insufficient`: the Lean side printed `panic` where
the reference has `err Custom(1)`. This was a fault of the harness's `--unit` driver, not of a realisation. The
driver computed the call as a pure value and read the state afterwards without forcing the value first. The
compiler moved the call's evaluation after the state read. The successful units' copies matched, but their outputs
carry no event; the failing one lost its abort. The driver now forces the result before reading the state, as the
main driver already does by printing the outcome first. The main driver's outputs carry the run's events, which
shows it does not have this problem. The outputs of the faulty run are kept in `fix43/run-unit/`.

## Fixtures and results (`fix43/run-s1-2/`, `fix43/run-s2-2/`)

Generation, F2-fix43-gen: exit 0, 0:43.14, 284,864 kB. The fixtures:

| Set | Count | Source |
|---|---|---|
| gen | 34 | the 34 of round 2f |
| fix | 9 | lane R2F's counterexamples of Stream C's R1 and R2, `bin/r2f_fixtures_fix.py` copied unchanged |
| extra | 5 | F2's `bin/f2_fixtures_fix_extra.py`, the cases below |
| worst | 9 | the worst-case settlements |
| seq | 258 | the deposit sequence |
| unit | 12 | the boundary units |

`f2_pool_replay` and `f2_boundary_unit` wrote all 315 Pool fixtures and 12 unit fixtures. All hashes are in
`fix43/gen-outputs.sha256`; the files are on the host under `W/f2/full-fix43`. Stream C's cases and the units are in
`fix43/fx`, `fix43/specs`, `fix43/unit`.

Runs: S1 (F2-fix43-s1-2) identical. S2 (F2-fix43-s2-2, exit 0, 5:50.49, 108,904 kB): **314 of 314 identical**. With S1
and the units: **327 of 327**, no disagreement.

Stream C's cases (Rust and Lean equal in result, every account and the calls):

| Case | Result |
|---|---|
| R1, oversized wrong-owner registry slot: `r2f-fix-transfer-registry-foreign` (slot 0 owned by the upgradeable loader, 100,000 bytes); also `-entry-foreign`, and the oversized slots of transfer and withdrawal | Custom(0x4153200C) InvalidVerifierRegistry (slot 0), Custom(0x4153200D) InvalidVerifierEntry (slot 1) |
| R2, a prefunded creation target and a data-carrying payer (a separate System-owned signer with 40,000 bytes): checkpoint, page, marker (R2F's three) | ok |
| R2, initialize: `f2-fix-init-payer-data-all-prefunded` (master, eight lanes and vault prefunded with their rent; every creation is Allocate and Assign, 21 calls) | ok |
| R2, initialize: `f2-fix-init-payer-data-master-prefunded` (only the master prefunded; the first lane is created by a transfer from the data-carrying payer) | InvalidArgument (the System program refuses a transfer from an account holding data) |
| VerifierEntryInactive: `f2-fix-transfer-entry-paused` (entry status 2), `-pending` (status 0), `f2-fix-withdrawal-entry-paused` | Custom(0x4153200F) VerifierEntryInactive |

What the runs rest on (unchanged from round 2f):
- the verifier's result and return data are fixture values;
- the deposit sequence runs at F3's raised compute limit;
- the multisig limitation above;
- the not-covered list of the round 2f extension.

# The final head 80a44547ef4 (15 November): the run for the pin

aspis-next 80a44547ef4d5dfbd64f563be2a316db0502f61b (round 2h, the round 2f fix and round 2g, with 2g's follow-up and
comment commits). One command, `bin/f2_full_v2.sh` (label `head80`); everything under `head80/`.

## Inputs

- Emission: lane F3's X7 run `W/f3/r2g/x7c/runs/r2g-80a44547ef4`, `pool/aeneas/raw/AspisX2`:
  - `Funs.lean` 0d92e6ef3b00254724062ada63927527227fc765d6806ea036a90d9d715e1758;
  - `Types.lean` 74214e0475c449d5f0288a68be16c016ecbe93f4323d2cd326773380e5d4d20a;
  - `FunsExternal_Template.lean` 8f60e8a1841a127098d10260e20ac080d3b3532e9a6a92c85c400aa384be1afc (identical to
    43f80fd9d67's);
  - the types template unchanged.

  All are compiled as byte copies (`head80/build/inputs.sha256`).
- Signature check first: 74 of 74, 66 identical, 8 differing only by `Type _` written `Type`
  (`head80/sigcheck.txt`). Round 2g did not change the externals, so the package is `fix43/pkg/` unchanged.
- Source tree: a fresh archive of the commit (`bin/f2_tree.sh`, which makes the tree as `fv_frz_tree.sh` does with its
  temporary files under `W/f2`) at `W/f2/tree-80a44547ef4`. Archive sha256
  ad4702a7bad0944658904fd40104b07aa5a26642a64eaca32068c4392864c521, files sha256
  04d9645e9a635c2b2fb7522b07ac75d694b1752913ccc81bf7fa91c9eb19f6d6 (1,876 files), both equal to F3's manifest of its
  run. Its copy for the tools is `W/f2/src-head80`, target `W/f2/target-head80`.
- Reference Pool ELF: 3c530d3445d779392b0871acbe47c4f0bb86cd7d44172122f29971ea4e2b28b0, 347,144 bytes, F3's X7 SBF
  build of the commit (`W/f3/r2g/x7c/runs/r2g-80a44547ef4/sbf/pool/artifacts/aspis_pool.so`, as its `steps.tsv`
  records).
- Verifiers:
  - recorded Aspis settlements: the deployed devnet verifier 6f53dc5a…;
  - worst-case settlements: 02ce4424722f7232966d19cc5080a3c1908542b153cfb6723c78e2d7cb4d5a17 (measurement ids,
    round 2h's, `W/r2h/out/R2H-c2-meas`).
- Version 2 of the generators (`bin/f2_tools_build_v2.sh`, `bin/f2_pool_seq_specs_v2.rs`, diff against version 1 in
  `bin/f2_pool_seq_specs_v2.vs-v1.diff`). The deposit sequence raises LiteSVM's compute limit only when
  `F2_SEQ_RAISED_LIMIT` is set. It was not set: **the sequence ran at the real limit**. Each transaction carries a
  compute-unit limit of 1,400,000 with LiteSVM's default budget, and every sequence spec has
  `compute_budget_limit: null`, so the replay also used the real limit. Binaries: `one_tx_worst` 36cbbbec…,
  `f2_pool_seq_specs` 44a86389…, `f2_pool_replay` 9473ed25…, `f2_boundary_unit` 5fb5acbe…
  (`head80/receipts/F2-head80-tools/stdout.log`).

## Runs (`head80/receipts/`, every scope without an OOM kill)

| Attempt | Step | Cap | Exit | Wall | Peak RSS |
|---|---|---|---|---|---|
| F2-head80-compile | package, 0 errors (`Funs` C 10.5 MB) | 8 GiB | 0 | 1:04.27 | 2,731,708 kB |
| F2-head80-link | executable 9779b484faa586eda2c7e553550940ca08c03058d1747513e79aaeb3c203525e, 148,655,784 bytes | 4 GiB | 0 | 0:38.80 | 1,153,388 kB |
| F2-head80-tools | generators and reference tools from the tree | 4 GiB | 0 | 6:35.64 | 634,892 kB |
| F2-head80-gen | 315 Pool fixtures, 12 unit fixtures, Rust outcomes | 2 GiB | 0 | 0:49.60 | 283,576 kB |
| F2-head80-unit | the five boundaries on their own | 2 GiB | 0 | 0:04.55 | 76,568 kB |
| F2-head80-s1 | recorded Aspis pool-initialize | 2 GiB | 0 | 0:00.59 | 74,448 kB |
| F2-head80-s2 | the other 314, stop at the first difference | 2 GiB | 0 | 6:09.68 | 90,936 kB |

## Result: no disagreement, 327 of 327

- Boundary units: 12 of 12 identical (`head80/run-unit/compare.txt`).
- S1: identical (`head80/run-s1/`).
- S2: 314 of 314 identical (`head80/run-s2/compare.txt`).
- Every fixture agrees between the emitted definitions and the Pool ELF 3c530d34 in the result (Ok or the same
  error), every account's post-state (lamports, owner, executable flag, complete data), the return data, and the
  Pool's cross-program calls in order.
- The Rust outcomes (`head80/replay.txt`): 289 accepted and 26 rejected, the same decisions as on 43f80fd9d67.

Deposit sequence at the real limit:
- the sequence tool's own run: 258 steps, 0 failures, every step within 1,400,000;
- the replays: all 258 accepted, transaction compute at most 1,351,161 (`seq.json`, hash in
  `gen-outputs.sha256`);
- round 2g brings the deposits into a non-empty lane under the limit, as the lead expected.

Worst-case settlement compute on this Pool ELF, from the replays (transaction compute, verifier 02ce4424):

| Scenario | Marker absent | One lamport | Full rent |
|---|---|---|---|
| withdrawal at genesis (0 leaves) | 1,244,505 | 1,248,592 | 1,246,976 |
| withdrawal at rollover (255 leaves) | 1,259,948 | 1,264,035 | 1,262,419 |
| transfer at rollover (255 leaves) | 1,239,818 | 1,243,905 | 1,242,289 |

What the agreement rests on is unchanged from the 43f80fd9d67 run:
- the verifier's result and return data are fixture values taken from the same LiteSVM run;
- multisig is not modelled;
- a rejection after a former write point was not obtained;
- the not-covered list of the round 2f extension, without the deposit sequence's raised limit, which this run no
  longer needs.

The record holds:
- Stream C's cases, the units and nine of the sequence's steps, with their specs, fixtures, Rust outcomes and Lean
  outputs;
- the worst-case specs and their Lean comparison lines.

Everything else is identified by hash in `head80/gen-outputs.sha256`; the files are on the host under
`W/f2/full-head80`.

# Round 2i, f75314f3394: threaded verifier return-data boundary (lane F2R)

Status: target not yet established

The record is [r2i/README.md](r2i/README.md), on branch
`aspis/f2-r2i-20261115`. The new emission replaces the constant
`get_return_data` external with `invoke_for_return_data_v1`; its test
realisation clears the threaded state, invokes through the existing runtime
checks, lets the fixture callee set that state inside the call, propagates
errors and returns the resulting optional data.

All 327 of the head80 set agree with Pool ELF ef97f4f2: 12 original boundary
units, S1, and 314 S2 fixtures, including the 258-step deposit sequence at the
real limit (maximum replay compute 1,351,161). Five additional form-6
self-tests pass. Twelve misbehaving-verifier ELF comparisons agree (transfer
and withdrawal, six behaviours each); all six plants fire before the positive
runs. Wrong-origin data is tested only with an explicitly synthetic emitted
oracle, not an ELF nested-callee scenario. Worst-case settlement replay
compute with measurement verifier 79cf2a10 is 1,264,023. No unplanted
comparison disagreement was found. The record retains a setup failure and a
corrected diagnostic assertion; it is not a proof or a discharge of any
boundary contract.
