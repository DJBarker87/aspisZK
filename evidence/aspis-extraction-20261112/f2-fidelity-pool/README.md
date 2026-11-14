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
