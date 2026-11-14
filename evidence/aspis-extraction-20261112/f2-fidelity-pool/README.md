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
