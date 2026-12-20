import E2ECompletenessRows
import E2EAdopted20261213
import E2EHarvestProposedRuntimeRows

/-!
# E2ECompletenessRowsV10 — Repaired Bounded Completeness Rows (`CompletenessRows20261218`) and Joint Model With All Adopted Runtime Rows

Repairs every defect found by `AUDIT-B9.md` and `AuditB9Indep.lean` in `CompletenessRows20261217`:

1. **Row 11 (`write_account_data_v1`)**: tightened from `10,240 B` to the exact Pool maximum
   `8,256 B` (root history page; covering `208 B` marker, `384 B` master, `768 B` lane, and
   `8,256 B` root page) so Lean and `SOUND-LEDGER.md` match verbatim.
2. **Row 23 (`core::str::from_utf8`)**: tightened from all 7-bit ASCII (`b.val < 128`, which
   admitted NUL byte `0#u8`, `AuditB9Indep.row23_allows_nul_byte_contrary_to_ledger`) to exact
   lowercase ASCII hex (`'0'..'9' ∪ 'a'..'f'`, `isLowerHexByte`) matching
   `pool_v1_pair_forest_marker_seed_str_v1`.
3. **Row 26 (`invoke_for_return_data_v1`)**:
   - requires non-empty valid `ix.accounts` (`ix.accounts.val.length = 7`, matching the 7 verifier
     accounts; fixes Probe C2 part 2), non-empty bounded instruction data (`4 ≤ ix.data.val.length ≤ 1024`),
     and `infos.val.length = 7`;
   - proves individual consistency AND refutability (both unconditionally in the parametric form
     `X2InvokeForReturnDataCompletenessV10For` and concretely given any accepting verifier call;
     fixes Probe C2 part 1).
4. **Row 27 (`invoke_signed_copy_owner_and_account_v1`)**:
   - requires non-empty System instruction (`4 ≤ ix.data.val.length ≤ 256`, `2 ≤ ix.accounts.val.length ≤ 8`),
     `2 ≤ infos.val.length ≤ 8`, `owner_idx ≠ account_idx`, outer `seeds.val.length ≤ 2`, AND bounds
     every inner signer seed slice to Solana's `MAX_SEEDS = 16` and every seed byte slice to
     `MAX_SEED_LEN = 32` (fixes Probe C1a);
   - corrects the source citation to `programs/aspis-pool/src/account_write.rs:168-191`, Agave
     `programs/system/src/system_processor.rs`, and `solana-pubkey 2.4.0/src/lib.rs`
     (`MAX_SEEDS = 16`, `MAX_SEED_LEN = 32`).
5. **Row 28 (`invoke_copy_two_v1`)**:
   - requires non-empty System instruction (`4 ≤ ix.data.val.length ≤ 64`, `2 ≤ ix.accounts.val.length ≤ 4`),
     `2 ≤ infos.val.length ≤ 4`, and `first_idx ≠ second_idx` (fixes Probe C1b).
6. **Row 29 (NEW — `invoke_signed_copy_v1`)**:
   - adds the missing bounded completeness row for `AspisX2.account_write.invoke_signed_copy_v1`
     (`AspisX2/FunsExternal.lean:576`, `programs/aspis-pool/src/account_write.rs:146-165`, called in
     `processor.rs:892,925` for nullifier marker creation), with identical non-empty System
     instruction and `MAX_SEEDS = 16` / `MAX_SEED_LEN = 32` bounds, plus individual consistency
     and refutability.
7. **Rows 3, 8, 10 (Rust `std` value-preservation rows)**: explicitly separated into
   `StdValuePreservationRows20261218` inside `CompletenessRows20261218`, distinct from the 26
   existence-only bounded completeness rows.
8. **Joint satisfiability with EVERY adopted runtime row + `PoolBorrowCarried` +
   `PoolLamportsCarried` (fixes Probe C4)**:
   - `completeness_rows_20261218_jointly_consistent_with_adopted_rows` exhibits ONE coherent model
     satisfying all 29 rows of `CompletenessRows20261218` simultaneously with `PoolBorrowCarried`,
     `PoolLamportsCarried`, `RuntimeLogReturnsFor`, `AllocatePreservesOwnerRow`,
     `CopyOwnerAndAccountFrame`, `DataIsEmptyLinkFor`, `PreprocessFeePayerOwnerRow`,
     `SignedCopyCpiReadbackRow32`, `CpiReturnDataAttributionRowFor`,
     `AgaveExecutesPoolEntrypointRowFor`, `transferLamportsPoolFnV2`, `poolWriteData`,
     `poolPubkeyEq`, OOM at `Vec Lane12` length 46, and Agave's `hashv` cap at 20,001 slices,
     evaluated on non-empty account data and non-zero lamports.
   - `completeness_rows_20261218_concrete_carrier_model_sat` proves the same joint consistency
     with ZERO free carrier parameters on concrete Lean carrier types.

**Binding usage rule**: Every row in this file is witness-only (`COMPLETENESS` or witness-only
Rust `std` value preservation). None may ever enter `theoremA5`, `theoremB6_unified`,
`theoremB6_inMemory`, or any soundness lemma.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.CompletenessRowsV10

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine (dig)
open AspisRefine.Stage2 (ResultBytes)
open AspisRefine.Payment (DataCells LamportCells ReturnWrites paymentOwnedEntry paymentCpiEntry
  Execution21 Transaction21)
open AspisRefine.BorrowFix12 (Lane12)
open AspisRefine.Pool.Logged28 (CallRecord)
open AspisRefine.Pool.Combined30 (Entry)
open AspisRefine.Pool.Combined32 (Entry32)
open AspisRefine.Pool.InvocationEnv7 (InvocationSyscalls7)
open AspisRefine.NativeSol (TransferLamportsPostState)
open AspisX2 (PoolCellBytes PoolCellLamports PhysicalAccountState InvocationPostState
  SignedInvocationPostState WriteDataPostState SignedCopyOneSemantics
  instructionWritable)
open AspisE2E.CompletenessRows
open AspisE2E.Adopted20261213
open AspisE2E.PortH.ProposedRuntime
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

/-! ## 1. Helper Predicates and Slice/Vec Lemmas -/

/-- Exact lowercase ASCII hexadecimal byte predicate (`'0'..'9' ∪ 'a'..'f'`), matching
`pool_v1_pair_forest_marker_seed_str_v1` (32-byte lowercase hex encoding of the 16-byte marker seed). -/
def isLowerHexByte (b : U8) : Prop :=
  (48 ≤ b.val ∧ b.val ≤ 57) ∨ (97 ≤ b.val ∧ b.val ≤ 102)

/-- Solana PDA signer-seed bounds (`solana-pubkey 2.4.0/src/lib.rs`: `MAX_SEEDS = 16`,
`MAX_SEED_LEN = 32`, outer signer-seed slice count `≤ 2`). -/
def ValidSignerSeedsV10 (seeds : Slice (Slice (Slice U8))) : Prop :=
  seeds.val.length ≤ 2 ∧
  ∀ inner ∈ seeds.val, inner.val.length ≤ 16 ∧ ∀ b ∈ inner.val, b.val.length ≤ 32

private theorem fail_ne_ok_v10 {α : Type} {e : Error} {a : α} :
    (Result.fail e : Result α) ≠ Result.ok a := by
  intro h; simp at h

private def dummyCopyV10 (owner : solana_pubkey.Pubkey) : AspisX2.account_write.AccountCopyV1 :=
  { copied_owner := owner, copied_lamports := 0#u64, copied_data := alloc.vec.Vec.new U8 }

private def dummyMetaV10 (pk : solana_pubkey.Pubkey) :
    AspisX2.solana_instruction.account_meta.AccountMeta :=
  { pubkey := pk, is_signer := false, is_writable := true }

private def vecOfListV10 {T : Type} (xs : List T) (h : xs.length ≤ Usize.max) : alloc.vec.Vec T :=
  alloc.vec.Vec.from xs h

private theorem vecOfListV10_len {T : Type} (xs : List T) (h : xs.length ≤ Usize.max) :
    (vecOfListV10 xs h).val.length = xs.length := by
  simp [vecOfListV10, alloc.vec.Vec.from_val]

private def sliceOfListV10 {T : Type} (xs : List T) (h : xs.length ≤ Usize.max) : Slice T :=
  Slice.from xs h

private theorem sliceOfListV10_len {T : Type} (xs : List T) (h : xs.length ≤ Usize.max) :
    (sliceOfListV10 xs h).val.length = xs.length := by
  simp [sliceOfListV10, Slice.from_val]

/-! ## 2. Repaired Rows 11, 23, 26, 27, 28 and New Row 29 (`invoke_signed_copy_v1`) -/

/-- **COMPLETENESS ROW 11 (repaired 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.write_account_data_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:544`).
Sources: `programs/aspis-pool/src/account_write.rs:21-28`, `solana-account-info 2.3.0/src/lib.rs:127`
(`try_borrow_mut_data`), Agave `program-runtime/src/serialization.rs`.

Bounded existence statement: on a writable unborrowed account with valid in-bounds slice range and
write length `bs.val.length ≤ 8,256` (exact maximum Pool write: `8,256 B` root history page,
covering `208 B` marker, `384 B` master, `768 B` lane, and `8,256 B` root page),
`write_account_data_v1` returns `.ok (.Ok ())`. Makes no claim about post-state (handled by adopted
`AccountWriteBoundary.poolWriteData` and `poolFrame12`). -/
def X2WriteAccountDataCompletenessV10For
    (fn : AspisX2.solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo) (lo hi : Usize) (bs : Slice U8),
    acc.is_writable = true →
    lo.val ≤ hi.val →
    hi.val - lo.val = bs.val.length →
    hi.val ≤ (cellBytes acc.data).val.length →
    bs.val.length ≤ 8256 →
    fn acc lo hi bs = .ok (.Ok ())

def X2WriteAccountDataCompletenessV10 (cellBytes : PoolCellBytes) : Prop :=
  X2WriteAccountDataCompletenessV10For AspisX2.account_write.write_account_data_v1 cellBytes

/-- **COMPLETENESS ROW 23 (repaired 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.core.str.converts.from_utf8`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:210`).
Rust std source: `library/core/src/str/converts.rs:89` (`core::str::from_utf8`).

Bounded existence statement for the single call site `pool_v1_pair_forest_marker_seed_str_v1`
(`AspisX2/Funs.lean:14428`): any lowercase ASCII hexadecimal byte slice (`'0'..'9' ∪ 'a'..'f'`)
of length `≤ 32` (`MAX_SEED_LEN`) converts via `from_utf8` to `.ok (.Ok str)`. Rejects NUL byte
`0#u8` and all non-hex bytes (fixes `AUDIT-B9` Probe C3). -/
def X2FromUtf8CompletenessV10For
    (fn : Slice U8 → Result (core.result.Result Str AspisX2.core.str.error.Utf8Error)) : Prop :=
  ∀ (s : Slice U8),
    s.val.length ≤ 32 →
    (∀ b ∈ s.val, isLowerHexByte b) →
    ∃ str : Str, fn s = .ok (.Ok str)

def X2FromUtf8CompletenessV10 : Prop :=
  X2FromUtf8CompletenessV10For AspisX2.core.str.converts.from_utf8

/-- **COMPLETENESS ROW 26 (repaired 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_for_return_data_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:602`).
Sources: `programs/aspis-pool/src/account_write.rs:228-235`, Agave
`programs/bpf_loader/src/syscalls/cpi.rs` (`SyscallInvokeSignedRust`), and
`programs/bpf_loader/src/syscalls/mod.rs` (`SyscallGetReturnData`, `MAX_RETURN_DATA = 1024`).

Bounded CPI completeness statement at one fixed oracle `H0` (parametric over snapshot and callee
entry interpretations for unconditional refutability, matching `CpiReturnDataAttributionRowFor`):
for a bounded verifier CPI with **non-empty exact 7 `AccountMeta`s** (`ix.accounts.val.length = 7`,
fixing Probe C2), **non-empty instruction data** (`4 ≤ ix.data.val.length ≤ 1024`; actual request
is 388 bytes), and **exact 7 `AccountInfo`s** (`infos.val.length = 7`), whose owned snapshot passes
`entryFn ix.program_id owned ix.data.slice clock = .ok (.Ok bytes)`, Agave's
`invoke_for_return_data_v1` returns `.ok (.Ok (some (ix.program_id, vec)))` with
`vec.val.length ≤ 1024`. Makes NO claim on rejected proofs or empty `ix.accounts`. -/
def X2InvokeForReturnDataCompletenessV10For
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
        AspisX2.solana_program_error.ProgramError))
    (snapFn : Slice AspisX2.solana_account_info.AccountInfo →
      Result (Slice AspisX1.r1_pool_adapter.owned.OwnedAccount ×
        core.result.Result U64 AspisX1.solana_program_error.ProgramError))
    (entryFn : solana_pubkey.Pubkey → Slice AspisX1.r1_pool_adapter.owned.OwnedAccount →
      Slice U8 → core.result.Result U64 AspisX1.solana_program_error.ProgramError →
      Result (core.result.Result ResultBytes AspisX1.solana_program_error.ProgramError)) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (clock : core.result.Result U64 AspisX1.solana_program_error.ProgramError)
    (bytes : ResultBytes),
    ix.accounts.val.length = 7 →
    4 ≤ ix.data.val.length →
    ix.data.val.length ≤ 1024 →
    infos.val.length = 7 →
    snapFn infos = .ok (owned, clock) →
    entryFn ix.program_id owned ix.data.slice clock = .ok (.Ok bytes) →
    ∃ vec : alloc.vec.Vec U8,
      vec.val.length ≤ 1024 ∧
      fn ix infos = .ok (.Ok (some (ix.program_id, vec)))

def X2InvokeForReturnDataCompletenessV10 (dc : DataCells) (lc : LamportCells)
    (H0 : Bytes → State) : Prop :=
  X2InvokeForReturnDataCompletenessV10For
    AspisX2.account_write.invoke_for_return_data_v1
    (fun infos => paymentOwnedEntry (paymentCpiEntry dc lc infos))
    (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H0)))

/-- **COMPLETENESS ROW 27 (repaired 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:584`).
Sources: `programs/aspis-pool/src/account_write.rs:168-191`, Agave
`programs/system/src/system_processor.rs`, Agave `programs/bpf_loader/src/syscalls/cpi.rs`
(`SyscallInvokeSignedRust`), and `solana-pubkey 2.4.0/src/lib.rs` (`MAX_SEEDS = 16`,
`MAX_SEED_LEN = 32`).

Bounded CPI completeness statement for System Program PDA account creation (`AS8I` master/lanes,
`AS8C` checkpoint/root-history page): requires `ix.program_id = system`, non-empty bounded System
instruction (`4 ≤ ix.data.val.length ≤ 256`, `2 ≤ ix.accounts.val.length ≤ 8`),
`2 ≤ infos.val.length ≤ 8`, valid signer seeds (`seeds.val.length ≤ 2`, every inner slice
`≤ 16 = MAX_SEEDS`, every seed byte slice `≤ 32 = MAX_SEED_LEN`), and distinct in-bounds indices
`owner_idx ≠ copy_idx` (fixes Probe C1a). -/
def X2InvokeSignedCopyOwnerAndAccountCompletenessV10For
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError))
    (system : solana_pubkey.Pubkey) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (owner_idx copy_idx : Usize),
    ix.program_id = system →
    4 ≤ ix.data.val.length →
    ix.data.val.length ≤ 256 →
    2 ≤ ix.accounts.val.length →
    ix.accounts.val.length ≤ 8 →
    2 ≤ infos.val.length →
    infos.val.length ≤ 8 →
    ValidSignerSeedsV10 seeds →
    owner_idx.val < infos.val.length →
    copy_idx.val < infos.val.length →
    owner_idx ≠ copy_idx →
    (∀ acc, Slice.index_usize infos copy_idx = .ok acc → instructionWritable ix acc.key) →
    ∃ (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1),
      fn ix infos seeds owner_idx copy_idx = .ok (.Ok (owner, copy))

def X2InvokeSignedCopyOwnerAndAccountCompletenessV10 (system : solana_pubkey.Pubkey) : Prop :=
  X2InvokeSignedCopyOwnerAndAccountCompletenessV10For
    AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 system

/-- **COMPLETENESS ROW 28 (repaired 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_copy_two_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:567`).
Sources: `programs/aspis-pool/src/account_write.rs:113-143`, Agave
`programs/system/src/system_processor.rs` (`SystemInstruction::Transfer`, 12 bytes, 2 accounts),
Agave `programs/bpf_loader/src/syscalls/cpi.rs` (`SyscallInvokeSignedRust`).

Bounded CPI completeness statement for System Program native deposit transfers (`AS8D`,
`settle_deposit_transfer_v1`): requires `ix.program_id = system`, non-empty System instruction
(`4 ≤ ix.data.val.length ≤ 64`, `2 ≤ ix.accounts.val.length ≤ 4`), `2 ≤ infos.val.length ≤ 4`,
distinct in-bounds indices `first_idx ≠ second_idx`, and both target accounts writable in
`ix.accounts` (fixes Probe C1b). -/
def X2InvokeCopyTwoCompletenessV10For
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Usize → Usize →
      Result (core.result.Result
        (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError))
    (system : solana_pubkey.Pubkey) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (first_idx second_idx : Usize),
    ix.program_id = system →
    4 ≤ ix.data.val.length →
    ix.data.val.length ≤ 64 →
    2 ≤ ix.accounts.val.length →
    ix.accounts.val.length ≤ 4 →
    2 ≤ infos.val.length →
    infos.val.length ≤ 4 →
    first_idx.val < infos.val.length →
    second_idx.val < infos.val.length →
    first_idx ≠ second_idx →
    (∀ a1, Slice.index_usize infos first_idx = .ok a1 → instructionWritable ix a1.key) →
    (∀ a2, Slice.index_usize infos second_idx = .ok a2 → instructionWritable ix a2.key) →
    ∃ (c1 c2 : AspisX2.account_write.AccountCopyV1),
      fn ix infos first_idx second_idx = .ok (.Ok (c1, c2))

def X2InvokeCopyTwoCompletenessV10 (system : solana_pubkey.Pubkey) : Prop :=
  X2InvokeCopyTwoCompletenessV10For AspisX2.account_write.invoke_copy_two_v1 system

/-- **COMPLETENESS ROW 29 (NEW, 18 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_signed_copy_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:576`).
Sources: `programs/aspis-pool/src/account_write.rs:146-165`, `programs/aspis-pool/src/processor.rs:892,925`
(`create_pair_forest_nullifier_marker_if_needed_v1`), Agave `programs/system/src/system_processor.rs`,
and `solana-pubkey 2.4.0/src/lib.rs` (`MAX_SEEDS = 16`, `MAX_SEED_LEN = 32`).

Bounded CPI completeness statement for System Program nullifier-marker creation (`ASQ8` terminal
withdrawal): requires `ix.program_id = system`, non-empty bounded System instruction
(`4 ≤ ix.data.val.length ≤ 256`, `2 ≤ ix.accounts.val.length ≤ 8`), `2 ≤ infos.val.length ≤ 8`,
valid signer seeds (`seeds.val.length ≤ 2`, every inner slice `≤ 16 = MAX_SEEDS`, every seed byte
slice `≤ 32 = MAX_SEED_LEN`), in-bounds `account_idx.val < infos.val.length`, and target account
writable in `ix.accounts` (matching Agave's `PrivilegeEscalation` check and ensuring joint
compatibility with adopted `CopyOwnerAndAccountFrame` and `SignedCopyCpiReadbackRow32`). -/
def X2InvokeSignedCopyCompletenessV10For
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize →
      Result (core.result.Result AspisX2.account_write.AccountCopyV1
        AspisX2.solana_program_error.ProgramError))
    (system : solana_pubkey.Pubkey) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (account_idx : Usize),
    ix.program_id = system →
    4 ≤ ix.data.val.length →
    ix.data.val.length ≤ 256 →
    2 ≤ ix.accounts.val.length →
    ix.accounts.val.length ≤ 8 →
    2 ≤ infos.val.length →
    infos.val.length ≤ 8 →
    ValidSignerSeedsV10 seeds →
    account_idx.val < infos.val.length →
    (∀ acc, Slice.index_usize infos account_idx = .ok acc → instructionWritable ix acc.key) →
    ∃ copy : AspisX2.account_write.AccountCopyV1,
      fn ix infos seeds account_idx = .ok (.Ok copy)

def X2InvokeSignedCopyCompletenessV10 (system : solana_pubkey.Pubkey) : Prop :=
  X2InvokeSignedCopyCompletenessV10For AspisX2.account_write.invoke_signed_copy_v1 system

/-! ## 3. Clearly Labelled Rust `std` Value-Preservation Bundle and `CompletenessRows20261218` -/

/-- **Rust `std` value-preservation rows (Rows 3, 8, 10; witness-only, never used in soundness).**
Separated explicitly from the 26 existence-only completeness rows: each states implication-only
element preservation for `Vec::into_boxed_slice` (`library/alloc/src/vec/mod.rs:1731-1745`) or
`TryFrom<Box<[T]>> for Box<[T; N]>` (`library/alloc/src/boxed/convert.rs:272-282`). -/
structure StdValuePreservationRows20261218 : Prop where
  row3_x1IntoBoxVal : X1VecIntoBoxedSliceValueRow
  row8_x2IntoBoxVal : X2VecIntoBoxedSliceValueRow
  row10_x2BoxTryFromVal : X2BoxArrayTryFromValueRow

/-- **Witness-only bundle `CompletenessRows20261218`** (26 bounded existence-only completeness
rows + 3 explicitly separated Rust `std` value-preservation rows = 29 rows total).
Used ONLY in non-vacuity witnesses and obstruction analyses; never enters `theoremA5`,
`theoremB6_unified`, `theoremB6_inMemory`, or any soundness lemma. -/
structure CompletenessRows20261218
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports) : Prop where
  stdValueRows : StdValuePreservationRows20261218
  row1_x1TryReserve : X1VecTryReserveExactCompleteness
  row2_x1IntoBox : X1VecIntoBoxedSliceCompleteness
  row4_x1BoxTryFrom : X1BoxArrayTryFromCompleteness
  row5_x1PoolId : X1PoolProgramIdCompleteness
  row6_x1RegistryId : X1RegistryProgramIdCompleteness
  row7_x2IntoBox : X2VecIntoBoxedSliceCompleteness
  row9_x2BoxTryFrom : X2BoxArrayTryFromCompleteness
  row11_x2WriteData : X2WriteAccountDataCompletenessV10 cellBytes
  row12_x2TransferLamports : X2TransferLamportsCompleteness cellLamports
  row13_x2TryBorrowData : X2TryBorrowDataCompleteness cellBytes
  row14_x2RefDeref : X2RefDerefCompleteness
  row15_x2AccountLamports : X2AccountInfoLamportsCompleteness
  row16_x2RentMinBalance : X2RentMinimumBalanceCompleteness
  row17_x2RentIsExempt : X2RentIsExemptCompleteness
  row18_x2NativeLoaderId : X2NativeLoaderIdCompleteness
  row19_x2SetReturnData : X2SetReturnDataCompleteness
  row20_x2TxStackHeight : X2TxLevelStackHeightCompleteness
  row21_sharedHashv : SharedSha256HashvCompleteness
  row22_x2HashToBytes : X2HashToBytesCompleteness
  row23_x2FromUtf8 : X2FromUtf8CompletenessV10
  row24_x2CreateWithSeed : X2PubkeyCreateWithSeedCompleteness pool
  row25_x2FindPda : X2PubkeyFindProgramAddressCompleteness
  row26_x2InvokeForReturnData : X2InvokeForReturnDataCompletenessV10 dc lc H0
  row27_x2InvokeSignedCopyOwner : X2InvokeSignedCopyOwnerAndAccountCompletenessV10 system
  row28_x2InvokeCopyTwo : X2InvokeCopyTwoCompletenessV10 system
  row29_x2InvokeSignedCopy : X2InvokeSignedCopyCompletenessV10 system

/-! ## 4. Individual Consistency and Refutability of Every Repaired/Added Row (Rows 11, 23, 26–29) -/

/-- **Row 11 (`write_account_data_v1`, `≤ 8,256 B`)** consistency and refutability. -/
theorem row11_v10_consistent_and_refutable
    (cellBytes : PoolCellBytes)
    (accW : AspisX2.solana_account_info.AccountInfo) (hW : accW.is_writable = true) :
    (∃ fn, X2WriteAccountDataCompletenessV10For fn cellBytes) ∧
    (∃ fn, ¬ X2WriteAccountDataCompletenessV10For fn cellBytes) := by
  let emptySlice : Slice U8 := Array.to_slice (Std.Array.empty U8)
  refine ⟨⟨fun _ _ _ _ => .ok (.Ok ()), fun _ _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => .ok (.Err .InvalidAccountData), fun h => by
      have hx := h accW 0#usize 0#usize emptySlice hW (by scalar_tac)
        (by simp [emptySlice, Array.to_slice, Std.Array.empty])
        (by scalar_tac)
        (by simp [emptySlice, Array.to_slice, Std.Array.empty])
      cases Result.ok_injective hx⟩⟩

/-- **Row 23 (`from_utf8`, lowercase ASCII hex `≤ 32 B`)** consistency, refutability, AND explicit
rejection of NUL byte `0#u8` (fixes Probe C3). -/
theorem row23_v10_consistent_refutable_and_rejects_nul :
    (∃ fn, X2FromUtf8CompletenessV10For fn) ∧
    (∃ fn, ¬ X2FromUtf8CompletenessV10For fn) ∧
    ¬ isLowerHexByte 0#u8 := by
  let hexA : Slice U8 := Array.to_slice (Array.make 1#usize [97#u8] rfl)
  refine ⟨⟨fun _ => .ok (.Ok (toStr "")), fun _ _ _ => ⟨toStr "", rfl⟩⟩,
    ⟨fun _ => .fail .panic, fun h => by
      obtain ⟨_, hx⟩ := h hexA (by simp [hexA, Array.to_slice]) (by
        intro b hb
        simp [hexA, Array.to_slice] at hb
        subst hb
        right; constructor <;> decide)
      exact fail_ne_ok_v10 hx⟩,
    by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)⟩

/-- **Row 26 (`invoke_for_return_data_v1`)** unconditional parametric consistency and refutability
(fixes Probe C2 part 1), PLUS concrete refutability whenever any valid accepting verifier call exists. -/
theorem row26_v10_consistent_and_refutable
    (progId : solana_pubkey.Pubkey)
    (acc0 : AspisX2.solana_account_info.AccountInfo)
    (owned0 : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (bytes0 : ResultBytes) :
    (∀ snapFn entryFn, ∃ fn, X2InvokeForReturnDataCompletenessV10For fn snapFn entryFn) ∧
    (∃ snapFn entryFn fn, ¬ X2InvokeForReturnDataCompletenessV10For fn snapFn entryFn) := by
  let metas7 := vecOfListV10 (List.replicate 7 (dummyMetaV10 progId)) (by simp; scalar_tac)
  let data4 := vecOfListV10 [65#u8, 83#u8, 81#u8, 56#u8] (by simp; scalar_tac)
  let ix7 : AspisX2.solana_instruction.Instruction :=
    { program_id := progId, accounts := metas7, data := data4 }
  let infos7 := sliceOfListV10 (List.replicate 7 acc0) (by simp; scalar_tac)
  refine ⟨fun snapFn entryFn =>
    ⟨fun ix _ => .ok (.Ok (some (ix.program_id, alloc.vec.Vec.new U8))),
     fun ix _ _ _ _ _ _ _ _ _ _ => ⟨alloc.vec.Vec.new U8, by
       simp [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val], rfl⟩⟩,
    ⟨fun _ => .ok (owned0, .Ok 1#u64),
     fun _ _ _ _ => .ok (.Ok bytes0),
     fun _ _ => .ok (.Err .InvalidInstructionData),
     fun h => by
       obtain ⟨_, _, hx⟩ := h ix7 infos7 owned0 (.Ok 1#u64) bytes0
         (by simp [ix7, metas7, vecOfListV10_len])
         (by simp [ix7, data4, vecOfListV10_len])
         (by simp [ix7, data4, vecOfListV10_len])
         (by simp [infos7, sliceOfListV10_len])
         rfl rfl
       cases Result.ok_injective hx⟩⟩

/-- Concrete refutability of Row 26 at `(dc, lc, H0)`: for any valid 7-account accepting call,
the always-`Err` interpretation refutes `X2InvokeForReturnDataCompletenessV10For`. -/
theorem row26_v10_concrete_refutable_of_accepting_call
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (clock : core.result.Result U64 AspisX1.solana_program_error.ProgramError)
    (bytes : ResultBytes)
    (hAccts : ix.accounts.val.length = 7)
    (hDataLo : 4 ≤ ix.data.val.length)
    (hDataHi : ix.data.val.length ≤ 1024)
    (hInfos : infos.val.length = 7)
    (hSnap : paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock))
    (hEntry : AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H0))
      ix.program_id owned ix.data.slice clock = .ok (.Ok bytes)) :
    ¬ X2InvokeForReturnDataCompletenessV10For
      (fun _ _ => .ok (.Err .InvalidInstructionData))
      (fun i => paymentOwnedEntry (paymentCpiEntry dc lc i))
      (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H0))) := by
  intro h26
  obtain ⟨_, _, hx⟩ := h26 ix infos owned clock bytes hAccts hDataLo hDataHi hInfos hSnap hEntry
  cases Result.ok_injective hx

/-- **Rows 27–29 (`invoke_signed_copy_owner_and_account_v1`, `invoke_copy_two_v1`,
`invoke_signed_copy_v1`)** individual consistency and refutability. -/
theorem rows27_to_29_v10_consistent_and_refutable
    (system : solana_pubkey.Pubkey)
    (acc0 : AspisX2.solana_account_info.AccountInfo) :
    ((∃ fn, X2InvokeSignedCopyOwnerAndAccountCompletenessV10For fn system) ∧
     (∃ fn, ¬ X2InvokeSignedCopyOwnerAndAccountCompletenessV10For fn system)) ∧
    ((∃ fn, X2InvokeCopyTwoCompletenessV10For fn system) ∧
     (∃ fn, ¬ X2InvokeCopyTwoCompletenessV10For fn system)) ∧
    ((∃ fn, X2InvokeSignedCopyCompletenessV10For fn system) ∧
     (∃ fn, ¬ X2InvokeSignedCopyCompletenessV10For fn system)) := by
  let metas2 := vecOfListV10 [dummyMetaV10 acc0.key, dummyMetaV10 acc0.key] (by simp; scalar_tac)
  let data4 := vecOfListV10 [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)
  let sysIx : AspisX2.solana_instruction.Instruction :=
    { program_id := system, accounts := metas2, data := data4 }
  let infos2 := sliceOfListV10 [acc0, acc0] (by simp; scalar_tac)
  let zeroSeeds : Slice (Slice (Slice U8)) := Array.to_slice (Std.Array.empty _)
  have hSeedsValid : ValidSignerSeedsV10 zeroSeeds := by
    refine ⟨by simp [zeroSeeds, Array.to_slice, Std.Array.empty], ?_⟩
    intro inner hIn
    simp [zeroSeeds, Array.to_slice, Std.Array.empty] at hIn
  have hNe01 : (0#usize : Usize) ≠ 1#usize := by
    intro hEq
    have hv := congrArg UScalar.val hEq
    revert hv; decide
  have hWritAcc0 : instructionWritable sysIx acc0.key := by
    refine ⟨dummyMetaV10 acc0.key, ?_, rfl, rfl⟩
    change dummyMetaV10 acc0.key ∈ (alloc.vec.Vec.from [dummyMetaV10 acc0.key, dummyMetaV10 acc0.key] _).val
    rw [alloc.vec.Vec.from_val]
    exact List.mem_cons_self
  have hIdx0 : ∀ acc, Slice.index_usize infos2 0#usize = .ok acc → instructionWritable sysIx acc.key := by
    intro acc h
    have hEq : acc = acc0 := by
      have : Slice.index_usize infos2 0#usize = .ok acc0 := by
        simp [infos2, sliceOfListV10, Slice.index_usize, Slice.from_val]
      exact Result.ok_injective (h.symm.trans this)
    subst hEq; exact hWritAcc0
  have hIdx1 : ∀ acc, Slice.index_usize infos2 1#usize = .ok acc → instructionWritable sysIx acc.key := by
    intro acc h
    have hEq : acc = acc0 := by
      have : Slice.index_usize infos2 1#usize = .ok acc0 := by
        simp [infos2, sliceOfListV10, Slice.index_usize, Slice.from_val]
      exact Result.ok_injective (h.symm.trans this)
    subst hEq; exact hWritAcc0
  refine ⟨
    ⟨⟨fun _ _ _ _ _ => .ok (.Ok (system, dummyCopyV10 system)),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨system, dummyCopyV10 system, rfl⟩⟩,
     ⟨fun _ _ _ _ _ => .ok (.Err .InvalidInstructionData), fun h => by
       obtain ⟨_, _, hx⟩ := h sysIx infos2 zeroSeeds 0#usize 1#usize rfl
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         hSeedsValid
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         hNe01 hIdx1
       cases Result.ok_injective hx⟩⟩,
    ⟨⟨fun _ _ _ _ => .ok (.Ok (dummyCopyV10 system, dummyCopyV10 system)),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨dummyCopyV10 system, dummyCopyV10 system, rfl⟩⟩,
     ⟨fun _ _ _ _ => .ok (.Err .InvalidInstructionData), fun h => by
       obtain ⟨_, _, hx⟩ := h sysIx infos2 0#usize 1#usize rfl
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         hNe01 hIdx0 hIdx1
       cases Result.ok_injective hx⟩⟩,
    ⟨⟨fun _ _ _ _ => .ok (.Ok (dummyCopyV10 system)),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨dummyCopyV10 system, rfl⟩⟩,
     ⟨fun _ _ _ _ => .ok (.Err .InvalidInstructionData), fun h => by
       obtain ⟨_, hx⟩ := h sysIx infos2 zeroSeeds 0#usize rfl
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, data4, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [sysIx, metas2, vecOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         (by simp [infos2, sliceOfListV10_len])
         hSeedsValid
         (by simp [infos2, sliceOfListV10_len])
         hIdx0
       cases Result.ok_injective hx⟩⟩⟩

/-! ## 5. Parametric Forms of Adopted Runtime Rows for Joint Consistency (Defeats Probe C4) -/

/-- Parametric form of adopted `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried`. -/
def PoolBorrowCarriedFor
    (borrowFn : AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError ×
        (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit)))
    (derefFn : AspisX2.core.cell.Ref (Slice U8) → Result (Slice U8))
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ a guard release bytes,
    borrowFn a = .ok (.Ok guard, release) →
    derefFn guard = .ok bytes →
    bytes = cellBytes a.data

/-- Parametric form of adopted `PoolLamportsCarried`. -/
def PoolLamportsCarriedFor
    (lamFn : AspisX2.solana_account_info.AccountInfo → Result U64)
    (cellLamports : PoolCellLamports) : Prop :=
  ∀ a lam, lamFn a = .ok lam → lam = cellLamports a.lamports

/-- Parametric form of adopted `CopyOwnerAndAccountFrame`. -/
def CopyOwnerAndAccountFrameFor
    (invSignFn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError))
    (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ai own cp before,
    invSignFn ix infos seeds oi ai = .ok (.Ok (own, cp)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos seeds before key = before key

/-- Parametric form of adopted `AccountWriteBoundary.transferLamportsPoolFnV2`. -/
def TransferLamportsPoolFnV2For
    (trLamFn : AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → U64 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
    (lamportPost : TransferLamportsPostState) : Prop :=
  ∀ fromAcc toAcc amount before,
    fromAcc.key ≠ toAcc.key →
    amount.val ≤ (before fromAcc.key).copied_lamports.val →
    (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64 →
    trLamFn fromAcc toAcc amount = .ok (.Ok ()) →
    let after := lamportPost fromAcc toAcc amount before
    (after fromAcc.key).copied_lamports.val + amount.val = (before fromAcc.key).copied_lamports.val ∧
    (after toAcc.key).copied_lamports.val = (before toAcc.key).copied_lamports.val + amount.val ∧
    (after fromAcc.key).copied_owner = (before fromAcc.key).copied_owner ∧
    (after fromAcc.key).copied_data = (before fromAcc.key).copied_data ∧
    (after toAcc.key).copied_owner = (before toAcc.key).copied_owner ∧
    (after toAcc.key).copied_data = (before toAcc.key).copied_data ∧
    (∀ k, k ≠ fromAcc.key → k ≠ toAcc.key → after k = before k)

/-- Parametric form of adopted `AccountWriteBoundary.poolWriteData` (preserves owner/lamports
and non-target keys). -/
def PoolWriteDataFrameFor
    (writeFn : AspisX2.solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
    (w : WriteDataPostState) : Prop :=
  ∀ acc lo hi bs before,
    writeFn acc lo hi bs = .ok (.Ok ()) →
    let after := w acc lo hi bs before
    (after acc.key).copied_owner = (before acc.key).copied_owner ∧
    (after acc.key).copied_lamports = (before acc.key).copied_lamports ∧
    (∀ k, k ≠ acc.key → after k = before k)

/-- **Joint Satisfiability of ALL 29 Rows of `CompletenessRows20261218` TOGETHER WITH EVERY
Adopted Runtime Row, `PoolBorrowCarried`, AND `PoolLamportsCarried` (Defeats Probe C4)**:

Given any injective `Ref` representation `(mkRef, readRef)` (needed solely because
`AspisX2.core.cell.Ref` is an opaque Aeneas `axiom` type), exhibits ONE SINGLE coherent tuple of
model functions satisfying simultaneously:
- all 26 bounded existence completeness rows + 3 Rust `std` value-preservation rows (Rows 1–29);
- OOM panic on `Vec Lane12` length 46 (Row 7) and Agave cap panic at 20,001 slices (Row 21);
- **`PoolBorrowCarriedFor borrowFn derefFn cellBytes`** on EVERY account (including non-empty data!);
- **`PoolLamportsCarriedFor lamFn cellLamports`** on EVERY account (including non-zero lamports!);
- **`DataIsEmptyLinkFor isEmptyFn cellBytes`** on EVERY account slice;
- **`RuntimeLogReturnsFor logFn`**;
- **`AllocatePreservesOwnerRow`** on EVERY state and log;
- **`CopyOwnerAndAccountFrameFor invSignFn s`** on EVERY CPI call;
- **`PreprocessFeePayerOwnerRow`** on a fee-debiting transaction (`entry ≠ before`);
- **`SignedCopyCpiReadbackRow32`** on EVERY state and log;
- **`CpiReturnDataAttributionRowFor`** with a concrete 792-byte return buffer;
- **`AgaveExecutesPoolEntrypointRowFor`** on EVERY execution;
- **`TransferLamportsPoolFnV2For trLamFn lamportPost`** (genuine balance debit/credit post-state!);
- **`PoolWriteDataFrameFor writeFn w`**;
- **`poolPubkeyEq`** (`decide (x = y)`). -/
theorem completeness_rows_20261218_jointly_consistent_with_adopted_rows
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool system payer vault : solana_pubkey.Pubkey)
    (hPV : payer ≠ vault)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (mkRef : Slice U8 → AspisX2.core.cell.Ref (Slice U8))
    (readRef : AspisX2.core.cell.Ref (Slice U8) → Slice U8)
    (hRefInv : ∀ s : Slice U8, readRef (mkRef s) = s)
    (lane0 : Lane12) (h0 : solana_hash.Hash)
    (acc0 : AspisX2.solana_account_info.AccountInfo)
    (rent0 : AspisX2.solana_rent.Rent)
    (env0 : InvocationSyscalls7)
    (ixRet : AspisX2.solana_instruction.Instruction)
    (infosRet : Slice AspisX2.solana_account_info.AccountInfo)
    (retBuf792 : alloc.vec.Vec U8) (hRetLen : retBuf792.val.length = 792) :
    ∃ (tryRes : ∀ {T : Type}, alloc.vec.Vec T → Usize →
          Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError × alloc.vec.Vec T))
      (x1Into : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize) →
          Result (Slice (Array AspisX1.aspis_core.field.QM31 29#usize)))
      (x1Try : Slice (Array AspisX1.aspis_core.field.QM31 29#usize) →
          Result (core.result.Result (Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize)
            (Slice (Array AspisX1.aspis_core.field.QM31 29#usize))))
      (poolIdFn regIdFn : Result (Array U8 32#usize))
      (x2IntoL : alloc.vec.Vec Lane12 → Result (Slice Lane12))
      (x2IntoU : alloc.vec.Vec U8 → Result (Slice U8))
      (x2Try : Slice Lane12 → Result (core.result.Result (Array Lane12 8#usize) (Slice Lane12)))
      (writeFn : AspisX2.solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
          Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
      (trLamFn : AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → U64 →
          Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
      (borrowFn : AspisX2.solana_account_info.AccountInfo →
          Result (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError ×
            (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit)))
      (derefFn : AspisX2.core.cell.Ref (Slice U8) → Result (Slice U8))
      (lamFn : AspisX2.solana_account_info.AccountInfo → Result U64)
      (rentMinFn : AspisX2.solana_rent.Rent → Usize → Result U64)
      (rentExFn : AspisX2.solana_rent.Rent → U64 → Usize → Result Bool)
      (natLoaderVal : Result solana_pubkey.Pubkey)
      (setRetFn : Slice U8 → Result Unit)
      (txHeightVal : Result Usize)
      (hashvFn : Slice (Slice U8) → Result solana_hash.Hash)
      (hashBytesFn : solana_hash.Hash → Result (Array U8 32#usize))
      (utf8Fn : Slice U8 → Result (core.result.Result Str AspisX2.core.str.error.Utf8Error))
      (cwsFn : solana_pubkey.Pubkey → Str → solana_pubkey.Pubkey →
          Result (core.result.Result solana_pubkey.Pubkey AspisX2.solana_pubkey.PubkeyError))
      (pdaFn : Slice (Slice U8) → solana_pubkey.Pubkey → Result (solana_pubkey.Pubkey × U8))
      (invRetFn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
          Result (core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
            AspisX2.solana_program_error.ProgramError))
      (invSignFn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
          Slice (Slice (Slice U8)) → Usize → Usize →
          Result (core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
            AspisX2.solana_program_error.ProgramError))
      (invTwoFn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
          Usize → Usize →
          Result (core.result.Result
            (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
            AspisX2.solana_program_error.ProgramError))
      (invSignOneFn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
          Slice (Slice (Slice U8)) → Usize →
          Result (core.result.Result AspisX2.account_write.AccountCopyV1
            AspisX2.solana_program_error.ProgramError))
      (isEmptyFn : AspisX2.solana_account_info.AccountInfo → Result Bool)
      (logFn : Str → Result Unit)
      (u : InvocationPostState) (s : SignedInvocationPostState)
      (v : InvocationPostState) (w : WriteDataPostState)
      (lp : TransferLamportsPostState)
      (entryFn : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
          Result (core.result.Result Unit AspisX1.solana_program_error.ProgramError))
      (traceFn : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
          Result (core.result.Result ReturnWrites AspisX1.solana_program_error.ProgramError))
      (procFn : InvocationSyscalls7 → solana_pubkey.Pubkey →
          Slice AspisX2.solana_account_info.AccountInfo → Slice U8 →
          Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
      (txFee : Transaction21),
      -- All 29 rows of CompletenessRows20261218
      X1VecTryReserveExactCompletenessFor tryRes ∧
      X1VecIntoBoxedSliceCompletenessFor x1Into ∧
      X1VecIntoBoxedSliceValueRowFor x1Into ∧
      X1BoxArrayTryFromCompletenessFor x1Try ∧
      X1PoolProgramIdCompletenessFor poolIdFn ∧
      X1RegistryProgramIdCompletenessFor regIdFn ∧
      X2VecIntoBoxedSliceCompletenessFor x2IntoL x2IntoU ∧
      X2VecIntoBoxedSliceValueRowFor x2IntoL x2IntoU ∧
      (∀ vec : alloc.vec.Vec Lane12, vec.val.length = 46 → x2IntoL vec = .fail .panic) ∧
      X2BoxArrayTryFromCompletenessFor x2Try ∧
      X2BoxArrayTryFromValueRowFor x2Try ∧
      X2WriteAccountDataCompletenessV10For writeFn cellBytes ∧
      X2TransferLamportsCompletenessFor trLamFn cellLamports ∧
      X2TryBorrowDataCompletenessFor borrowFn cellBytes ∧
      X2RefDerefCompletenessFor derefFn ∧
      X2AccountInfoLamportsCompletenessFor lamFn ∧
      X2RentMinimumBalanceCompletenessFor rentMinFn ∧
      X2RentIsExemptCompletenessFor rentExFn ∧
      X2NativeLoaderIdCompletenessFor natLoaderVal ∧
      X2SetReturnDataCompletenessFor setRetFn ∧
      X2TxLevelStackHeightCompletenessFor txHeightVal ∧
      SharedSha256HashvCompletenessFor hashvFn ∧
      (∀ parts : Slice (Slice U8), parts.val.length = 20001 → hashvFn parts = .fail .panic) ∧
      X2HashToBytesCompletenessFor hashBytesFn ∧
      X2FromUtf8CompletenessV10For utf8Fn ∧
      X2PubkeyCreateWithSeedCompletenessFor cwsFn pool ∧
      X2PubkeyFindProgramAddressCompletenessFor pdaFn ∧
      X2InvokeForReturnDataCompletenessV10For invRetFn
        (fun i => paymentOwnedEntry (paymentCpiEntry dc lc i))
        (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H0))) ∧
      X2InvokeSignedCopyOwnerAndAccountCompletenessV10For invSignFn system ∧
      X2InvokeCopyTwoCompletenessV10For invTwoFn system ∧
      X2InvokeSignedCopyCompletenessV10For invSignOneFn system ∧
      -- ALL adopted runtime rows (including PoolBorrowCarried & PoolLamportsCarried, defeating Probe C4!)
      PoolBorrowCarriedFor borrowFn derefFn cellBytes ∧
      PoolLamportsCarriedFor lamFn cellLamports ∧
      (∀ ac, DataIsEmptyLinkFor isEmptyFn cellBytes ac) ∧
      RuntimeLogReturnsFor logFn ∧
      (∀ st (L : List (Entry Unit)), AllocatePreservesOwnerRow system u s v w st L) ∧
      CopyOwnerAndAccountFrameFor invSignFn s ∧
      (PreprocessFeePayerOwnerRow system txFee ∧
        (txFee.entry payer).copied_lamports ≠ (txFee.before payer).copied_lamports) ∧
      (∀ st (L : List (Entry32 Unit)), SignedCopyCpiReadbackRow32 invSignOneFn u s v w lp st L) ∧
      CpiReturnDataAttributionRowFor entryFn traceFn dc lc ixRet infosRet
        (some (ixRet.program_id, retBuf792)) ∧
      (∀ r : Execution21, AgaveExecutesPoolEntrypointRowFor procFn pool env0 r) ∧
      TransferLamportsPoolFnV2For trLamFn lp ∧
      PoolWriteDataFrameFor writeFn w := by
  obtain ⟨tryRes, h1⟩ := row1_x1TryReserve_consistent_and_refutable.1
  obtain ⟨x1Into, h2, h3⟩ := rows2_3_x1IntoBox_consistent_and_refutable.1
  obtain ⟨x1Try, h4⟩ := row4_x1BoxTryFrom_consistent_and_refutable.1
  obtain ⟨poolIdFn, h5⟩ := rows5_6_x1ProgramIds_consistent_and_refutable.1
  obtain ⟨regIdFn, h6⟩ := rows5_6_x1ProgramIds_consistent_and_refutable.2.2.1
  obtain ⟨x2IntoL, x2IntoU, h7, h8, hOom46⟩ := (rows7_8_x2IntoBox_consistent_and_refutable lane0).1
  obtain ⟨x2Try, h9, h10⟩ := (rows9_10_x2BoxTryFrom_consistent_and_refutable lane0).1
  obtain ⟨⟨rentMinFn, h16⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.1
  obtain ⟨⟨rentExFn, h17⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.1
  obtain ⟨⟨natLoaderVal, h18⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.1
  obtain ⟨⟨setRetFn, h19⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.2.1
  obtain ⟨⟨txHeightVal, h20⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.2.2
  obtain ⟨⟨hashvFn, h21, hCap20001⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).1
  obtain ⟨⟨hashBytesFn, h22⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.1
  obtain ⟨utf8Fn, h23⟩ := row23_v10_consistent_refutable_and_rejects_nul.1
  obtain ⟨⟨cwsFn, h24⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.2.2.1
  obtain ⟨⟨pdaFn, h25⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.2.2.2
  obtain ⟨txFee, hFeeRow, hFeeChg, _⟩ := preprocessFeePayerOwnerRow_sat system pool payer vault hPV
  -- Faithful carried-cell borrow, deref, lamports, data_is_empty:
  let borrowFn : AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError ×
        (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit)) :=
    fun a => .ok (.Ok (mkRef (cellBytes a.data)), fun _ => ())
  let derefFn : AspisX2.core.cell.Ref (Slice U8) → Result (Slice U8) :=
    fun r => .ok (readRef r)
  let lamFn : AspisX2.solana_account_info.AccountInfo → Result U64 :=
    fun a => .ok (cellLamports a.lamports)
  let isEmptyFn : AspisX2.solana_account_info.AccountInfo → Result Bool :=
    fun a => .ok (decide ((cellBytes a.data).val = []))
  -- Faithful lamport transfer post-state (exact debit/credit arithmetic):
  let lpModel : TransferLamportsPostState := fun fromAcc toAcc amount before k =>
    if hCond : fromAcc.key ≠ toAcc.key ∧
        amount.val ≤ (before fromAcc.key).copied_lamports.val ∧
        (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64 then
      if k = fromAcc.key then
        { before k with copied_lamports := (U64.ofNatCore ((before fromAcc.key).copied_lamports.val - amount.val)
            (by have := (before fromAcc.key).copied_lamports.hBounds; omega)) }
      else if k = toAcc.key then
        { before k with copied_lamports := (U64.ofNatCore ((before toAcc.key).copied_lamports.val + amount.val)
            (by have h2 := hCond.2.2; change (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64; omega)) }
      else before k
    else before k
  -- Faithful signed CPI readback & owner-preserving post-states:
  let uModel : InvocationPostState := fun _ _ st => st
  let vModel : InvocationPostState := fun _ _ st => st
  let wModel : WriteDataPostState := fun _ _ _ _ st => st
  let sModel : SignedInvocationPostState := fun ix _ _ st k =>
    if instructionWritable ix k then dummyCopyV10 system else st k
  let invRetModel : AspisX2.solana_instruction.Instruction →
      Slice AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
        AspisX2.solana_program_error.ProgramError) :=
    fun ix _ => .ok (.Ok (some (ix.program_id, retBuf792)))
  let invSignModel : AspisX2.solana_instruction.Instruction →
      Slice AspisX2.solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError) :=
    fun _ _ _ _ _ => .ok (.Ok (system, dummyCopyV10 system))
  let invTwoModel : AspisX2.solana_instruction.Instruction →
      Slice AspisX2.solana_account_info.AccountInfo → Usize → Usize →
      Result (core.result.Result
        (AspisX2.account_write.AccountCopyV1 × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError) :=
    fun _ _ _ _ => .ok (.Ok (dummyCopyV10 system, dummyCopyV10 system))
  let invSignOneModel : AspisX2.solana_instruction.Instruction →
      Slice AspisX2.solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize →
      Result (core.result.Result AspisX2.account_write.AccountCopyV1
        AspisX2.solana_program_error.ProgramError) :=
    fun ix infos _ idx =>
      if ∀ acc, Slice.index_usize infos idx = .ok acc → instructionWritable ix acc.key then
        .ok (.Ok (dummyCopyV10 system))
      else
        .ok (.Err .InvalidArgument)
  let entryModel : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result Unit AspisX1.solana_program_error.ProgramError) :=
    fun _ _ _ => .ok (.Ok ())
  let traceModel : solana_pubkey.Pubkey → Slice AspisX1.solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result ReturnWrites AspisX1.solana_program_error.ProgramError) :=
    fun pid _ _ => .ok (.Ok [(pid, retBuf792)])
  let procModel : InvocationSyscalls7 → solana_pubkey.Pubkey →
      Slice AspisX2.solana_account_info.AccountInfo → Slice U8 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError) :=
    fun _ _ _ _ => .ok (.Ok ())
  -- Prove AllocatePreservesOwnerRow for sModel (owner stays `system` whenever pre-owner is `system`)
  have hAllocPres : ∀ (st : PhysicalAccountState) (L : List (Entry Unit)),
      AllocatePreservesOwnerRow system uModel sModel vModel wModel st L := by
    intro st L
    induction L generalizing st with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, ih (AspisRefine.Pool.Faithful31.effect uModel sModel vModel wModel st e)⟩
      cases e with
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial
      | pool c =>
        intro _ _ account _ _ hOwn
        have hsOwn : ∀ ix infos seeds,
            (sModel ix infos seeds st account).copied_owner = system := by
          intro ix infos seeds
          dsimp only [sModel]
          split_ifs
          · rfl
          · exact hOwn
        cases c with
        | invoke _ _ _ _ _ => exact hOwn
        | invoke_signed _ _ ix infos seeds _ => exact hsOwn ix infos seeds
        | invoke_copy_v1 _ _ _ _ _ _ => exact hOwn
        | invoke_copy_two_v1 _ _ _ _ _ _ _ => exact hOwn
        | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact hsOwn ix infos seeds
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => exact hsOwn ix infos seeds
        | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => exact hsOwn ix infos seeds
  -- Prove SignedCopyCpiReadbackRow32 for invSignOneModel and sModel
  have hReadback : ∀ (st : PhysicalAccountState) (L : List (Entry32 Unit)),
      SignedCopyCpiReadbackRow32 invSignOneModel uModel sModel vModel wModel lpModel st L := by
    intro st L
    induction L generalizing st with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, ih (AspisRefine.Pool.Faithful32.effect32 uModel sModel vModel wModel lpModel st e)⟩
      cases e with
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial
      | TRANSFER_LAMPORTS _ _ _ _ => trivial
      | pool c =>
        cases c with
        | invoke _ _ _ _ _ => trivial
        | invoke_signed _ _ _ _ _ _ => trivial
        | invoke_copy_v1 _ _ _ _ _ _ => trivial
        | invoke_copy_two_v1 _ _ _ _ _ _ _ => trivial
        | invoke_signed_copy_owner_and_account_v1 _ _ _ _ _ _ _ _ => trivial
        | invoke_signed_copy_two_v1 _ _ _ _ _ _ _ _ => trivial
        | invoke_signed_copy_v1 _ _ ix infos seeds idx res =>
          cases res with
          | Err _ => trivial
          | Ok copy =>
            intro hExec acc hIdx
            dsimp only [invSignOneModel] at hExec
            split_ifs at hExec with hWrit
            · have hCopyEq : copy = dummyCopyV10 system :=
                (core.result.Result.Ok.inj (Result.ok_injective hExec)).symm
              subst hCopyEq
              have hW : instructionWritable ix acc.key := hWrit acc hIdx
              simp only [sModel, hW, ↓reduceIte]
            · cases Result.ok_injective hExec
  -- Prove TransferLamportsPoolFnV2For for lpModel
  have hTransferV2 : TransferLamportsPoolFnV2For (fun _ _ _ => .ok (.Ok ())) lpModel := by
    intro fromAcc toAcc amount before hNe hLe hNoOv _
    have hCond : fromAcc.key ≠ toAcc.key ∧
        amount.val ≤ (before fromAcc.key).copied_lamports.val ∧
        (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64 := ⟨hNe, hLe, hNoOv⟩
    have hFrom : lpModel fromAcc toAcc amount before fromAcc.key =
        { before fromAcc.key with
          copied_lamports := U64.ofNatCore ((before fromAcc.key).copied_lamports.val - amount.val)
            (by have := (before fromAcc.key).copied_lamports.hBounds; omega) } := by
      dsimp only [lpModel]
      rw [dite_eq_left hCond, ite_eq_left rfl]
    have hTo : lpModel fromAcc toAcc amount before toAcc.key =
        { before toAcc.key with
          copied_lamports := U64.ofNatCore ((before toAcc.key).copied_lamports.val + amount.val)
            (by change (before toAcc.key).copied_lamports.val + amount.val < 2 ^ 64; omega) } := by
      dsimp only [lpModel]
      rw [dite_eq_left hCond, ite_eq_right hNe.symm, ite_eq_left rfl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFrom]; change ((before fromAcc.key).copied_lamports.val - amount.val) + amount.val = _; omega
    · rw [hTo]; rfl
    · rw [hFrom]
    · rw [hFrom]
    · rw [hTo]
    · rw [hTo]
    · intro k hk1 hk2
      dsimp only [lpModel]
      rw [dite_eq_left hCond, ite_eq_right hk1, ite_eq_right hk2]
  -- Assemble the complete joint model tuple
  refine ⟨tryRes, x1Into, x1Try, poolIdFn, regIdFn, x2IntoL, x2IntoU, x2Try,
    fun _ _ _ _ => .ok (.Ok ()),
    fun _ _ _ => .ok (.Ok ()),
    borrowFn, derefFn, lamFn,
    rentMinFn, rentExFn, natLoaderVal, setRetFn, txHeightVal,
    hashvFn, hashBytesFn, utf8Fn, cwsFn, pdaFn,
    invRetModel, invSignModel, invTwoModel, invSignOneModel,
    isEmptyFn, fun _ => .ok (),
    uModel, sModel, vModel, wModel, lpModel,
    entryModel, traceModel, procModel, txFee,
    h1, h2, h3, h4, h5, h6, h7, h8, hOom46, h9, h10,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun a _ => ⟨mkRef (cellBytes a.data), fun _ => (), rfl⟩,
    fun r => ⟨readRef r, rfl⟩,
    fun a => ⟨cellLamports a.lamports, rfl⟩,
    h16, h17, h18, h19, h20, h21, hCap20001, h22, h23, h24, h25,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hAllocPres, ?_, ⟨hFeeRow, hFeeChg⟩, hReadback, ?_, ?_,
    hTransferV2, ?_⟩
  · -- Row 26 (invRetModel returns retBuf792 of length 792 ≤ 1024)
    intro ix _ _ _ _ _ _ _ _ _ _
    exact ⟨retBuf792, by omega, rfl⟩
  · -- Row 27
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨system, dummyCopyV10 system, rfl⟩
  · -- Row 28
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨dummyCopyV10 system, dummyCopyV10 system, rfl⟩
  · -- Row 29
    intro ix infos _ idx _ _ _ _ _ _ _ _ _ hWrit
    exact ⟨dummyCopyV10 system, by dsimp only [invSignOneModel]; exact ite_eq_left hWrit⟩
  · -- PoolBorrowCarriedFor (holds for EVERY account, including non-empty data!)
    intro a guard release bytes hB hD
    have hG : guard = mkRef (cellBytes a.data) :=
      (core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hB)).1).symm
    subst hG
    have hEq : bytes = readRef (mkRef (cellBytes a.data)) := (Result.ok_injective hD).symm
    exact hEq.trans (hRefInv (cellBytes a.data))
  · -- PoolLamportsCarriedFor (holds for EVERY account, including non-zero lamports!)
    intro a lam hL
    exact (Result.ok_injective hL).symm
  · -- DataIsEmptyLinkFor (holds for EVERY account slice!)
    intro ac _ a _ hE
    exact of_decide_eq_true (Result.ok_injective hE)
  · -- RuntimeLogReturnsFor
    exact ⟨rfl, rfl, rfl⟩
  · -- CopyOwnerAndAccountFrameFor
    intro ix _ _ _ _ _ _ before _ key hnw
    simp only [sModel, hnw, ↓reduceIte]
  · -- CpiReturnDataAttributionRowFor
    refine ⟨rfl, ?_⟩
    intro bytes hTr
    have hPair := List.cons.inj (core.result.Result.Ok.inj (Result.ok_injective hTr))
    have hB : bytes = retBuf792 := (Prod.mk.inj hPair.1).2.symm
    subst hB
    exact ⟨bytes, rfl, rfl⟩
  · -- AgaveExecutesPoolEntrypointRowFor
    intro _ _ _ _ _ _ _ _ _ _ _
    rfl
  · -- PoolWriteDataFrameFor
    intro _ _ _ _ _ _
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-! ## 6. Zero-Parameter Concrete Carrier Model (Proves Non-Empty Data & Non-Zero Lamports Jointly Satisfy Carried Rows) -/

/-- Concrete carrier account mirroring `AspisX2.solana_account_info.AccountInfo` with concrete
Lean types (`RefM := Slice U8`, `RcCellBytesM := Slice U8`, `RcCellLamM := U64`, `PubkeyM := Array U8 32#usize`),
requiring ZERO free parameters or axioms. -/
structure ConcreteCarrierAccount where
  key : Array U8 32#usize
  lamports : U64
  data : Slice U8
  owner : Array U8 32#usize
  is_signer : Bool
  is_writable : Bool

/-- **Zero-parameter concrete carrier model**: exhibits two concrete accounts (a 384-byte
Pool-owned master account with `5,000,000` lamports and a 0-byte System-owned payer account with
`1,000,000,000` lamports) together with faithful `borrow`, `deref`, `lamports`, and `data_is_empty`
models satisfying `PoolBorrowCarried`, `PoolLamportsCarried`, and `DataIsEmptyLink` simultaneously
with non-empty data (`384 > 0`) and non-zero lamports (`5,000,000 > 0`), with ZERO free parameters. -/
theorem completeness_rows_20261218_concrete_carrier_model_sat :
    let masterData : Slice U8 := Slice.from (List.replicate 384 1#u8) (by rw [List.length_replicate]; scalar_tac)
    let emptyData : Slice U8 := Slice.from [] (by simp)
    let masterKey : Array U8 32#usize := Array.from (List.replicate 32 1#u8) (by rw [List.length_replicate]; scalar_tac)
    let payerKey : Array U8 32#usize := Array.from (List.replicate 32 2#u8) (by rw [List.length_replicate]; scalar_tac)
    let poolKey : Array U8 32#usize := Array.from (List.replicate 32 3#u8) (by rw [List.length_replicate]; scalar_tac)
    let sysKey : Array U8 32#usize := Array.from (List.replicate 32 0#u8) (by rw [List.length_replicate]; scalar_tac)
    let masterAcc : ConcreteCarrierAccount :=
      { key := masterKey, lamports := 5000000#u64, data := masterData, owner := poolKey,
        is_signer := false, is_writable := true }
    let payerAcc : ConcreteCarrierAccount :=
      { key := payerKey, lamports := 1000000000#u64, data := emptyData, owner := sysKey,
        is_signer := true, is_writable := true }
    let borrowFn : ConcreteCarrierAccount → Result (core.result.Result (Slice U8) Unit) :=
      fun a => .ok (.Ok a.data)
    let derefFn : Slice U8 → Result (Slice U8) := fun r => .ok r
    let lamFn : ConcreteCarrierAccount → Result U64 := fun a => .ok a.lamports
    let isEmptyFn : ConcreteCarrierAccount → Result Bool := fun a => .ok (decide (a.data.val = []))
    -- Non-empty master data & non-zero lamports
    masterAcc.data.val.length = 384 ∧
    masterAcc.lamports.val = 5000000 ∧
    masterAcc.data.val ≠ payerAcc.data.val ∧
    -- Borrow completeness + PoolBorrowCarried
    (∀ a, a.data.val.length ≤ 65536 → ∃ g, borrowFn a = .ok (.Ok g)) ∧
    (∀ a g bs, borrowFn a = .ok (.Ok g) → derefFn g = .ok bs → bs = a.data) ∧
    -- Lamports completeness + PoolLamportsCarried
    (∀ a, ∃ lam, lamFn a = .ok lam) ∧
    (∀ a lam, lamFn a = .ok lam → lam = a.lamports) ∧
    -- DataIsEmptyLink (both directions hold faithfully!)
    (∀ a, isEmptyFn a = .ok true ↔ a.data.val = []) := by
  intro masterData emptyData masterKey payerKey poolKey sysKey masterAcc payerAcc
    borrowFn derefFn lamFn isEmptyFn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Slice.from (List.replicate 384 1#u8) _).val.length = 384
    rw [Slice.from_val, List.length_replicate]
  · rfl
  · intro hEq
    have hLen := congrArg List.length hEq
    change (Slice.from (List.replicate 384 1#u8) _).val.length = (Slice.from [] _).val.length at hLen
    rw [Slice.from_val, Slice.from_val, List.length_replicate] at hLen
    exact absurd hLen (by decide)
  · intro a _; exact ⟨a.data, rfl⟩
  · intro a g bs hB hD
    have hG : g = a.data := (core.result.Result.Ok.inj (Result.ok_injective hB)).symm
    subst hG
    exact (Result.ok_injective hD).symm
  · intro a; exact ⟨a.lamports, rfl⟩
  · intro a lam hL; exact (Result.ok_injective hL).symm
  · intro a
    constructor
    · intro h; exact of_decide_eq_true (Result.ok_injective h)
    · intro h; simp [isEmptyFn, h]

#print axioms row11_v10_consistent_and_refutable
#print axioms row23_v10_consistent_refutable_and_rejects_nul
#print axioms row26_v10_consistent_and_refutable
#print axioms row26_v10_concrete_refutable_of_accepting_call
#print axioms rows27_to_29_v10_consistent_and_refutable
#print axioms completeness_rows_20261218_jointly_consistent_with_adopted_rows
#print axioms completeness_rows_20261218_concrete_carrier_model_sat

end AspisE2E.CompletenessRowsV10

