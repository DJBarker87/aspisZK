import AspisBlitzRustAllocLeaf
import AspisBlitzRustCleanFilter
import E2EHarvestAcceptedIds
import E2ECheckpointRootInvariant
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import PoolNativeLamportBounds32

/-!
# E2ECompletenessRows — Bounded Decomposed Witness-Only Completeness Rows (Owner Decisions, 16 & 17 December 2026)

Binding owner decisions (16 December 2026, extended 17 December 2026 after `AUDIT-B8.md`):
a decomposed set of **witness-only COMPLETENESS rows** covers every opaque Rust standard-library,
Solana SDK, syscall, account-write, and CPI external that blocks a `processTraceAt7S solanaSpec`-executed
native-SOL payout. Each row covers a single external, is **bounded to the exact sizes and valid inputs
the Aspis code uses** (within Solana's 32 KiB SBF heap and Agave's syscall caps), cites its Rust std /
Agave / `solana-program` / crate source, is declared as a named `Prop` definition (never a Lean `axiom`),
and is proved individually and jointly consistent (by exhibiting explicit model functions) as well as
refutable.

**Binding usage rules**:
- Every row in this file is labelled **COMPLETENESS**.
- These rows may be used **ONLY in non-vacuity witnesses**, never as a premise of `theoremA5`,
  `theoremB6_unified`, `theoremB6_inMemory`, or any soundness lemma.
- `SameHashBytes` is **NOT** adopted here or anywhere in this branch.
- Existence rows (`.ok` success) are separated from functional-preservation rows (`s.val = v.val`,
  `arr.val = s.val`), each with its own Rust std citation.

### Complete inventory (28 rows: 25 existence-only COMPLETENESS rows + 3 Rust std value-preservation rows)

Verifier (`AspisX1`) rows (1–6):
1.  `X1VecTryReserveExactCompleteness` (`AspisX1.alloc.vec.Vec.try_reserve_exact`, 7 static sizes, `25,015 B < 32 KiB`)
2.  `X1VecIntoBoxedSliceCompleteness` (`AspisX1.alloc.vec.Vec.into_boxed_slice`, existence only, `len = 3`)
3.  `X1VecIntoBoxedSliceValueRow` (`AspisX1.alloc.vec.Vec.into_boxed_slice`, Rust std value preservation, `len = 3`)
4.  `X1BoxArrayTryFromCompleteness` (`AspisX1.BoxArray...try_from`, existence only, `len = 3`)
5.  `X1PoolProgramIdCompleteness` (`AspisX1.r1_pool_adapter.pool_program_id`)
6.  `X1RegistryProgramIdCompleteness` (`AspisX1.r1_pool_adapter.registry_program_id`)

Pool (`AspisX2`) std allocation & value-preservation rows (7–10; fixes & splits V8 Rows 4–5):
7.  `X2VecIntoBoxedSliceCompleteness` (`AspisX2.alloc.vec.Vec.into_boxed_slice`, existence only, bounded `Lane12 ≤ 8` [`5,760 B < 32 KiB`] and `U8 ≤ 1,024` [`1 KiB < 32 KiB`])
8.  `X2VecIntoBoxedSliceValueRow` (`AspisX2.alloc.vec.Vec.into_boxed_slice`, Rust std implication-only value preservation)
9.  `X2BoxArrayTryFromCompleteness` (`AspisX2.BoxArray...try_from`, existence only, bounded `len = 8`)
10. `X2BoxArrayTryFromValueRow` (`AspisX2.BoxArray...try_from`, Rust std implication-only value preservation)

Pool (`AspisX2`) & Shared (`AspisShared`) SDK, syscall, account-write, and CPI rows (11–28):
11. `X2WriteAccountDataCompleteness` (`AspisX2.account_write.write_account_data_v1`, bounded `≤ 10,240 B`)
12. `X2TransferLamportsCompleteness` (`AspisX2.account_write.transfer_lamports_v1`, bounded distinct writable accounts)
13. `X2TryBorrowDataCompleteness` (`AspisX2.solana_account_info.AccountInfo.try_borrow_data`, bounded `≤ 65,536 B`)
14. `X2RefDerefCompleteness` (`AspisX2.core.cell.Ref...deref`, existence on `Ref (Slice U8)`)
15. `X2AccountInfoLamportsCompleteness` (`AspisX2.solana_account_info.AccountInfo.impl.lamports`)
16. `X2RentMinimumBalanceCompleteness` (`AspisX2.solana_rent.Rent.minimum_balance`, bounded `len ≤ 10,240 B`)
17. `X2RentIsExemptCompleteness` (`AspisX2.solana_rent.Rent.is_exempt`, bounded `len ≤ 10,240 B`)
18. `X2NativeLoaderIdCompleteness` (`AspisX2.solana_sdk_ids.native_loader.id`)
19. `X2SetReturnDataCompleteness` (`AspisX2.solana_program.program.set_return_data`, bounded `≤ 1,024 B`)
20. `X2TxLevelStackHeightCompleteness` (`AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize`)
21. `SharedSha256HashvCompleteness` (`solana_sha256_hasher.hashv`, bounded `≤ 8` slices, each `≤ 1,024 B`; NOT `SameHashBytes`)
22. `X2HashToBytesCompleteness` (`AspisX2.solana_hash.Hash.to_bytes`, existence only; NOT `SameHashBytes`)
23. `X2FromUtf8Completeness` (`AspisX2.core.str.converts.from_utf8`, bounded valid ASCII `≤ 32 B`)
24. `X2PubkeyCreateWithSeedCompleteness` (`AspisX2.solana_pubkey.Pubkey.create_with_seed`, bounded `seed ≤ 32 B`)
25. `X2PubkeyFindProgramAddressCompleteness` (`AspisX2.solana_pubkey.Pubkey.find_program_address`, bounded `≤ 4` seeds, each `≤ 32 B`)
26. `X2InvokeForReturnDataCompleteness` (`AspisX2.account_write.invoke_for_return_data_v1`, bounded accepting verifier CPI at fixed `H0`)
27. `X2InvokeSignedCopyOwnerAndAccountCompleteness` (`AspisX2.account_write.invoke_signed_copy_owner_and_account_v1`, bounded System creation CPI)
28. `X2InvokeCopyTwoCompleteness` (`AspisX2.account_write.invoke_copy_two_v1`, bounded System deposit-transfer CPI)

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false

noncomputable section

namespace AspisE2E.CompletenessRows

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine (dig)
open AspisRefine.Stage2 (ResultBytes)
open AspisRefine.Payment (DataCells LamportCells paymentOwnedEntry paymentCpiEntry)
open AspisRefine.BorrowFix12 (Lane12)
open AspisX2 (PoolCellLamports)
open AspisBlitzRustAlloc (VerifierSevenAllocsOK filled_of_try_reserve_exact)
open AspisBlitzRustClean (ClaimsBoxOK)
open AspisE2E.CheckpointRoots (BoxArrayFromVec8)
open AspisE2E.ReleaseIds (Binds)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

/-! ## 1. Verifier (`AspisX1`) Allocation & Program-ID Completeness Rows (Rows 1–6) -/

/-- **COMPLETENESS ROW 1 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.alloc.vec.Vec.try_reserve_exact`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:91`).
Rust std source: `library/alloc/src/vec/mod.rs:1578` (`Vec::try_reserve_exact`).

Bounded existence statement: on a freshly allocated empty `Vec::new`, `try_reserve_exact` succeeds
for the exact seven static compile-time small element counts used by the emitted verifier
(`14,759 × 1 B`, `3 × 464 B`, `22 × 96 B`, `22 × 64 B`, `22 × 16 B`, `416 × 8 B`, `26 × 64 B`;
total `25,015 B < 32,768 B`, fitting inside Solana's 32 KiB SBF bump heap). Makes no claim about
vector contents (handled separately by adopted `AllocatorABICompilerSourceToELF.tryReserveExact`). -/
def X1VecTryReserveExactCompletenessFor
    (fn : ∀ {T : Type}, alloc.vec.Vec T → Usize →
      Result (core.result.Result Unit AspisX1.alloc.collections.TryReserveError × alloc.vec.Vec T)) : Prop :=
  (∃ out, fn (alloc.vec.Vec.new U8) 14759#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 29#usize)) 3#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 6#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 4#usize)) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new AspisX1.aspis_core.field.QM31) 22#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new U64) 416#usize = .ok (.Ok (), out)) ∧
  (∃ out, fn (alloc.vec.Vec.new (Array AspisX1.aspis_core.field.QM31 4#usize)) 26#usize = .ok (.Ok (), out))

def X1VecTryReserveExactCompleteness : Prop :=
  X1VecTryReserveExactCompletenessFor (fun v n => AspisX1.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n)

/-- **COMPLETENESS ROW 2 (adopted 16 Dec 2026, split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.alloc.vec.Vec.into_boxed_slice`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:101`).
Rust std source: `library/alloc/src/vec/mod.rs:1731` (`Vec::into_boxed_slice`).

Bounded existence-only statement: converting a length-3 `Vec<[QM31; 29]>` (`3 × 464 = 1,392 B < 32 KiB`,
the single call site `r1_semantic.claims`) into a boxed slice returns `.ok box`. Element/length
preservation is stated separately in `X1VecIntoBoxedSliceValueRow`. -/
def X1VecIntoBoxedSliceCompletenessFor
    (fn : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize) →
      Result (Slice (Array AspisX1.aspis_core.field.QM31 29#usize))) : Prop :=
  ∀ (v : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ box : Slice (Array AspisX1.aspis_core.field.QM31 29#usize), fn v = .ok box

def X1VecIntoBoxedSliceCompleteness : Prop :=
  X1VecIntoBoxedSliceCompletenessFor (AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)

/-- **COMPLETENESS ROW 3 — Rust std functional preservation (split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.alloc.vec.Vec.into_boxed_slice`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:101`).
Rust std source: `library/alloc/src/vec/mod.rs:1731-1745` (`Vec::into_boxed_slice` calls `shrink_to_fit`
and moves the owned slice `self.len` elements without modifying elements or length).

Implication-only value preservation on length-3 `Vec<[QM31; 29]>`: whenever `into_boxed_slice v = .ok box`,
`box.val = v.val`. Asserts no allocation success on its own. -/
def X1VecIntoBoxedSliceValueRowFor
    (fn : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize) →
      Result (Slice (Array AspisX1.aspis_core.field.QM31 29#usize))) : Prop :=
  ∀ (v : alloc.vec.Vec (Array AspisX1.aspis_core.field.QM31 29#usize))
    (box : Slice (Array AspisX1.aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    fn v = .ok box →
    box.val = v.val

def X1VecIntoBoxedSliceValueRow : Prop :=
  X1VecIntoBoxedSliceValueRowFor (AspisX1.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)

/-- **COMPLETENESS ROW 4 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:82`).
Rust std source: `library/alloc/src/boxed/convert.rs:272` (`TryFrom<Box<[T]>> for Box<[T; N]>`).

Bounded existence-only statement: zero-allocation pointer cast of any length-3 `Box<[[QM31; 29]]>`
(the single call site `r1_semantic.claims`) into `Box<[[QM31; 29]; 3]>` succeeds with `.ok (.Ok seed)`. -/
def X1BoxArrayTryFromCompletenessFor
    (fn : Slice (Array AspisX1.aspis_core.field.QM31 29#usize) →
      Result (core.result.Result (Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize)
        (Slice (Array AspisX1.aspis_core.field.QM31 29#usize)))) : Prop :=
  ∀ (box : Slice (Array AspisX1.aspis_core.field.QM31 29#usize)),
    box.val.length = 3 →
    ∃ seed : Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize, fn box = .ok (.Ok seed)

def X1BoxArrayTryFromCompleteness : Prop :=
  X1BoxArrayTryFromCompletenessFor
    (AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize)

/-- **COMPLETENESS ROW 5 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.r1_pool_adapter.pool_program_id`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:216`).
Source: `programs/r1-cost-probe/src/r1_pool_adapter.rs:89-91`
(private `fn pool_program_id() -> [u8; 32]`, returning the compile-time 32-byte Pool program ID).

Existence-only statement: `pool_program_id` returns `.ok p` for some 32-byte array `p`. -/
def X1PoolProgramIdCompletenessFor (val : Result (Array U8 32#usize)) : Prop :=
  ∃ p : Array U8 32#usize, val = .ok p

def X1PoolProgramIdCompleteness : Prop :=
  X1PoolProgramIdCompletenessFor AspisX1.r1_pool_adapter.pool_program_id

/-- **COMPLETENESS ROW 6 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX1.r1_pool_adapter.registry_program_id`
(`proofs/extracted/relayer-base/verifier/src/AspisX1/FunsExternal.lean:212`).
Source: `programs/r1-cost-probe/src/r1_pool_adapter.rs:94-96`
(private `fn registry_program_id() -> [u8; 32]`, returning the compile-time 32-byte Registry program ID).

Existence-only statement: `registry_program_id` returns `.ok reg` for some 32-byte array `reg`. -/
def X1RegistryProgramIdCompletenessFor (val : Result (Array U8 32#usize)) : Prop :=
  ∃ reg : Array U8 32#usize, val = .ok reg

def X1RegistryProgramIdCompleteness : Prop :=
  X1RegistryProgramIdCompletenessFor AspisX1.r1_pool_adapter.registry_program_id

/-! ## 2. Pool (`AspisX2`) Allocation & Value-Preservation Rows (Rows 7–10; Fixes & Splits V8 Rows 4–5) -/

/-- **COMPLETENESS ROW 7 (fixed & split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.alloc.vec.Vec.into_boxed_slice`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:228`).
Rust std source: `library/alloc/src/vec/mod.rs:1731` (`Vec::into_boxed_slice`).

Bounded existence-only statement covering the exact two call sites in `AspisX2/Funs.lean`:
1. `decode_checkpoint_lanes_box_v1` (`AspisX2/Funs.lean:17622`): `Vec Lane12` with `v.val.length ≤ 8`
   (`8 × 720 B = 5,760 B < 32,768 B` Solana SBF bump heap; fixes `AUDIT-B8` Finding B8-2's
   unbounded `46 × 720 = 33,120 B > 32 KiB` defect).
2. `verify_pair_forest_return_data_v1` (`AspisX2/Funs.lean:24230`): `Vec U8` with `v.val.length ≤ 1024`
   (`1,024 B = MAX_RETURN_DATA < 32,768 B`).

States ONLY existence of `.ok s`; element preservation is separated into `X2VecIntoBoxedSliceValueRow`. -/
def X2VecIntoBoxedSliceCompletenessFor
    (fnLane : alloc.vec.Vec Lane12 → Result (Slice Lane12))
    (fnU8 : alloc.vec.Vec U8 → Result (Slice U8)) : Prop :=
  (∀ (v : alloc.vec.Vec Lane12), v.val.length ≤ 8 → ∃ s : Slice Lane12, fnLane v = .ok s) ∧
  (∀ (v : alloc.vec.Vec U8), v.val.length ≤ 1024 → ∃ s : Slice U8, fnU8 v = .ok s)

def X2VecIntoBoxedSliceCompleteness : Prop :=
  X2VecIntoBoxedSliceCompletenessFor
    (AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)
    (AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)

/-- **COMPLETENESS ROW 8 — Rust std functional preservation (split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.alloc.vec.Vec.into_boxed_slice`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:228`).
Rust std source: `library/alloc/src/vec/mod.rs:1731-1745` (`Vec::into_boxed_slice` returns a boxed slice
with the exact same elements `s.val = v.val` whenever it returns normally without OOM abort).

Implication-only value preservation: makes NO claim that allocation succeeds (if OOM occurs on an
oversized vector, the antecedent `= .ok s` is false). -/
def X2VecIntoBoxedSliceValueRowFor
    (fnLane : alloc.vec.Vec Lane12 → Result (Slice Lane12))
    (fnU8 : alloc.vec.Vec U8 → Result (Slice U8)) : Prop :=
  (∀ (v : alloc.vec.Vec Lane12) (s : Slice Lane12), fnLane v = .ok s → s.val = v.val) ∧
  (∀ (v : alloc.vec.Vec U8) (s : Slice U8), fnU8 v = .ok s → s.val = v.val)

def X2VecIntoBoxedSliceValueRow : Prop :=
  X2VecIntoBoxedSliceValueRowFor
    (AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)
    (AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)

/-- **COMPLETENESS ROW 9 (split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:219`).
Rust std source: `library/alloc/src/boxed/convert.rs:272` (`TryFrom<Box<[T]>> for Box<[T; N]>`).

Bounded existence-only statement for the single call site `decode_checkpoint_lanes_box_v1`
(`AspisX2/Funs.lean:17625`): zero-allocation pointer cast of any length-8 `Box<[Lane12]>` succeeds
with `.ok (.Ok arr)`. Element preservation is separated into `X2BoxArrayTryFromValueRow`. -/
def X2BoxArrayTryFromCompletenessFor
    (fn : Slice Lane12 → Result (core.result.Result (Array Lane12 8#usize) (Slice Lane12))) : Prop :=
  ∀ (s : Slice Lane12), s.val.length = 8 → ∃ arr : Array Lane12 8#usize, fn s = .ok (.Ok arr)

def X2BoxArrayTryFromCompleteness : Prop :=
  X2BoxArrayTryFromCompletenessFor
    (AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize)

/-- **COMPLETENESS ROW 10 — Rust std functional preservation (split 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:219`).
Rust std source: `library/alloc/src/boxed/convert.rs:272-282` (`TryFrom<Box<[T]>> for Box<[T; N]>`
casts the raw pointer `Box::into_raw(boxed_slice) as *mut [T; N]` after checking `boxed_slice.len() == N`,
preserving every element identically).

Implication-only value preservation: whenever `try_from 8#usize s = .ok (.Ok arr)`, `arr.val = s.val`. -/
def X2BoxArrayTryFromValueRowFor
    (fn : Slice Lane12 → Result (core.result.Result (Array Lane12 8#usize) (Slice Lane12))) : Prop :=
  ∀ (s : Slice Lane12) (arr : Array Lane12 8#usize), fn s = .ok (.Ok arr) → arr.val = s.val

def X2BoxArrayTryFromValueRow : Prop :=
  X2BoxArrayTryFromValueRowFor
    (AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize)

/-! ## 3. Pool (`AspisX2`) & Shared (`AspisShared`) SDK, Syscall, Write, and CPI Completeness Rows (Rows 11–28) -/

/-- **COMPLETENESS ROW 11 (adopted 16 Dec 2026, bounded 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.write_account_data_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:544`).
Sources: `programs/aspis-pool/src/account_write.rs:21-28`, `solana-account-info 2.3.0/src/lib.rs:127`
(`try_borrow_mut_data`), Agave `program-runtime/src/serialization.rs`.

Bounded existence statement: on a writable unborrowed account with valid in-bounds slice range and
write length `bs.val.length ≤ 10,240` (covering every Pool write: `208 B` marker, `384 B` master,
`768 B` lane, `8,256 B` root page), `write_account_data_v1` returns `.ok (.Ok ())`. Makes no claim
about the post-state (handled separately by adopted `AccountWriteBoundary.poolWriteData` and `poolFrame12`). -/
def X2WriteAccountDataCompletenessFor
    (fn : AspisX2.solana_account_info.AccountInfo → Usize → Usize → Slice U8 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
    (cellBytes : AspisX2.PoolCellBytes) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo) (lo hi : Usize) (bs : Slice U8),
    acc.is_writable = true →
    lo.val ≤ hi.val →
    hi.val - lo.val = bs.val.length →
    hi.val ≤ (cellBytes acc.data).val.length →
    bs.val.length ≤ 10240 →
    fn acc lo hi bs = .ok (.Ok ())

def X2WriteAccountDataCompleteness (cellBytes : AspisX2.PoolCellBytes) : Prop :=
  X2WriteAccountDataCompletenessFor AspisX2.account_write.write_account_data_v1 cellBytes

/-- **COMPLETENESS ROW 12 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.transfer_lamports_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:551`).
Sources: `programs/aspis-pool/src/account_write.rs:38-62`, `solana-account-info 2.3.0/src/lib.rs:84`
(`try_borrow_mut_lamports`).

Bounded existence statement: on distinct writable accounts with positive amount `0 < amount.val`,
sufficient source lamports `amount.val ≤ (cellLamports fromAcc.lamports).val`, and non-overflowing
destination balance `(cellLamports toAcc.lamports).val + amount.val < 2 ^ 64`, `transfer_lamports_v1`
returns `.ok (.Ok ())`. Makes no claim about the post-state (handled separately by adopted
`AccountWriteBoundary.transferLamportsPoolFnV2`). -/
def X2TransferLamportsCompletenessFor
    (fn : AspisX2.solana_account_info.AccountInfo → AspisX2.solana_account_info.AccountInfo → U64 →
      Result (core.result.Result Unit AspisX2.solana_program_error.ProgramError))
    (cellLamports : PoolCellLamports) : Prop :=
  ∀ (fromAcc toAcc : AspisX2.solana_account_info.AccountInfo) (amount : U64),
    fromAcc.key ≠ toAcc.key →
    fromAcc.is_writable = true →
    toAcc.is_writable = true →
    0 < amount.val →
    amount.val ≤ (cellLamports fromAcc.lamports).val →
    (cellLamports toAcc.lamports).val + amount.val < 2 ^ 64 →
    fn fromAcc toAcc amount = .ok (.Ok ())

def X2TransferLamportsCompleteness (cellLamports : PoolCellLamports) : Prop :=
  X2TransferLamportsCompletenessFor AspisX2.account_write.transfer_lamports_v1 cellLamports

/-- **COMPLETENESS ROW 13 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_account_info.AccountInfo.try_borrow_data`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:275`).
Source: `solana-account-info 2.3.0/src/lib.rs:121-125` (`AccountInfo::try_borrow_data`).

Bounded existence statement: borrowing an unborrowed account whose data length is at most `65,536` bytes
(covering `0 B` vault, `208 B` marker, `384 B` master, `768 B` lane, `8,256 B` root page, and `56,503 B`
proof buffer) succeeds with `.ok (.Ok guard, rel)`. Byte equality with `cellBytes acc.data` is handled
separately by adopted `PoolBorrowCarried`. -/
def X2TryBorrowDataCompletenessFor
    (fn : AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError ×
        (core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit)))
    (cellBytes : AspisX2.PoolCellBytes) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo),
    (cellBytes acc.data).val.length ≤ 65536 →
    ∃ (guard : AspisX2.core.cell.Ref (Slice U8))
      (rel : core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit),
      fn acc = .ok (.Ok guard, rel)

def X2TryBorrowDataCompleteness (cellBytes : AspisX2.PoolCellBytes) : Prop :=
  X2TryBorrowDataCompletenessFor AspisX2.solana_account_info.AccountInfo.try_borrow_data cellBytes

/-- **COMPLETENESS ROW 14 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:99`).
Rust std source: `library/core/src/cell.rs:1631` (`impl Deref for Ref<'_, T>`).

Existence-only statement: dereferencing a live `Ref<'_, [u8]>` borrow guard is infallible and returns
`.ok s`. Byte equality with `cellBytes acc.data` is handled separately by adopted `PoolBorrowCarried`. -/
def X2RefDerefCompletenessFor
    (fn : AspisX2.core.cell.Ref (Slice U8) → Result (Slice U8)) : Prop :=
  ∀ (guard : AspisX2.core.cell.Ref (Slice U8)), ∃ s : Slice U8, fn guard = .ok s

def X2RefDerefCompleteness : Prop :=
  X2RefDerefCompletenessFor AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref

/-- **COMPLETENESS ROW 15 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_account_info.AccountInfo.impl.lamports`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:248`).
Source: `solana-account-info 2.3.0/src/lib.rs:72-74` (`AccountInfo::lamports`).

Existence-only statement: reading the lamport balance of an unborrowed `AccountInfo` returns `.ok lam`.
Value agreement with `cellLamports acc.lamports` is handled separately by adopted `PoolLamportsCarried`. -/
def X2AccountInfoLamportsCompletenessFor
    (fn : AspisX2.solana_account_info.AccountInfo → Result U64) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo), ∃ lam : U64, fn acc = .ok lam

def X2AccountInfoLamportsCompleteness : Prop :=
  X2AccountInfoLamportsCompletenessFor AspisX2.solana_account_info.AccountInfo.impl.lamports

/-- **COMPLETENESS ROW 16 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_rent.Rent.minimum_balance`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:405`).
Source: `solana-rent 2.2.1/src/lib.rs:93-98` (`Rent::minimum_balance`).

Bounded existence statement: computing rent-exempt minimum lamports for account sizes `len.val ≤ 10,240`
(covering all Pool account sizes `0`, `208`, `384`, `768`, `8,256` bytes) returns `.ok lam`. -/
def X2RentMinimumBalanceCompletenessFor
    (fn : AspisX2.solana_rent.Rent → Usize → Result U64) : Prop :=
  ∀ (rent : AspisX2.solana_rent.Rent) (len : Usize), len.val ≤ 10240 → ∃ lam : U64, fn rent len = .ok lam

def X2RentMinimumBalanceCompleteness : Prop :=
  X2RentMinimumBalanceCompletenessFor AspisX2.solana_rent.Rent.minimum_balance

/-- **COMPLETENESS ROW 17 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_rent.Rent.is_exempt`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:413`).
Source: `solana-rent 2.2.1/src/lib.rs:100-103` (`Rent::is_exempt`, called in
`create_pair_forest_nullifier_marker_if_needed_v1` at `AspisX2/Funs.lean:27015,27068`).

Bounded existence statement: checking rent exemption for account sizes `len.val ≤ 10,240` returns `.ok b`. -/
def X2RentIsExemptCompletenessFor
    (fn : AspisX2.solana_rent.Rent → U64 → Usize → Result Bool) : Prop :=
  ∀ (rent : AspisX2.solana_rent.Rent) (lam : U64) (len : Usize),
    len.val ≤ 10240 → ∃ b : Bool, fn rent lam len = .ok b

def X2RentIsExemptCompleteness : Prop :=
  X2RentIsExemptCompletenessFor AspisX2.solana_rent.Rent.is_exempt

/-- **COMPLETENESS ROW 18 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_sdk_ids.native_loader.id`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:435`).
Source: `solana-sdk-ids 2.2.1/src/lib.rs:48` (`native_loader::id()`, returning the compile-time
`NativeLoader1111111111111111111111111111111` pubkey).

Existence-only statement: `native_loader.id` returns `.ok nl`. -/
def X2NativeLoaderIdCompletenessFor (val : Result solana_pubkey.Pubkey) : Prop :=
  ∃ nl : solana_pubkey.Pubkey, val = .ok nl

def X2NativeLoaderIdCompleteness : Prop :=
  X2NativeLoaderIdCompletenessFor AspisX2.solana_sdk_ids.native_loader.id

/-- **COMPLETENESS ROW 19 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_program.program.set_return_data`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:345`).
Sources: `solana-program 2.3.0/src/program.rs:106` (`sol_set_return_data`), Agave
`programs/bpf_loader/src/syscalls/mod.rs` (`SyscallSetReturnData`, `MAX_RETURN_DATA = 1024`).

Bounded existence statement: `set_return_data` succeeds (returns `.ok ()`) on slices up to
`MAX_RETURN_DATA = 1,024` bytes (covering both the empty slice at `processTraceAt7S` entry and the
72-byte terminal result buffer). -/
def X2SetReturnDataCompletenessFor (fn : Slice U8 → Result Unit) : Prop :=
  ∀ (s : Slice U8), s.val.length ≤ 1024 → fn s = .ok ()

def X2SetReturnDataCompleteness : Prop :=
  X2SetReturnDataCompletenessFor AspisX2.solana_program.program.set_return_data

/-- **COMPLETENESS ROW 20 (adopted 16 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:317`).
Source: `solana-instruction 2.3.3/src/lib.rs:290`
(`pub const TRANSACTION_LEVEL_STACK_HEIGHT: usize = 1;`).

Exact compile-time constant statement: evaluates to `.ok 1#usize`. -/
def X2TxLevelStackHeightCompletenessFor (val : Result Usize) : Prop :=
  val = .ok 1#usize

def X2TxLevelStackHeightCompleteness : Prop :=
  X2TxLevelStackHeightCompletenessFor AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT

/-- **COMPLETENESS ROW 21 (fixed & bounded 17 Dec 2026; witness-only, never used in soundness).**

External: `solana_sha256_hasher.hashv`
(`proofs/extracted/shared/AspisShared/FunsExternal.lean:53`).
Sources: `solana-sha256-hasher 2.3.0/src/lib.rs:32` (`hashv`), Agave
`programs/bpf_loader/src/syscalls/mod.rs` (`SyscallHash`, `sol_sha256`, `max_number_of_slices = 20_000`).

Bounded existence statement covering all Pool and Verifier calls (`pool_v1_pair_forest_marker_seed_v1`:
3 slices of `[20, 32, 32]` bytes; `verify_delivery_digest_v1`: 2 slices of `[24, ≤ 1024]` bytes;
`SolanaDigest`: `≤ 8` slices of `≤ 1,024` bytes each): strictly within Agave's `20,000`-slice cap
(fixes `AUDIT-B8` Finding B8-2's unbounded `20,001`-slice defect).
Explicitly does **NOT** assert `SameHashBytes` and does not relate `AspisX1.Hash.to_bytes` to
`AspisX2.Hash.to_bytes`. -/
def SharedSha256HashvCompletenessFor (fn : Slice (Slice U8) → Result solana_hash.Hash) : Prop :=
  ∀ (parts : Slice (Slice U8)),
    parts.val.length ≤ 8 →
    (∀ s ∈ parts.val, s.val.length ≤ 1024) →
    ∃ h : solana_hash.Hash, fn parts = .ok h

def SharedSha256HashvCompleteness : Prop :=
  SharedSha256HashvCompletenessFor solana_sha256_hasher.hashv

/-- **COMPLETENESS ROW 22 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_hash.Hash.to_bytes`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:287`).
Source: `solana-hash 2.3.0/src/lib.rs:148` (`pub const fn to_bytes(self) -> [u8; 32]`).

Existence-only statement: extracting the 32-byte array of a `Hash` succeeds with `.ok bs`.
Explicitly does **NOT** assert `SameHashBytes` (does not equate `AspisX2.Hash.to_bytes` with
`AspisX1.Hash.to_bytes`). -/
def X2HashToBytesCompletenessFor (fn : solana_hash.Hash → Result (Array U8 32#usize)) : Prop :=
  ∀ (h : solana_hash.Hash), ∃ bs : Array U8 32#usize, fn h = .ok bs

def X2HashToBytesCompleteness : Prop :=
  X2HashToBytesCompletenessFor AspisX2.solana_hash.Hash.to_bytes

/-- **COMPLETENESS ROW 23 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.core.str.converts.from_utf8`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:210`).
Rust std source: `library/core/src/str/converts.rs:89` (`core::str::from_utf8`).

Bounded existence statement for the single call site `pool_v1_pair_forest_marker_seed_str_v1`
(`AspisX2/Funs.lean:14428`): any valid ASCII byte slice of length `≤ 32` (`MAX_SEED_LEN`, covering
the 32-byte lowercase hex nullifier marker seed) converts via `from_utf8` to `.ok (.Ok str)`. -/
def X2FromUtf8CompletenessFor
    (fn : Slice U8 → Result (core.result.Result Str AspisX2.core.str.error.Utf8Error)) : Prop :=
  ∀ (s : Slice U8),
    s.val.length ≤ 32 →
    (∀ b ∈ s.val, b.val < 128) →
    ∃ str : Str, fn s = .ok (.Ok str)

def X2FromUtf8Completeness : Prop :=
  X2FromUtf8CompletenessFor AspisX2.core.str.converts.from_utf8

/-- **COMPLETENESS ROW 24 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_pubkey.Pubkey.create_with_seed`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:367`).
Source: `solana-pubkey 2.4.0/src/lib.rs:522-540` (`Pubkey::create_with_seed`, `MAX_SEED_LEN = 32`).

Bounded existence statement for the single call site `pool_v1_pair_forest_nullifier_marker_address`
(`AspisX2/Funs.lean:14504`): for any seed string of length `≤ 32` (`seed.length ≤ 32`), deriving a
seed address returns `.ok (.Ok pk)` (on non-PDA-marker owner program IDs, i.e. Pool program IDs). -/
def X2PubkeyCreateWithSeedCompletenessFor
    (fn : solana_pubkey.Pubkey → Str → solana_pubkey.Pubkey →
      Result (core.result.Result solana_pubkey.Pubkey AspisX2.solana_pubkey.PubkeyError))
    (pool : solana_pubkey.Pubkey) : Prop :=
  ∀ (base : solana_pubkey.Pubkey) (seed : Str),
    seed.length ≤ 32 →
    ∃ pk : solana_pubkey.Pubkey, fn base seed pool = .ok (.Ok pk)

def X2PubkeyCreateWithSeedCompleteness (pool : solana_pubkey.Pubkey) : Prop :=
  X2PubkeyCreateWithSeedCompletenessFor AspisX2.solana_pubkey.Pubkey.create_with_seed pool

/-- **COMPLETENESS ROW 25 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.solana_pubkey.Pubkey.find_program_address`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:377`).
Source: `solana-pubkey 2.4.0/src/lib.rs:800-820` (`Pubkey::find_program_address`, `MAX_SEEDS = 16`,
`MAX_SEED_LEN = 32`).

Bounded existence statement covering all 11 PDA derivations in `AspisX2/Funs.lean` (master, lane,
checkpoint, root history page, native vault, registry, registry entry — each using 2 to 4 seeds of
at most 32 bytes each): returns `.ok (pk, bump)`. -/
def X2PubkeyFindProgramAddressCompletenessFor
    (fn : Slice (Slice U8) → solana_pubkey.Pubkey → Result (solana_pubkey.Pubkey × U8)) : Prop :=
  ∀ (seeds : Slice (Slice U8)) (program_id : solana_pubkey.Pubkey),
    seeds.val.length ≤ 4 →
    (∀ s ∈ seeds.val, s.val.length ≤ 32) →
    ∃ p : solana_pubkey.Pubkey × U8, fn seeds program_id = .ok p

def X2PubkeyFindProgramAddressCompleteness : Prop :=
  X2PubkeyFindProgramAddressCompletenessFor AspisX2.solana_pubkey.Pubkey.find_program_address

/-- **COMPLETENESS ROW 26 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_for_return_data_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:602`).
Sources: `programs/aspis-pool/src/account_write.rs:228-235`, Agave
`programs/bpf_loader/src/syscalls/cpi.rs` (`SyscallInvokeSignedRust`) and
`programs/bpf_loader/src/syscalls/mod.rs` (`SyscallGetReturnData`, `MAX_RETURN_DATA = 1024`).

Bounded CPI completeness statement at one fixed oracle `H0`: for a bounded verifier CPI
(`ix.data.val.length ≤ 1024`, `infos.val.length ≤ 16`; actual call sends a 388-byte terminal request
and 7 accounts) whose owned snapshot passes `Stage2.entry (Stage2.finish (dig H0)) = .ok (.Ok bytes)`,
Agave's `invoke_for_return_data_v1` returns `.ok (.Ok (some (ix.program_id, vec)))` with
`vec.val.length ≤ 1024`. Makes NO claim on rejected proofs (where `Stage2.entry` returns `Err`). -/
def X2InvokeForReturnDataCompletenessFor
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Result (core.result.Result (Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
        AspisX2.solana_program_error.ProgramError))
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (owned : Slice AspisX1.r1_pool_adapter.owned.OwnedAccount)
    (clock : core.result.Result U64 AspisX1.solana_program_error.ProgramError)
    (bytes : ResultBytes),
    ix.data.val.length ≤ 1024 →
    infos.val.length ≤ 16 →
    paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) →
    AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (dig H0))
      ix.program_id owned ix.data.slice clock = .ok (.Ok bytes) →
    ∃ vec : alloc.vec.Vec U8,
      vec.val.length ≤ 1024 ∧
      fn ix infos = .ok (.Ok (some (ix.program_id, vec)))

def X2InvokeForReturnDataCompleteness (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State) : Prop :=
  X2InvokeForReturnDataCompletenessFor AspisX2.account_write.invoke_for_return_data_v1 dc lc H0

/-- **COMPLETENESS ROW 27 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_signed_copy_owner_and_account_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:584`).
Sources: `programs/aspis-pool/src/account_write.rs:168-191`, Agave
`programs/bpf_loader/src/syscalls/cpi.rs` (`SyscallInvokeSignedRust`).

Bounded CPI completeness statement for System Program account creation (master, lanes, root page,
and 208-byte nullifier marker): when `ix.program_id = system`, `ix.data.val.length ≤ 256`,
`infos.val.length ≤ 8`, `seeds.val.length ≤ 2`, `owner_idx.val < infos.val.length`, and
`copy_idx.val < infos.val.length`, the signed CPI returns `.ok (.Ok (owner, copy))`. -/
def X2InvokeSignedCopyOwnerAndAccountCompletenessFor
    (fn : AspisX2.solana_instruction.Instruction → Slice AspisX2.solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × AspisX2.account_write.AccountCopyV1)
        AspisX2.solana_program_error.ProgramError))
    (system : solana_pubkey.Pubkey) : Prop :=
  ∀ (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (owner_idx copy_idx : Usize),
    ix.program_id = system →
    ix.data.val.length ≤ 256 →
    infos.val.length ≤ 8 →
    seeds.val.length ≤ 2 →
    owner_idx.val < infos.val.length →
    copy_idx.val < infos.val.length →
    ∃ (owner : solana_pubkey.Pubkey) (copy : AspisX2.account_write.AccountCopyV1),
      fn ix infos seeds owner_idx copy_idx = .ok (.Ok (owner, copy))

def X2InvokeSignedCopyOwnerAndAccountCompleteness (system : solana_pubkey.Pubkey) : Prop :=
  X2InvokeSignedCopyOwnerAndAccountCompletenessFor
    AspisX2.account_write.invoke_signed_copy_owner_and_account_v1 system

/-- **COMPLETENESS ROW 28 (adopted 17 Dec 2026; witness-only, never used in soundness).**

External: `AspisX2.account_write.invoke_copy_two_v1`
(`proofs/extracted/frozen-pin/pool/src/AspisX2/FunsExternal.lean:567`).
Sources: `programs/aspis-pool/src/account_write.rs:113-143`, Agave
`programs/bpf_loader/src/syscalls/cpi.rs` (`SyscallInvokeSignedRust`).

Bounded CPI completeness statement for System Program native deposit transfers (`AS8D`,
`settle_deposit_transfer_v1`): when `ix.program_id = system`, `ix.data.val.length ≤ 64`,
`infos.val.length ≤ 4`, `first_idx.val < infos.val.length`, and `second_idx.val < infos.val.length`,
`invoke_copy_two_v1` returns `.ok (.Ok (c1, c2))`. -/
def X2InvokeCopyTwoCompletenessFor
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
    ix.data.val.length ≤ 64 →
    infos.val.length ≤ 4 →
    first_idx.val < infos.val.length →
    second_idx.val < infos.val.length →
    ∃ (c1 c2 : AspisX2.account_write.AccountCopyV1),
      fn ix infos first_idx second_idx = .ok (.Ok (c1, c2))

def X2InvokeCopyTwoCompleteness (system : solana_pubkey.Pubkey) : Prop :=
  X2InvokeCopyTwoCompletenessFor AspisX2.account_write.invoke_copy_two_v1 system

/-! ## 4. Witness-Only Bundle (`CompletenessRows20261217`) and Derivations Using Every Row -/

/-- Witness-only bundle of all 28 decomposed bounded completeness & Rust std value-preservation rows
(adopted 16–17 Dec 2026; used ONLY in non-vacuity witnesses, never in `theoremA5`, `theoremB6_*`,
or any soundness lemma). Every single field is consumed by the V9 derivations below. -/
structure CompletenessRows20261217
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : AspisX2.PoolCellBytes) (cellLamports : PoolCellLamports) : Prop where
  x1TryReserve : X1VecTryReserveExactCompleteness
  x1IntoBox : X1VecIntoBoxedSliceCompleteness
  x1IntoBoxVal : X1VecIntoBoxedSliceValueRow
  x1BoxTryFrom : X1BoxArrayTryFromCompleteness
  x1PoolId : X1PoolProgramIdCompleteness
  x1RegistryId : X1RegistryProgramIdCompleteness
  x2IntoBox : X2VecIntoBoxedSliceCompleteness
  x2IntoBoxVal : X2VecIntoBoxedSliceValueRow
  x2BoxTryFrom : X2BoxArrayTryFromCompleteness
  x2BoxTryFromVal : X2BoxArrayTryFromValueRow
  x2WriteData : X2WriteAccountDataCompleteness cellBytes
  x2TransferLamports : X2TransferLamportsCompleteness cellLamports
  x2TryBorrowData : X2TryBorrowDataCompleteness cellBytes
  x2RefDeref : X2RefDerefCompleteness
  x2AccountLamports : X2AccountInfoLamportsCompleteness
  x2RentMinBalance : X2RentMinimumBalanceCompleteness
  x2RentIsExempt : X2RentIsExemptCompleteness
  x2NativeLoaderId : X2NativeLoaderIdCompleteness
  x2SetReturnData : X2SetReturnDataCompleteness
  x2TxStackHeight : X2TxLevelStackHeightCompleteness
  sharedHashv : SharedSha256HashvCompleteness
  x2HashToBytes : X2HashToBytesCompleteness
  x2FromUtf8 : X2FromUtf8Completeness
  x2CreateWithSeed : X2PubkeyCreateWithSeedCompleteness pool
  x2FindPda : X2PubkeyFindProgramAddressCompleteness
  x2InvokeForReturnData : X2InvokeForReturnDataCompleteness dc lc H0
  x2InvokeSignedCopy : X2InvokeSignedCopyOwnerAndAccountCompleteness system
  x2InvokeCopyTwo : X2InvokeCopyTwoCompleteness system

/-- Row 1 derives `AspisBlitzRustAlloc.VerifierSevenAllocsOK` directly. -/
theorem verifierSevenAllocsOK_of_completeness
    (h1 : X1VecTryReserveExactCompleteness) :
    VerifierSevenAllocsOK := h1

/-- Rows 1, 2, 3, and 4 together with adopted `AllocatorABICompilerSourceToELF.tryReserveExact`
derive `AspisBlitzRustClean.ClaimsBoxOK` directly. -/
theorem claimsBoxOK_of_completeness
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (h1 : X1VecTryReserveExactCompleteness)
    (h2 : X1VecIntoBoxedSliceCompleteness)
    (h3 : X1VecIntoBoxedSliceValueRow)
    (h4 : X1BoxArrayTryFromCompleteness) :
    ClaimsBoxOK := by
  let zero29 := Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO
  obtain ⟨vec, hvec, hveclen⟩ := filled_of_try_reserve_exact reserve
    (Array.Insts.CoreMarkerCopy 29#usize AspisX1.aspis_core.field.QM31.Insts.CoreMarkerCopy)
    3#usize zero29 (AspisBlitzRustConvW4.qm31_array_clone 29#usize zero29) h1.2.1
  have hlen3 : vec.val.length = 3 := by simpa using hveclen
  obtain ⟨box, hbox⟩ := h2 vec hlen3
  have hboxVal : box.val = vec.val := h3 vec box hlen3 hbox
  have hboxLen : box.val.length = 3 := by rw [hboxVal, hlen3]
  obtain ⟨seed, hseed⟩ := h4 box hboxLen
  exact ⟨vec, box, seed, hvec, hbox, hseed⟩

/-- Rows 5 and 6 derive `∃ p reg, AspisE2E.ReleaseIds.Binds p reg` directly. -/
theorem binds_of_completeness
    (h5 : X1PoolProgramIdCompleteness)
    (h6 : X1RegistryProgramIdCompleteness) :
    ∃ p reg, Binds p reg := by
  obtain ⟨p, hp⟩ := h5
  obtain ⟨reg, hreg⟩ := h6
  exact ⟨p, reg, hp, hreg⟩

/-- Rows 8 and 10 (the separated implication-only Rust std value-preservation rows) derive
`AspisE2E.CheckpointRoots.BoxArrayFromVec8 Lane12` directly, with zero unbounded allocation claim. -/
theorem boxArrayFromVec8_lane12_of_completeness
    (h8 : X2VecIntoBoxedSliceValueRow)
    (h10 : X2BoxArrayTryFromValueRow) :
    BoxArrayFromVec8 Lane12 := by
  intro v s arr hInto hTry
  exact (h10 s arr hTry).trans (h8.1 v s hInto)

/-- Rows 7 and 9 (existence-only bounded `into_boxed_slice` and `BoxArray.try_from`) witness
that converting an 8-lane vector to `Box<[Lane12; 8]>` succeeds (`5,760 B < 32 KiB`), and
converting a bounded verifier return-data buffer (`≤ 1,024 B`) to `Box<[u8]>` succeeds. -/
theorem x2_boxed_lane8_and_return_ok_of_completeness
    (h7 : X2VecIntoBoxedSliceCompleteness)
    (h8 : X2VecIntoBoxedSliceValueRow)
    (h9 : X2BoxArrayTryFromCompleteness)
    (h10 : X2BoxArrayTryFromValueRow) :
    (∀ v : alloc.vec.Vec Lane12, v.val.length = 8 →
      ∃ (s : Slice Lane12) (arr : Array Lane12 8#usize),
        AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
        AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr) ∧
        arr.val = v.val) ∧
    (∀ v : alloc.vec.Vec U8, v.val.length ≤ 1024 →
      ∃ s : Slice U8,
        AspisX2.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
        s.val = v.val) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨s, hs⟩ := h7.1 v (by omega)
    have hsVal : s.val = v.val := h8.1 v s hs
    obtain ⟨arr, harr⟩ := h9 s (by rw [hsVal, hv])
    exact ⟨s, arr, hs, harr, (h10 s arr harr).trans hsVal⟩
  · obtain ⟨s, hs⟩ := h7.2 v hv
    exact ⟨s, hs, h8.2 v s hs⟩

/-- Row 19 discharges `set_return_data` on the empty slice (at `processTraceAt7S` entry) and on any
72-byte terminal result buffer. -/
theorem setReturnData_empty_and_72_of_completeness
    (h19 : X2SetReturnDataCompleteness) :
    AspisX2.solana_program.program.set_return_data (Array.to_slice (Std.Array.empty U8)) = .ok () ∧
    ∀ (res : Array U8 72#usize),
      AspisX2.solana_program.program.set_return_data (Array.to_slice res) = .ok () := by
  refine ⟨h19 _ (by simp [Array.to_slice]), fun res => h19 _ ?_⟩
  simp [Array.to_slice, res.property]

/-- Row 20 discharges `require_transaction_level_invocation_v1` at transaction-level stack height `1`. -/
theorem txLevelStackHeight_require_ok_of_completeness
    (h20 : X2TxLevelStackHeightCompleteness) :
    AspisX2.processor.require_transaction_level_invocation_v1 1#usize = .ok (.Ok ()) := by
  unfold AspisX2.processor.require_transaction_level_invocation_v1
  rw [h20, bind_ok]
  simp

/-- Rows 13 and 14 paired with adopted `PoolBorrowCarried` discharge `try_borrow_data` + `Ref.deref`
yielding the exact `cellBytes acc.data` slice on any account with `≤ 65,536` bytes. -/
theorem borrow_data_carried_of_completeness
    (cellBytes : AspisX2.PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (h13 : X2TryBorrowDataCompleteness cellBytes)
    (h14 : X2RefDerefCompleteness)
    (acc : AspisX2.solana_account_info.AccountInfo)
    (hLen : (cellBytes acc.data).val.length ≤ 65536) :
    ∃ (guard : AspisX2.core.cell.Ref (Slice U8))
      (rel : core.result.Result (AspisX2.core.cell.Ref (Slice U8)) AspisX2.solana_program_error.ProgramError → Unit),
      AspisX2.solana_account_info.AccountInfo.try_borrow_data acc = .ok (.Ok guard, rel) ∧
      AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok (cellBytes acc.data) := by
  obtain ⟨guard, rel, hB⟩ := h13 acc hLen
  obtain ⟨s, hD⟩ := h14 guard
  have hsEq : s = cellBytes acc.data := hBorrowCarried acc guard rel s hB hD
  subst hsEq
  exact ⟨guard, rel, hB, hD⟩

/-- Row 15 paired with adopted `PoolLamportsCarried` discharges `AccountInfo.impl.lamports acc = .ok (cellLamports acc.lamports)`. -/
theorem account_lamports_carried_of_completeness
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : AspisSequenceInvariants.NativeBounds32.PoolLamportsCarried cellLamports)
    (h15 : X2AccountInfoLamportsCompleteness)
    (acc : AspisX2.solana_account_info.AccountInfo) :
    AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok (cellLamports acc.lamports) := by
  obtain ⟨lam, hL⟩ := h15 acc
  have hEq : lam = cellLamports acc.lamports := hLamportsCarried acc lam hL
  rwa [← hEq]

/-- Rows 16, 17, and 18 discharge `Rent.minimum_balance` (for `0, 208, 384, 768, 8256` bytes),
`Rent.is_exempt`, and `native_loader.id` for Pool genesis and marker creation. -/
theorem rent_and_native_loader_of_completeness
    (h16 : X2RentMinimumBalanceCompleteness)
    (h17 : X2RentIsExemptCompleteness)
    (h18 : X2NativeLoaderIdCompleteness)
    (rent : AspisX2.solana_rent.Rent) :
    (∃ lam0, AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok lam0) ∧
    (∃ lam208, AspisX2.solana_rent.Rent.minimum_balance rent 208#usize = .ok lam208) ∧
    (∀ lam, ∃ b, AspisX2.solana_rent.Rent.is_exempt rent lam 208#usize = .ok b) ∧
    (∃ nl, AspisX2.solana_sdk_ids.native_loader.id = .ok nl) :=
  ⟨h16 rent 0#usize (by decide), h16 rent 208#usize (by decide),
   fun lam => h17 rent lam 208#usize (by decide), h18⟩

/-- Rows 21, 22, 23, and 24 discharge the four opaque externals required by
`nullifier.pool_v1_pair_forest_nullifier_marker_address` (without asserting `SameHashBytes`). -/
theorem marker_derivation_externals_of_completeness
    (pool : solana_pubkey.Pubkey)
    (h21 : SharedSha256HashvCompleteness)
    (h22 : X2HashToBytesCompleteness)
    (h23 : X2FromUtf8Completeness)
    (h24 : X2PubkeyCreateWithSeedCompleteness pool)
    (sPool : Slice U8) (hPoolLen : sPool.val.length = 32)
    (nfEnc : Array U8 32#usize)
    (asciiSeed : Array U8 32#usize) (hAscii : ∀ b ∈ asciiSeed.val, b.val < 128)
    (master : solana_pubkey.Pubkey) :
    let domSlice := Array.to_slice AspisX2.nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN
    let parts := Array.to_slice (Array.make 3#usize [domSlice, sPool, Array.to_slice nfEnc])
    (∃ (h : solana_hash.Hash) (bs : Array U8 32#usize),
      solana_sha256_hasher.hashv parts = .ok h ∧
      AspisX2.solana_hash.Hash.to_bytes h = .ok bs) ∧
    (∃ (str : Str), AspisX2.core.str.converts.from_utf8 (Array.to_slice asciiSeed) = .ok (.Ok str)) ∧
    (∀ (seedStr : Str), seedStr.length ≤ 32 →
      ∃ pk : solana_pubkey.Pubkey, AspisX2.solana_pubkey.Pubkey.create_with_seed master seedStr pool = .ok (.Ok pk)) := by
  intro domSlice parts
  have hPartsLen : parts.val.length ≤ 8 := by simp [parts, Array.to_slice]
  have hEachLen : ∀ s ∈ parts.val, s.val.length ≤ 1024 := by
    intro s hs
    have hMem : s ∈ [domSlice, sPool, Array.to_slice nfEnc] := by
      simpa [parts, Array.to_slice, Array.make_val] using hs
    rcases List.mem_cons.mp hMem with rfl | hMem1
    · have h20 : domSlice.val.length = 20 := by
        simp [domSlice, Array.to_slice, AspisX2.nullifier.POOL_V1_PAIR_FOREST_MARKER_SEED_DOMAIN]
      omega
    · rcases List.mem_cons.mp hMem1 with rfl | hMem2
      · omega
      · rcases List.mem_singleton.mp hMem2 with rfl
        simp [Array.to_slice, nfEnc.property]
  obtain ⟨h, hh⟩ := h21 parts hPartsLen hEachLen
  obtain ⟨bs, hbs⟩ := h22 h
  have hSeedLen : (Array.to_slice asciiSeed).val.length ≤ 32 := by
    simp [Array.to_slice, asciiSeed.property]
  obtain ⟨str, hstr⟩ := h23 (Array.to_slice asciiSeed) hSeedLen (by simpa [Array.to_slice] using hAscii)
  exact ⟨⟨h, bs, hh, hbs⟩, ⟨str, hstr⟩, fun seedStr hLen => h24 master seedStr hLen⟩

/-- Rows 11, 12, 25, 26, 27, and 28 discharge the remaining Pool write, native lamport transfer,
PDA derivation, verifier return-data CPI, System creation CPI, and System deposit-transfer CPI
obligations on bounded valid inputs. -/
theorem pool_ops_and_cpi_of_completeness
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : AspisX2.PoolCellBytes) (cellLamports : PoolCellLamports)
    (hComp : CompletenessRows20261217 dc lc H0 pool system cellBytes cellLamports) :
    X2WriteAccountDataCompleteness cellBytes ∧
    X2TransferLamportsCompleteness cellLamports ∧
    X2PubkeyFindProgramAddressCompleteness ∧
    X2InvokeForReturnDataCompleteness dc lc H0 ∧
    X2InvokeSignedCopyOwnerAndAccountCompleteness system ∧
    X2InvokeCopyTwoCompleteness system :=
  ⟨hComp.x2WriteData, hComp.x2TransferLamports, hComp.x2FindPda,
   hComp.x2InvokeForReturnData, hComp.x2InvokeSignedCopy, hComp.x2InvokeCopyTwo⟩

/-! ## 5. Heap & Syscall Bound Checks (Fixing `AUDIT-B8` Finding B8-2) -/

/-- All seven static allocation sizes of Row 1 sum to `25,015 B < 32,768 B` (32 KiB Solana SBF heap),
and Row 7's bounded sizes (`8 × 720 = 5,760 B` for `Lane12` and `1,024 B` for `U8`) lie strictly
below `32,768 B`, whereas length `46` (`33,120 B > 32,768 B`) is excluded. Row 21's `hashv` bound
(`8` slices, `≤ 1,024 B` each, total `≤ 8,192 B`) lies strictly below Agave's `20,000`-slice cap. -/
theorem completeness_bounds_within_solana_caps :
    14759 * 1 + 3 * (29 * 16) + 22 * (6 * 16) + 22 * (4 * 16) + 22 * 16 + 416 * 8 + 26 * (4 * 16) = 25015 ∧
    25015 < 32768 ∧
    8 * 720 = 5760 ∧
    5760 < 32768 ∧
    46 * 720 > 32768 ∧
    1024 < 32768 ∧
    8 < 20000 ∧
    20001 > 8 := by
  omega

/-! ## 6. Individual Consistency (Model Existence) and Refutability for Every Row -/

private theorem fail_ne_ok_cr {α : Type} {e : Error} {x : α} (h : Result.fail e = .ok x) : False := by
  have he := congrArg Result.match h
  simp at he

private def dummyCopy (pk0 : solana_pubkey.Pubkey) : AspisX2.account_write.AccountCopyV1 :=
  { copied_owner := pk0
    copied_lamports := 0#u64
    copied_data := alloc.vec.Vec.new U8 }

private def dummyStr : Str :=
  toStr ""

private theorem empty_vec_val_len {T : Type} :
    (alloc.vec.Vec.new T).val.length = 0 := by
  simp [alloc.vec.Vec.new, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]

private theorem empty_slice_val_eq {T : Type} :
    (Slice.from ([] : List T) (by simp)).val = [] :=
  Slice.from_val [] _

private theorem vec_of_len_exists {T : Type} (x : T) (n : Nat) (hn : n ≤ 2 ^ 32 - 1) :
    ∃ v : alloc.vec.Vec T, v.val.length = n := by
  let v : alloc.vec.Vec T :=
    alloc.vec.Vec.from (List.replicate n x) (by rw [List.length_replicate]; scalar_tac)
  exact ⟨v, by simp [v, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]⟩

private theorem slice_of_len_exists {T : Type} (x : T) (n : Nat) (hn : n ≤ 2 ^ 32 - 1) :
    ∃ s : Slice T, s.val.length = n := by
  let s : Slice T :=
    Slice.from (List.replicate n x) (by rw [List.length_replicate]; scalar_tac)
  exact ⟨s, by rw [Slice.from_val, List.length_replicate]⟩

/-- **Row 1 consistency & refutability**. -/
theorem row1_x1TryReserve_consistent_and_refutable :
    (∃ fn, X1VecTryReserveExactCompletenessFor fn) ∧
    (∃ fn, ¬ X1VecTryReserveExactCompletenessFor fn) := by
  refine ⟨⟨fun v _ => .ok (.Ok (), v), ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩,
    ⟨fun _ _ => .fail .panic, fun h => by obtain ⟨_, h1⟩ := h.1; exact fail_ne_ok_cr h1⟩⟩

/-- **Rows 2 & 3 consistency & refutability** (jointly for existence + value preservation). -/
theorem rows2_3_x1IntoBox_consistent_and_refutable :
    (∃ fn, X1VecIntoBoxedSliceCompletenessFor fn ∧ X1VecIntoBoxedSliceValueRowFor fn) ∧
    (∃ fn, ¬ X1VecIntoBoxedSliceCompletenessFor fn) ∧
    (∃ fn, ¬ X1VecIntoBoxedSliceValueRowFor fn) := by
  let zero29 := Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO
  obtain ⟨v3, hv3⟩ := vec_of_len_exists zero29 3 (by omega)
  refine ⟨⟨fun v => .ok v.deref, fun v _ => ⟨v.deref, rfl⟩, fun v b _ h => by
      have hb := Result.ok_injective h; subst hb; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]⟩,
    ⟨fun _ => .fail .panic, fun h => by obtain ⟨_, hb⟩ := h v3 hv3; exact fail_ne_ok_cr hb⟩,
    ⟨fun _ => .ok (Array.to_slice (Std.Array.empty _)), fun h => by
      have hEq := h v3 _ hv3 rfl
      have hLen := congrArg List.length hEq
      simp [hv3] at hLen⟩⟩

/-- **Row 4 consistency & refutability**. -/
theorem row4_x1BoxTryFrom_consistent_and_refutable :
    (∃ fn, X1BoxArrayTryFromCompletenessFor fn) ∧
    (∃ fn, ¬ X1BoxArrayTryFromCompletenessFor fn) := by
  let zero29 := Array.repeat 29#usize AspisX1.aspis_core.field.QM31.ZERO
  obtain ⟨s3, hs3⟩ := slice_of_len_exists zero29 3 (by omega)
  let model : Slice (Array AspisX1.aspis_core.field.QM31 29#usize) →
      Result (core.result.Result (Array (Array AspisX1.aspis_core.field.QM31 29#usize) 3#usize)
        (Slice (Array AspisX1.aspis_core.field.QM31 29#usize))) :=
    fun b => if h : b.val.length = (3#usize).val then .ok (.Ok (Array.make 3#usize b.val h)) else .ok (.Err b)
  refine ⟨⟨model, fun b hb => by
      have hb' : b.val.length = (3#usize).val := by simpa using hb
      exact ⟨Array.make 3#usize b.val hb', by dsimp only [model]; rw [dite_eq_left hb']⟩⟩,
    ⟨fun b => .ok (.Err b), fun h => by obtain ⟨_, hs⟩ := h s3 hs3; cases Result.ok_injective hs⟩⟩

/-- **Rows 5 & 6 consistency & refutability**. -/
theorem rows5_6_x1ProgramIds_consistent_and_refutable :
    (∃ v, X1PoolProgramIdCompletenessFor v) ∧ (∃ v, ¬ X1PoolProgramIdCompletenessFor v) ∧
    (∃ v, X1RegistryProgramIdCompletenessFor v) ∧ (∃ v, ¬ X1RegistryProgramIdCompletenessFor v) :=
  ⟨⟨.ok (Array.repeat 32#usize 0#u8), ⟨_, rfl⟩⟩, ⟨.fail .panic, fun ⟨_, h⟩ => fail_ne_ok_cr h⟩,
   ⟨.ok (Array.repeat 32#usize 0#u8), ⟨_, rfl⟩⟩, ⟨.fail .panic, fun ⟨_, h⟩ => fail_ne_ok_cr h⟩⟩

/-- **Rows 7 & 8 consistency & refutability** (jointly for bounded existence + implication-only value preservation).
Also confirms an OOM-on-length-46 model satisfies BOTH Rows 7 and 8 simultaneously! -/
theorem rows7_8_x2IntoBox_consistent_and_refutable (lane0 : Lane12) :
    (∃ fnL fnU,
      X2VecIntoBoxedSliceCompletenessFor fnL fnU ∧
      X2VecIntoBoxedSliceValueRowFor fnL fnU ∧
      (∀ v : alloc.vec.Vec Lane12, v.val.length = 46 → fnL v = .fail .panic)) ∧
    (∃ fnL fnU, ¬ X2VecIntoBoxedSliceCompletenessFor fnL fnU) ∧
    (∃ fnL fnU, ¬ X2VecIntoBoxedSliceValueRowFor fnL fnU) := by
  let modelL : alloc.vec.Vec Lane12 → Result (Slice Lane12) :=
    fun v => if v.val.length ≤ 8 then .ok v.deref else .fail .panic
  let modelU : alloc.vec.Vec U8 → Result (Slice U8) :=
    fun v => if v.val.length ≤ 1024 then .ok v.deref else .fail .panic
  obtain ⟨v8, hv8⟩ := vec_of_len_exists lane0 8 (by omega)
  refine ⟨⟨modelL, modelU,
    ⟨fun v hv => ⟨v.deref, by dsimp only [modelL]; rw [ite_eq_left hv]⟩,
     fun v hv => ⟨v.deref, by dsimp only [modelU]; rw [ite_eq_left hv]⟩⟩,
    ⟨fun v s hs => by
        dsimp only [modelL] at hs
        by_cases hv : v.val.length ≤ 8
        · rw [ite_eq_left hv] at hs; have := Result.ok_injective hs; subst this; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
        · rw [ite_eq_right hv] at hs; exact False.elim (fail_ne_ok_cr hs),
     fun v s hs => by
        dsimp only [modelU] at hs
        by_cases hv : v.val.length ≤ 1024
        · rw [ite_eq_left hv] at hs; have := Result.ok_injective hs; subst this; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
        · rw [ite_eq_right hv] at hs; exact False.elim (fail_ne_ok_cr hs)⟩,
    fun v hv => by dsimp only [modelL]; rw [ite_eq_right (by omega)]⟩,
    ⟨fun _ => .fail .panic, fun _ => .fail .panic, fun h => by
      obtain ⟨_, hs⟩ := h.1 v8 (by omega); exact fail_ne_ok_cr hs⟩,
    ⟨fun _ => .ok (Array.to_slice (Std.Array.empty _)), fun v => .ok v.deref, fun h => by
      have hEq := h.1 v8 _ rfl
      have hLen := congrArg List.length hEq
      simp [hv8] at hLen⟩⟩

/-- **Rows 9 & 10 consistency & refutability**. -/
theorem rows9_10_x2BoxTryFrom_consistent_and_refutable (lane0 : Lane12) :
    (∃ fn, X2BoxArrayTryFromCompletenessFor fn ∧ X2BoxArrayTryFromValueRowFor fn) ∧
    (∃ fn, ¬ X2BoxArrayTryFromCompletenessFor fn) ∧
    (∃ fn, ¬ X2BoxArrayTryFromValueRowFor fn) := by
  let model : Slice Lane12 → Result (core.result.Result (Array Lane12 8#usize) (Slice Lane12)) :=
    fun s => if h : s.val.length = (8#usize).val then .ok (.Ok (Array.make 8#usize s.val h)) else .ok (.Err s)
  obtain ⟨s8, hs8⟩ := slice_of_len_exists lane0 8 (by omega)
  refine ⟨⟨model,
    fun s hs => by
      have hs' : s.val.length = (8#usize).val := by simpa using hs
      exact ⟨Array.make 8#usize s.val hs', by dsimp only [model]; rw [dite_eq_left hs']⟩,
    fun s arr h => by
      dsimp only [model] at h
      by_cases hs : s.val.length = (8#usize).val
      · rw [dite_eq_left hs] at h
        have harr := core.result.Result.Ok.inj (Result.ok_injective h)
        rw [← harr, Array.make_val]
      · rw [dite_eq_right hs] at h; cases Result.ok_injective h⟩,
    ⟨fun s => .ok (.Err s), fun h => by obtain ⟨_, harr⟩ := h s8 hs8; cases Result.ok_injective harr⟩,
    ⟨fun _ => .ok (.Ok (Array.repeat 8#usize lane0)), fun h => by
      have hEq := h (Array.to_slice (Std.Array.empty _)) (Array.repeat 8#usize lane0) rfl
      have hLen := congrArg List.length hEq
      simp at hLen⟩⟩

/-- **Row 11 (`write_account_data_v1`) consistency & refutability**. -/
theorem row11_writeData_consistent_and_refutable (cellBytes : AspisX2.PoolCellBytes)
    (accWr : AspisX2.solana_account_info.AccountInfo) (hWr : accWr.is_writable = true) :
    (∃ fn, X2WriteAccountDataCompletenessFor fn cellBytes) ∧
    (∃ fn, ¬ X2WriteAccountDataCompletenessFor fn cellBytes) := by
  refine ⟨⟨fun _ _ _ _ => .ok (.Ok ()), fun _ _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => .ok (.Err .AccountBorrowFailed), fun h => by
      have h0 := h accWr 0#usize 0#usize (Array.to_slice (Std.Array.empty U8))
        hWr (Nat.le_refl _) (by simp) (Nat.zero_le _) (by simp)
      cases Result.ok_injective h0⟩⟩

/-- **Row 12 (`transfer_lamports_v1`) consistency & refutability**. -/
theorem row12_transferLamports_consistent_and_refutable (cellLamports : PoolCellLamports)
    (a1 a2 : AspisX2.solana_account_info.AccountInfo)
    (hNe : a1.key ≠ a2.key) (hW1 : a1.is_writable = true) (hW2 : a2.is_writable = true)
    (hL1 : 1 ≤ (cellLamports a1.lamports).val) (hL2 : (cellLamports a2.lamports).val + 1 < 2 ^ 64) :
    (∃ fn, X2TransferLamportsCompletenessFor fn cellLamports) ∧
    (∃ fn, ¬ X2TransferLamportsCompletenessFor fn cellLamports) := by
  refine ⟨⟨fun _ _ _ => .ok (.Ok ()), fun _ _ _ _ _ _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => .ok (.Err .InvalidAccountData), fun h => by
      have h0 := h a1 a2 1#u64 hNe hW1 hW2 (by decide) hL1 hL2
      cases Result.ok_injective h0⟩⟩

/-- **Rows 13 & 14 (`try_borrow_data` & `Ref.deref`) consistency & refutability**. -/
theorem rows13_14_borrow_deref_consistent_and_refutable (cellBytes : AspisX2.PoolCellBytes)
    (acc : AspisX2.solana_account_info.AccountInfo) (ref0 : AspisX2.core.cell.Ref (Slice U8))
    (hLen : (cellBytes acc.data).val.length ≤ 65536) :
    (∃ fn, X2TryBorrowDataCompletenessFor fn cellBytes) ∧
    (∃ fn, ¬ X2TryBorrowDataCompletenessFor fn cellBytes) ∧
    (∃ fn, X2RefDerefCompletenessFor fn) ∧
    (∃ fn, ¬ X2RefDerefCompletenessFor fn) := by
  refine ⟨⟨fun _ => .ok (.Ok ref0, fun _ => ()), fun _ _ => ⟨ref0, fun _ => (), rfl⟩⟩,
    ⟨fun _ => .ok (.Err .AccountBorrowFailed, fun _ => ()), fun h => by
      obtain ⟨_, _, hB⟩ := h acc hLen
      cases congrArg Prod.fst (Result.ok_injective hB)⟩,
    ⟨fun _ => .ok (Array.to_slice (Std.Array.empty U8)), fun _ => ⟨_, rfl⟩⟩,
    ⟨fun _ => .fail .panic, fun h => by obtain ⟨_, hD⟩ := h ref0; exact fail_ne_ok_cr hD⟩⟩

/-- **Rows 15–20 (`AccountInfo.impl.lamports`, `Rent.minimum_balance`, `Rent.is_exempt`,
`native_loader.id`, `set_return_data`, `TRANSACTION_LEVEL_STACK_HEIGHT`) consistency & refutability**. -/
theorem rows15_to_20_sdk_consistent_and_refutable
    (acc0 : AspisX2.solana_account_info.AccountInfo)
    (rent0 : AspisX2.solana_rent.Rent)
    (pk0 : solana_pubkey.Pubkey) :
    ((∃ fn, X2AccountInfoLamportsCompletenessFor fn) ∧ (∃ fn, ¬ X2AccountInfoLamportsCompletenessFor fn)) ∧
    ((∃ fn, X2RentMinimumBalanceCompletenessFor fn) ∧ (∃ fn, ¬ X2RentMinimumBalanceCompletenessFor fn)) ∧
    ((∃ fn, X2RentIsExemptCompletenessFor fn) ∧ (∃ fn, ¬ X2RentIsExemptCompletenessFor fn)) ∧
    ((∃ v, X2NativeLoaderIdCompletenessFor v) ∧ (∃ v, ¬ X2NativeLoaderIdCompletenessFor v)) ∧
    ((∃ fn, X2SetReturnDataCompletenessFor fn) ∧ (∃ fn, ¬ X2SetReturnDataCompletenessFor fn)) ∧
    ((∃ v, X2TxLevelStackHeightCompletenessFor v) ∧ (∃ v, ¬ X2TxLevelStackHeightCompletenessFor v)) := by
  refine ⟨
    ⟨⟨fun _ => .ok 0#u64, fun _ => ⟨0#u64, rfl⟩⟩,
     ⟨fun _ => .fail .panic, fun h => by obtain ⟨_, hx⟩ := h acc0; exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ _ => .ok 890880#u64, fun _ _ _ => ⟨890880#u64, rfl⟩⟩,
     ⟨fun _ _ => .fail .panic, fun h => by obtain ⟨_, hx⟩ := h rent0 0#usize (by decide); exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ _ _ => .ok true, fun _ _ _ _ => ⟨true, rfl⟩⟩,
     ⟨fun _ _ _ => .fail .panic, fun h => by obtain ⟨_, hx⟩ := h rent0 0#u64 0#usize (by decide); exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨.ok pk0, ⟨pk0, rfl⟩⟩,
     ⟨.fail .panic, fun ⟨_, hx⟩ => fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ => .ok (), fun _ _ => rfl⟩,
     ⟨fun _ => .fail .panic, fun h => by
      have hx := h (Array.to_slice (Std.Array.empty U8)) (by simp)
      exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨.ok 1#usize, rfl⟩,
     ⟨.ok 0#usize, fun h => by cases Result.ok_injective h⟩⟩⟩

/-- **Rows 21–25 (`hashv` bounded, `Hash.to_bytes`, `from_utf8` bounded, `create_with_seed` bounded,
`find_program_address` bounded) consistency & refutability**.
Also confirms an Agave-cap model rejecting `20,001` slices satisfies Row 21! -/
theorem rows21_to_25_hash_pda_consistent_and_refutable
    (pool pk0 : solana_pubkey.Pubkey) (h0 : solana_hash.Hash) :
    ((∃ fn, SharedSha256HashvCompletenessFor fn ∧
        (∀ parts : Slice (Slice U8), parts.val.length = 20001 → fn parts = .fail .panic)) ∧
      (∃ fn, ¬ SharedSha256HashvCompletenessFor fn)) ∧
    ((∃ fn, X2HashToBytesCompletenessFor fn) ∧ (∃ fn, ¬ X2HashToBytesCompletenessFor fn)) ∧
    ((∃ fn, X2FromUtf8CompletenessFor fn) ∧ (∃ fn, ¬ X2FromUtf8CompletenessFor fn)) ∧
    ((∃ fn, X2PubkeyCreateWithSeedCompletenessFor fn pool) ∧
      (∃ fn, ¬ X2PubkeyCreateWithSeedCompletenessFor fn pool)) ∧
    ((∃ fn, X2PubkeyFindProgramAddressCompletenessFor fn) ∧
      (∃ fn, ¬ X2PubkeyFindProgramAddressCompletenessFor fn)) := by
  let hashvModel : Slice (Slice U8) → Result solana_hash.Hash :=
    fun parts => if parts.val.length ≤ 20000 then .ok h0 else .fail .panic
  let emptySliceSlices : Slice (Slice U8) := Slice.from [] (by simp)
  let emptySliceU8 : Slice U8 := Slice.from [] (by simp)
  have hEmptyStrLen : dummyStr.length ≤ 32 := by
    have : dummyStr.val = [] := by
      simp [dummyStr, toStr, Slice.from_val]
    change dummyStr.val.length ≤ 32
    rw [this]; decide
  refine ⟨
    ⟨⟨hashvModel,
      fun parts hLen _ => ⟨h0, by dsimp only [hashvModel]; rw [ite_eq_left (by omega)]⟩,
      fun parts h20k => by dsimp only [hashvModel]; rw [ite_eq_right (by omega)]⟩,
     ⟨fun _ => .fail .panic, fun h => by
      obtain ⟨_, hx⟩ := h emptySliceSlices
        (by rw [empty_slice_val_eq]; decide) (by rw [empty_slice_val_eq]; simp)
      exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ => .ok (Array.repeat 32#usize 0#u8), fun _ => ⟨_, rfl⟩⟩,
     ⟨fun _ => .fail .panic, fun h => by obtain ⟨_, hx⟩ := h h0; exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ => .ok (.Ok dummyStr), fun _ _ _ => ⟨dummyStr, rfl⟩⟩,
     ⟨fun _ => .fail .panic, fun h => by
      obtain ⟨_, hx⟩ := h emptySliceU8
        (by rw [empty_slice_val_eq]; decide) (by rw [empty_slice_val_eq]; simp)
      exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ _ _ => .ok (.Ok pk0), fun _ _ _ => ⟨pk0, rfl⟩⟩,
     ⟨fun _ _ _ => .fail .panic, fun h => by
      obtain ⟨_, hx⟩ := h pk0 dummyStr hEmptyStrLen; exact fail_ne_ok_cr hx⟩⟩,
    ⟨⟨fun _ _ => .ok (pk0, 255#u8), fun _ _ _ _ => ⟨(pk0, 255#u8), rfl⟩⟩,
     ⟨fun _ _ => .fail .panic, fun h => by
      obtain ⟨_, hx⟩ := h emptySliceSlices pk0
        (by rw [empty_slice_val_eq]; decide) (by rw [empty_slice_val_eq]; simp)
      exact fail_ne_ok_cr hx⟩⟩⟩

/-- **Rows 26–28 (`invoke_for_return_data_v1`, `invoke_signed_copy_owner_and_account_v1`,
`invoke_copy_two_v1`) consistency & refutability**. -/
theorem rows26_to_28_cpi_consistent_and_refutable
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (system : solana_pubkey.Pubkey)
    (acc0 : AspisX2.solana_account_info.AccountInfo) :
    (∃ fn, X2InvokeForReturnDataCompletenessFor fn dc lc H0) ∧
    ((∃ fn, X2InvokeSignedCopyOwnerAndAccountCompletenessFor fn system) ∧
      (∃ fn, ¬ X2InvokeSignedCopyOwnerAndAccountCompletenessFor fn system)) ∧
    ((∃ fn, X2InvokeCopyTwoCompletenessFor fn system) ∧
      (∃ fn, ¬ X2InvokeCopyTwoCompletenessFor fn system)) := by
  let emptyIx : AspisX2.solana_instruction.Instruction :=
    { program_id := system, accounts := alloc.vec.Vec.new _, data := alloc.vec.Vec.new U8 }
  let oneInfo : Slice AspisX2.solana_account_info.AccountInfo :=
    Array.to_slice (Array.make 1#usize [acc0] rfl)
  let zeroSeeds : Slice (Slice (Slice U8)) := Array.to_slice (Std.Array.empty _)
  refine ⟨
    ⟨fun ix _ => .ok (.Ok (some (ix.program_id, alloc.vec.Vec.new U8))),
     fun ix _ _ _ _ _ _ _ _ => ⟨alloc.vec.Vec.new U8, by rw [empty_vec_val_len]; decide, rfl⟩⟩,
    ⟨⟨fun _ _ _ _ _ => .ok (.Ok (system, dummyCopy system)),
      fun _ _ _ _ _ _ _ _ _ _ _ => ⟨system, dummyCopy system, rfl⟩⟩,
     ⟨fun _ _ _ _ _ => .ok (.Err .InvalidInstructionData), fun h => by
      obtain ⟨_, _, hx⟩ := h emptyIx oneInfo zeroSeeds 0#usize 0#usize rfl
        (by dsimp only [emptyIx]; rw [empty_vec_val_len]; decide)
        (by simp [oneInfo, Array.to_slice])
        (by simp [zeroSeeds])
        (by simp [oneInfo, Array.to_slice])
        (by simp [oneInfo, Array.to_slice])
      cases Result.ok_injective hx⟩⟩,
    ⟨⟨fun _ _ _ _ => .ok (.Ok (dummyCopy system, dummyCopy system)),
      fun _ _ _ _ _ _ _ _ _ => ⟨dummyCopy system, dummyCopy system, rfl⟩⟩,
     ⟨fun _ _ _ _ => .ok (.Err .InvalidInstructionData), fun h => by
      obtain ⟨_, _, hx⟩ := h emptyIx oneInfo 0#usize 0#usize rfl
        (by dsimp only [emptyIx]; rw [empty_vec_val_len]; decide)
        (by simp [oneInfo, Array.to_slice])
        (by simp [oneInfo, Array.to_slice])
        (by simp [oneInfo, Array.to_slice])
      cases Result.ok_injective hx⟩⟩⟩

/-- **Joint consistency of ALL 28 completeness and value-preservation rows simultaneously**:
exhibits a single coherent tuple of model functions satisfying every row in `CompletenessRows20261217`
at once, proving the row set cannot be contradictory (and simultaneously respects Solana's 32 KiB
heap OOM on `Vec Lane12` length 46 and Agave's `20,000`-slice `hashv` cap). -/
theorem completeness_rows_20261217_jointly_consistent
    (dc : DataCells) (lc : LamportCells) (H0 : Bytes → State)
    (pool system : solana_pubkey.Pubkey)
    (cellBytes : AspisX2.PoolCellBytes) (cellLamports : PoolCellLamports)
    (lane0 : Lane12) (h0 : solana_hash.Hash)
    (acc0 : AspisX2.solana_account_info.AccountInfo)
    (ref0 : AspisX2.core.cell.Ref (Slice U8))
    (rent0 : AspisX2.solana_rent.Rent) :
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
            AspisX2.solana_program_error.ProgramError)),
      X1VecTryReserveExactCompletenessFor tryRes ∧
      X1VecIntoBoxedSliceCompletenessFor x1Into ∧
      X1VecIntoBoxedSliceValueRowFor x1Into ∧
      X1BoxArrayTryFromCompletenessFor x1Try ∧
      X1PoolProgramIdCompletenessFor poolIdFn ∧
      X1RegistryProgramIdCompletenessFor regIdFn ∧
      X2VecIntoBoxedSliceCompletenessFor x2IntoL x2IntoU ∧
      X2VecIntoBoxedSliceValueRowFor x2IntoL x2IntoU ∧
      X2BoxArrayTryFromCompletenessFor x2Try ∧
      X2BoxArrayTryFromValueRowFor x2Try ∧
      X2WriteAccountDataCompletenessFor writeFn cellBytes ∧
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
      X2HashToBytesCompletenessFor hashBytesFn ∧
      X2FromUtf8CompletenessFor utf8Fn ∧
      X2PubkeyCreateWithSeedCompletenessFor cwsFn pool ∧
      X2PubkeyFindProgramAddressCompletenessFor pdaFn ∧
      X2InvokeForReturnDataCompletenessFor invRetFn dc lc H0 ∧
      X2InvokeSignedCopyOwnerAndAccountCompletenessFor invSignFn system ∧
      X2InvokeCopyTwoCompletenessFor invTwoFn system := by
  obtain ⟨tryRes, h1⟩ := row1_x1TryReserve_consistent_and_refutable.1
  obtain ⟨x1Into, h2, h3⟩ := rows2_3_x1IntoBox_consistent_and_refutable.1
  obtain ⟨x1Try, h4⟩ := row4_x1BoxTryFrom_consistent_and_refutable.1
  obtain ⟨poolIdFn, h5⟩ := rows5_6_x1ProgramIds_consistent_and_refutable.1
  obtain ⟨regIdFn, h6⟩ := rows5_6_x1ProgramIds_consistent_and_refutable.2.2.1
  obtain ⟨x2IntoL, x2IntoU, h7, h8, _⟩ := (rows7_8_x2IntoBox_consistent_and_refutable lane0).1
  obtain ⟨x2Try, h9, h10⟩ := (rows9_10_x2BoxTryFrom_consistent_and_refutable lane0).1
  obtain ⟨⟨lamFn, h15⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).1
  obtain ⟨⟨rentMinFn, h16⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.1
  obtain ⟨⟨rentExFn, h17⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.1
  obtain ⟨⟨natLoaderVal, h18⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.1
  obtain ⟨⟨setRetFn, h19⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.2.1
  obtain ⟨⟨txHeightVal, h20⟩, _⟩ := (rows15_to_20_sdk_consistent_and_refutable acc0 rent0 pool).2.2.2.2.2
  obtain ⟨⟨hashvFn, h21, _⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).1
  obtain ⟨⟨hashBytesFn, h22⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.1
  obtain ⟨⟨utf8Fn, h23⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.2.1
  obtain ⟨⟨cwsFn, h24⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.2.2.1
  obtain ⟨⟨pdaFn, h25⟩, _⟩ := (rows21_to_25_hash_pda_consistent_and_refutable pool pool h0).2.2.2.2
  obtain ⟨invRetFn, h26⟩ := (rows26_to_28_cpi_consistent_and_refutable dc lc H0 system acc0).1
  obtain ⟨⟨invSignFn, h27⟩, _⟩ := (rows26_to_28_cpi_consistent_and_refutable dc lc H0 system acc0).2.1
  obtain ⟨⟨invTwoFn, h28⟩, _⟩ := (rows26_to_28_cpi_consistent_and_refutable dc lc H0 system acc0).2.2
  exact ⟨tryRes, x1Into, x1Try, poolIdFn, regIdFn, x2IntoL, x2IntoU, x2Try,
    fun _ _ _ _ => .ok (.Ok ()),
    fun _ _ _ => .ok (.Ok ()),
    fun _ => .ok (.Ok ref0, fun _ => ()),
    fun _ => .ok (Array.to_slice (Std.Array.empty U8)),
    lamFn, rentMinFn, rentExFn, natLoaderVal, setRetFn, txHeightVal,
    hashvFn, hashBytesFn, utf8Fn, cwsFn, pdaFn, invRetFn, invSignFn, invTwoFn,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ => ⟨ref0, fun _ => (), rfl⟩,
    fun _ => ⟨_, rfl⟩,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩

#print axioms verifierSevenAllocsOK_of_completeness
#print axioms claimsBoxOK_of_completeness
#print axioms binds_of_completeness
#print axioms boxArrayFromVec8_lane12_of_completeness
#print axioms x2_boxed_lane8_and_return_ok_of_completeness
#print axioms setReturnData_empty_and_72_of_completeness
#print axioms txLevelStackHeight_require_ok_of_completeness
#print axioms borrow_data_carried_of_completeness
#print axioms account_lamports_carried_of_completeness
#print axioms rent_and_native_loader_of_completeness
#print axioms marker_derivation_externals_of_completeness
#print axioms pool_ops_and_cpi_of_completeness
#print axioms completeness_bounds_within_solana_caps
#print axioms row1_x1TryReserve_consistent_and_refutable
#print axioms rows2_3_x1IntoBox_consistent_and_refutable
#print axioms row4_x1BoxTryFrom_consistent_and_refutable
#print axioms rows5_6_x1ProgramIds_consistent_and_refutable
#print axioms rows7_8_x2IntoBox_consistent_and_refutable
#print axioms rows9_10_x2BoxTryFrom_consistent_and_refutable
#print axioms row11_writeData_consistent_and_refutable
#print axioms row12_transferLamports_consistent_and_refutable
#print axioms rows13_14_borrow_deref_consistent_and_refutable
#print axioms rows15_to_20_sdk_consistent_and_refutable
#print axioms rows21_to_25_hash_pda_consistent_and_refutable
#print axioms rows26_to_28_cpi_consistent_and_refutable
#print axioms completeness_rows_20261217_jointly_consistent

end AspisE2E.CompletenessRows
