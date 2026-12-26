import AspisV2Pool.Funs
import AspisV2Pool.JointAliases
import funds.DoubleSpend

/-!
# Runtime Rows for Aspis V2-PIN-2 (`AspisV2Pool`, `Funs.lean` `19acebaa...`)

Separates Solana runtime, SDK, Rust standard-library, and trusted-toolchain boundary rows
into two explicit groups:

1. **`AdoptedV1Rows24`**: strictly rows the owner adopted for V1, as recorded in
   `origin/main:docs/end-to-end/SOUND-LEDGER.md` and `origin/main:docs/end-to-end/AUDIT-FINAL-2.md`
   (4 / 10 / 12 Nov, 18 Nov, 19 Nov, 8 Dec, 9 Dec, 13 / 14 Dec, and 19 Dec 2026), retargeted to
   the pinned `V2-PIN-2` `AspisV2Pool` types (`AspisV2Pool/Types.lean` `03cdf99d...`,
   `AspisV2Pool/Funs.lean` `19acebaa...`).
2. **`ProposedV2Rows24`**: any additional SDK/stdlib preservation row not listed as
   adopted in V1 `SOUND-LEDGER.md`. Every row in `ProposedV2Rows24` is explicitly marked
   **PROPOSED ONLY (NOT ADOPTED)** and carries proved satisfiability and refutability
   witnesses over its parametric form.

Zero `sorry`, zero `native_decide`, zero new Lean `axiom` declarations.
-/

set_option autoImplicit false

namespace V2.Funds2.RuntimeRows24

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool

/-! ## 1. Physical Solana Account State and Cell Models on Pinned `AspisV2Pool` Types -/

/-- Physical account state mapping each Solana public key to its owner, lamports, and
byte payload (`AspisV2Pool.account_write.AccountCopyV1`). Matches V1
`AspisX2.PhysicalAccountState`. -/
abbrev PhysicalAccountState24 :=
  solana_pubkey.Pubkey → account_write.AccountCopyV1

/-- Carrier model mapping an `AccountInfo`'s `RefCell (Slice U8)` handle to its byte slice.
Matches V1 `PoolCellBytes`. -/
abbrev PoolCellBytes24 :=
  alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8

/-- Carrier model mapping an `AccountInfo`'s `RefCell U64` handle to its lamport count.
Matches V1 `PoolCellLamports`. -/
abbrev PoolCellLamports24 :=
  alloc.rc.Rc (core.cell.RefCell U64) → U64

/-- Carrier model mapping a borrowed `Ref (Slice U8)` to its dereferenced byte slice.
Matches V1 `refBytes`. -/
abbrev PoolRefBytes24 :=
  core.cell.Ref (Slice U8) → Slice U8

/-- Helper: an `AccountInfo` snapshot agrees with physical state `s` at `ai.key`. -/
def AccountMatchesState24 (cellBytes : PoolCellBytes24) (cellLamports : PoolCellLamports24)
    (s : PhysicalAccountState24) (ai : solana_account_info.AccountInfo) : Prop :=
  ai.owner = (s ai.key).copied_owner ∧
  cellLamports ai.lamports = (s ai.key).copied_lamports ∧
  (cellBytes ai.data).val = (s ai.key).copied_data.val

/-- Helper: every account in a slice agrees with physical state `s` at its key. -/
def AccountsMatchState24 (cellBytes : PoolCellBytes24) (cellLamports : PoolCellLamports24)
    (s : PhysicalAccountState24) (accounts : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ i (hi : i < accounts.val.length),
    AccountMatchesState24 cellBytes cellLamports s (accounts.val[i]'hi)

/-- Helper: byte-slice splice at `[off, off + bytes.length)` into an existing byte list `old`. -/
def spliceBytes (old : List U8) (off : Nat) (bytes : List U8) : List U8 :=
  old.take off ++ bytes ++ old.drop (off + bytes.length)

theorem spliceBytes_length {old bytes : List U8} {off : Nat}
    (hFit : off + bytes.length ≤ old.length) :
    (spliceBytes old off bytes).length = old.length := by
  simp only [spliceBytes, List.length_append, List.length_take, List.length_drop]
  omega

theorem spliceBytes_getElem_within {old bytes : List U8} {off j : Nat}
    (hFit : off + bytes.length ≤ old.length) (hj : j < bytes.length) :
    (spliceBytes old off bytes)[off + j]'(by rw [spliceBytes_length hFit]; omega) =
      bytes[j]'hj := by
  have hTakeLen : (old.take off).length = off := by
    rw [List.length_take]; omega
  have hLeftLen : (old.take off ++ bytes).length = off + bytes.length := by
    rw [List.length_append, hTakeLen]
  simp only [spliceBytes]
  rw [List.getElem_append_left (by omega)]
  rw [List.getElem_append_right (by omega)]
  simp only [hTakeLen, Nat.add_sub_cancel_left]

/-! ## 2. V1 Owner-Adopted SDK, Runtime, and Toolchain Rows (`SOUND-LEDGER.md`) -/

/-- **ADOPTED BY OWNER (4 / 10 / 12 Nov 2026 class-level delegation, no separate per-text
owner-decision record; V1 `AspisContracts.SdkTypeModels.poolPubkeyEq`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:105`)**: `Pubkey::eq` decides Lean equality on `solana_pubkey.Pubkey`. -/
def PoolPubkeyEqRow : Prop :=
  ∀ a b : solana_pubkey.Pubkey,
    ∃ r : Bool,
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok r ∧
      (r = true ↔ a = b)

/-- **ADOPTED BY OWNER 19 Nov 2026 per-text (V1 `AspisContracts.SdkTypeModels.poolPubkeyBytes` /
`bytesRow` totality, `origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`,
`AUDIT-FINAL-2.md:246`, `E2EAssembly.lean:106`)**:
`Pubkey::to_bytes` and `Pubkey::new_from_array` form a lossless 32-byte bijection. -/
def PoolPubkeyBytesRow : Prop :=
  (∀ k : solana_pubkey.Pubkey, ∃ bs : Array U8 32#usize,
    solana_pubkey.Pubkey.to_bytes k = .ok bs ∧
    solana_pubkey.Pubkey.new_from_array bs = .ok k) ∧
  (∀ bs : Array U8 32#usize, ∃ k : solana_pubkey.Pubkey,
    solana_pubkey.Pubkey.new_from_array bs = .ok k ∧
    solana_pubkey.Pubkey.to_bytes k = .ok bs)

/-- **ADOPTED BY OWNER (4 / 10 / 12 Nov 2026 class-level delegation, no separate per-text
owner-decision record; V1 `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:133`)**: `AccountInfo::try_borrow_data` and `Ref::deref` return the slice
carried by `cellBytes`, and `AccountInfo::data_len` returns its length. -/
def PoolBorrowCarried24 (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24) : Prop :=
  (∀ (a : solana_account_info.AccountInfo) (r : core.cell.Ref (Slice U8)) (back),
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok r, back) →
    refBytes r = cellBytes a.data) ∧
  (∀ (r : core.cell.Ref (Slice U8)) (s : Slice U8),
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref r = .ok s →
    s = refBytes r) ∧
  (∀ (a : solana_account_info.AccountInfo) (n : Usize),
    solana_account_info.AccountInfo.data_len a = .ok n →
    n.val = (cellBytes a.data).val.length)

/-- **ADOPTED BY OWNER 9 Dec 2026 per-text (V1 `PoolLamportsCarried` / `hLamportsCarried`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:134`)**:
`AccountInfo::lamports` returns the `U64` carried by `cellLamports`. -/
def PoolLamportsCarried24 (cellLamports : PoolCellLamports24) : Prop :=
  ∀ (a : solana_account_info.AccountInfo) (l : U64),
    solana_account_info.AccountInfo.impl.lamports a = .ok l →
    l = cellLamports a.lamports

/-- **ADOPTED BY OWNER 13 Dec 2026 (V1 `E2EAdopted20261213.DataIsEmptyLink`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:53,200`)**: `AccountInfo::data_is_empty` agrees with
`(cellBytes a.data).val.length = 0`. -/
def DataIsEmptyLinkRow24 (cellBytes : PoolCellBytes24) : Prop :=
  ∀ (a : solana_account_info.AccountInfo) (b : Bool),
    solana_account_info.AccountInfo.data_is_empty a = .ok b →
    (b = true ↔ (cellBytes a.data).val.length = 0)

/-- **ADOPTED BY OWNER (4 / 10 / 12 Nov 2026 class-level delegation, no separate per-text
owner-decision record; V1 `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:107`)**: `AccountInfo::clone` returns an identical `AccountInfo`. -/
def PoolAccountInfoCloneRow24 : Prop :=
  ∀ (a a' : solana_account_info.AccountInfo) (back),
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a = .ok (a', back) →
    a' = a

/-- **ADOPTED BY OWNER (4 / 10 / 12 Nov 2026 class-level delegations, no separate per-text
owner-decision record; V1 `AspisContracts.AccountWriteBoundary.poolWriteData` and `poolFrame12`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:128-129`)**: a succeeding `account_write.write_account_data_v1 ai start stop bytes`
overwrites exactly `[start, stop)` of `ai.key`'s data with `bytes.val`, preserving `ai.key`'s
owner, lamports, data length, and every other account in physical state. -/
def WriteAccountDataEffect24
    (sPre sPost : PhysicalAccountState24)
    (ai : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) : Prop :=
  start.val ≤ stop.val ∧
  stop.val ≤ (sPre ai.key).copied_data.val.length ∧
  stop.val - start.val = bytes.val.length ∧
  (sPost ai.key).copied_owner = (sPre ai.key).copied_owner ∧
  (sPost ai.key).copied_lamports = (sPre ai.key).copied_lamports ∧
  (sPost ai.key).copied_data.val =
    spliceBytes (sPre ai.key).copied_data.val start.val bytes.val ∧
  (∀ k, k ≠ ai.key → sPost k = sPre k)

/-- **ADOPTED BY OWNER (4 / 10 / 12 Nov 2026 class-level delegation, no separate per-text
owner-decision record; V1 `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2706,2855`, `AUDIT-FINAL-2.md:246`,
`E2EAssembly.lean:130-131`)**: a succeeding `account_write.transfer_lamports_v1 src dst amt`
transfers `amt` lamports from `src.key` to `dst.key` (requiring `src.key ≠ dst.key`,
`amt ≤ src.lamports`, no overflow on `dst.lamports`), preserving all owners, all data bytes,
and every other account in physical state. -/
def TransferLamportsEffect24
    (sPre sPost : PhysicalAccountState24)
    (src dst : solana_account_info.AccountInfo) (amt : U64) : Prop :=
  src.key ≠ dst.key ∧
  amt.val ≤ (sPre src.key).copied_lamports.val ∧
  (sPost src.key).copied_owner = (sPre src.key).copied_owner ∧
  (sPost src.key).copied_data = (sPre src.key).copied_data ∧
  (sPost src.key).copied_lamports.val + amt.val = (sPre src.key).copied_lamports.val ∧
  (sPost dst.key).copied_owner = (sPre dst.key).copied_owner ∧
  (sPost dst.key).copied_data = (sPre dst.key).copied_data ∧
  (sPost dst.key).copied_lamports.val = (sPre dst.key).copied_lamports.val + amt.val ∧
  (∀ k, k ≠ src.key → k ≠ dst.key → sPost k = sPre k)

/-- **ADOPTED BY OWNER (ledger discrepancy: 13 Dec 2026 at
`origin/main:docs/end-to-end/SOUND-LEDGER.md:34,206,782` versus 14 Dec 2026 at
`SOUND-LEDGER.md:2711,2858` and `AUDIT-FINAL-2.md:250`;
V1 `E2EHarvestProposedRuntimeRows.PreprocessFeePayerOwnerRow`)**: Agave transaction preprocessing (`before → entry`) modifies
lamports only on accounts owned by `system_program::id()`, and leaves every account's owner
and data unchanged. -/
def PreprocessFeePayerOwnerRow24 (system : solana_pubkey.Pubkey)
    (sBefore sEntry : PhysicalAccountState24) : Prop :=
  (∀ k, (sEntry k).copied_owner = (sBefore k).copied_owner) ∧
  (∀ k, (sEntry k).copied_data = (sBefore k).copied_data) ∧
  (∀ k, (sEntry k).copied_lamports ≠ (sBefore k).copied_lamports →
    (sBefore k).copied_owner = system)

/-- **ADOPTED BY OWNER 8 Dec 2026 per-text (V1 `AtomPoolOwnerWrite`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2710,2857`, `AUDIT-FINAL-2.md:249`)**:
any non-Pool instruction (whether top-level or CPI targeting a program `prog ≠ pool`) cannot
change the owner of a Pool-owned account, cannot modify the data bytes of a Pool-owned account,
and cannot decrease the lamports of a Pool-owned account. (System credits to a Pool-owned account
are permitted and monotonically increase lamports.) -/
def AtomPoolOwnerWriteRow24 (pool : solana_pubkey.Pubkey)
    (sPre sPost : PhysicalAccountState24) : Prop :=
  ∀ k, (sPre k).copied_owner = pool →
    (sPost k).copied_owner = pool ∧
    (sPost k).copied_data = (sPre k).copied_data ∧
    (sPre k).copied_lamports.val ≤ (sPost k).copied_lamports.val

/-- **ADOPTED BY OWNER 18 Nov 2026 per-text (V1 `FailedTransactionRow43`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2710,2857`, `AUDIT-FINAL-2.md:249`)**:
an uncommitted (failed/rolled-back) transaction leaves every non-System-owned account
completely unchanged (`owner`, `data`, and `lamports`), and only deducts fees from a
System-owned fee payer. -/
def FailedTransactionRollbackRow24 (system : solana_pubkey.Pubkey)
    (sPre sPost : PhysicalAccountState24) : Prop :=
  (∀ k, (sPost k).copied_owner = (sPre k).copied_owner) ∧
  (∀ k, (sPost k).copied_data = (sPre k).copied_data) ∧
  (∀ k, (sPost k).copied_lamports ≠ (sPre k).copied_lamports →
    (sPre k).copied_owner = system)

/-- **ADOPTED BY OWNER 9 Dec 2026 per-text (V1 `ClusterRentMinAt`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2710,2857`, `AUDIT-FINAL-2.md:249`)**:
the cluster `Rent` sysvar satisfies `minimum_balance 0 = .ok r0` and `is_exempt l sz = .ok true`
implies `minimum_balance sz ≤ l`. -/
def ClusterRentMinRow24 (rent : solana_rent.Rent) (rentMin0 : Nat) : Prop :=
  0 < rentMin0 ∧
  (∀ r0, solana_rent.Rent.minimum_balance rent 0#usize = .ok r0 →
    Nat.max r0.val 1 = rentMin0) ∧
  (∀ (l : U64) (sz : Usize) (b : Bool),
    solana_rent.Rent.is_exempt rent l sz = .ok b →
    b = true →
    ∀ rsz, solana_rent.Rent.minimum_balance rent sz = .ok rsz → rsz.val ≤ l.val)

/-- **ADOPTED BY OWNER (ledger discrepancy: 13 Dec 2026 at
`origin/main:docs/end-to-end/SOUND-LEDGER.md:34,207,785` versus 14 Dec 2026 at
`SOUND-LEDGER.md:2711,2858` and `AUDIT-FINAL-2.md:250`;
V1 `SignedCopyCpiReadbackRow32`)**: when `invoke_signed_copy_v1` returns `copy : AccountCopyV1` for account index `idx`,
`copy` equals the post-CPI physical state at `(accounts[idx]).key`. -/
def SignedCopyCpiReadbackRow24
    (sPost : PhysicalAccountState24)
    (targetKey : solana_pubkey.Pubkey)
    (copy : account_write.AccountCopyV1) : Prop :=
  copy = sPost targetKey

/-- **ADOPTED BY OWNER 19 Dec 2026 per-text (V1
`E2EAdoptedRows20261219.SignedCopyOwnerAndAccountReadbackRow32`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2712,2859`, `AUDIT-FINAL-2.md:251`)**: when `invoke_signed_copy_owner_and_account_v1` returns `(owner, copy)`
for `(ownerIdx, targetIdx)`, `owner` equals `(sPost ownerKey).copied_owner` and `copy` equals
`sPost targetKey`. -/
def SignedCopyOwnerAndAccountReadbackRow24
    (sPost : PhysicalAccountState24)
    (ownerKey targetKey : solana_pubkey.Pubkey)
    (retOwner : solana_pubkey.Pubkey)
    (copy : account_write.AccountCopyV1) : Prop :=
  retOwner = (sPost ownerKey).copied_owner ∧ copy = sPost targetKey

/-- **ADOPTED BY OWNER 19 Dec 2026 per-text (V1
`E2EAdoptedRows20261219.StdBoxArrayFromVec8Preserve`,
`origin/main:docs/end-to-end/SOUND-LEDGER.md:2708,2856`, `AUDIT-FINAL-2.md:247`)**: narrow Rust stdlib value-preservation row for `Vec::into_boxed_slice`
followed by `<Box<[T; 8]> as TryFrom<Box<[T]>>>::try_from`. -/
def StdBoxArrayFromVec8Preserve24 (T : Type) : Prop :=
  ∀ (v : alloc.vec.Vec T) (s : Slice T) (arr : Array T 8#usize),
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s →
    BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s = .ok (.Ok arr) →
    arr.val = v.val

/-- Bundle of V1 owner-adopted SDK and structural deployment identities for `AspisV2Pool`.
Every field corresponds directly to an owner-adopted row in V1 `docs/end-to-end/SOUND-LEDGER.md`
(retargeted to `AspisV2Pool` types). Bundling is organisational only; zero new assumptions are
added. -/
structure AdoptedV1SdkRows24 (pool system : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes24) (refBytes : PoolRefBytes24)
    (cellLamports : PoolCellLamports24) : Prop where
  systemId : solana_sdk_ids.system_program.id = .ok system
  hPoolNeSys : pool ≠ system
  pubkeyEq : PoolPubkeyEqRow
  pubkeyBytes : PoolPubkeyBytesRow
  borrowCarried : PoolBorrowCarried24 cellBytes refBytes
  lamportsCarried : PoolLamportsCarried24 cellLamports
  dataIsEmpty : DataIsEmptyLinkRow24 cellBytes
  accountClone : PoolAccountInfoCloneRow24

/-! ## 3. Proposed-Only V2 Rows (`PROPOSED ONLY — NEVER ADOPTED`)

Any SDK or stdlib row not explicitly adopted by the owner in V1 `docs/end-to-end/SOUND-LEDGER.md`
is placed here and labelled **PROPOSED ONLY (NOT ADOPTED)**. Notice that our core nullifier-marker
uniqueness, V2-PIN-1 bump-exploit impossibility, and native-SOL vault custody theorems do NOT
require any row from this section; it is used only where exact error-code classification
(distinguishing `NullifierAlreadyConsumed` from `InvalidNullifierMarkerAccount`) inspects
`Slice.Insts.CoreCmpPartialEqArray.eq`. -/

/-- Parametric form of `ProposedSliceArrayEq8Row` for satisfiability and refutability checks. -/
def ProposedSliceArrayEq8Param
    (eqFn : Slice U8 → Array U8 8#usize → Result Bool) : Prop :=
  ∀ (s : Slice U8) (a : Array U8 8#usize),
    eqFn s a = .ok (decide (s.val = a.val))

/-- **PROPOSED ONLY (NOT ADOPTED)**: Rust `core::array::equality` comparison between `&[u8]`
and `[u8; 8]` decides list equality of the underlying bytes. Needed only to refine a marker
rejection specifically to `NullifierAlreadyConsumed` (not needed to prove rejection itself). -/
def ProposedSliceArrayEq8Row : Prop :=
  ProposedSliceArrayEq8Param (Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8)

theorem proposedSliceArrayEq8Param_sat :
    ∃ eqFn, ProposedSliceArrayEq8Param eqFn :=
  ⟨fun s a => .ok (decide (s.val = a.val)), fun _ _ => rfl⟩

theorem proposedSliceArrayEq8Param_refutable :
    ∃ eqFn, ¬ ProposedSliceArrayEq8Param eqFn := by
  refine ⟨fun _ _ => .ok false, ?_⟩
  intro h
  let a : Array U8 8#usize := Array.repeat 8#usize 0#u8
  let s : Slice U8 := Array.to_slice a
  have h1 := h s a
  simp [s, Array.to_slice] at h1

/-! ## 4. General Helper Lemmas on `Aeneas.Std.Result` and `PoolPubkeyEqRow` -/

theorem pubkey_eq_of_eq (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a = b) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true := by
  obtain ⟨r, hr, hiff⟩ := hEq a b
  have ht : r = true := hiff.mpr h
  simpa [ht] using hr

theorem pubkey_eq_of_ne (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a ≠ b) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false := by
  obtain ⟨r, hr, hiff⟩ := hEq a b
  cases r with
  | false => exact hr
  | true => exact False.elim (h (hiff.mp rfl))

theorem pubkey_eq_true_iff (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok true ↔ a = b := by
  obtain ⟨r, hr, hiff⟩ := hEq a b
  rw [hr]
  constructor
  · intro h; exact hiff.mp (by simpa using h)
  · intro h; rw [hiff.mpr h]

theorem pubkey_eq_false_iff (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) :
    solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false ↔ a ≠ b := by
  obtain ⟨r, hr, hiff⟩ := hEq a b
  rw [hr]
  constructor
  · intro h heq
    have hf : r = false := by simpa using h
    have ht : r = true := hiff.mpr heq
    rw [hf] at ht; cases ht
  · intro hne
    cases r with
    | false => rfl
    | true => exact False.elim (hne (hiff.mp rfl))

theorem pubkey_ne_of_eq (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a = b) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [pubkey_eq_of_eq hEq a b h]

theorem pubkey_ne_of_ne (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a ≠ b) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok true := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp [pubkey_eq_of_ne hEq a b h]

theorem pubkey_ne_false_iff (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    rw [pubkey_ne_of_ne hEq a b hne] at h
    simp at h
  · exact pubkey_ne_of_eq hEq a b

theorem pubkey_shared_ne_of_eq (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a = b) :
    core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok false :=
  pubkey_ne_of_eq hEq a b h

theorem pubkey_shared_ne_of_ne (hEq : PoolPubkeyEqRow) (a b : solana_pubkey.Pubkey) (h : a ≠ b) :
    core.cmp.impls.PartialEqShared.ne solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b =
      .ok true :=
  pubkey_ne_of_ne hEq a b h

/-- Monadic bind inversion for Aeneas `Aeneas.Std.bind` (used in `AspisV2Pool/Funs.lean`). -/
theorem std_bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (b : β) :
    Aeneas.Std.bind x f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  constructor
  · intro h
    cases hx : x.match with
    | ok a =>
      have hx' : x = .ok a := Result.match.isOk.mp hx
      exact ⟨a, hx', by rw [hx', bind_ok] at h; exact h⟩
    | vis e k =>
      have hx' : x = .vis e k := Result.match.isVis.mp hx
      rw [hx', bind_vis] at h
      simp at h
    | div =>
      have hx' : x = .div := Result.match.isDiv.mp hx
      rw [hx', bind_div] at h
      simp at h
  · rintro ⟨a, hx, hf⟩
    rw [hx, bind_ok, hf]

/-- Monadic bind inversion for Lean typeclass `Bind.bind` on Aeneas `Result`. -/
theorem result_bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (b : β) :
    (do let a ← x; f a) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b :=
  std_bind_eq_ok_iff x f b

theorem usize_add_eq_ok (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = Result.ok z := by
  have hmax : x.val + y.val ≤ Usize.max := by scalar_tac
  have hspec := Usize.add_spec (x := x) (y := y) hmax
  cases hx : (x + y : Result Usize).match with
  | ok w =>
    have hw : (x + y : Result Usize) = Result.ok w := Result.match.isOk.mp hx
    rw [hw, WP.spec_ok] at hspec
    have hEq : w = z := UScalar.eq_of_val_eq (by omega)
    rwa [hEq] at hw
  | vis e k =>
    have hw : (x + y : Result Usize) = Result.vis e k := Result.match.isVis.mp hx
    rw [hw] at hspec
    simp at hspec
  | div =>
    have hw : (x + y : Result Usize) = Result.div := Result.match.isDiv.mp hx
    rw [hw] at hspec
    simp at hspec

theorem pair_let {α β γ : Type _} (a : α) (b : β) (f : α → β → γ) :
    (let (x, y) := (a, b); f x y) = f a b := rfl

theorem result_lift_eq_ok {α : Type} (a : α) :
    (lift a : Result α) = .ok a := rfl

theorem try_branch_ok {α ε : Type} (a : α) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok a : core.result.Result α ε) =
      .ok (core.ops.control_flow.ControlFlow.Continue a) := rfl

theorem try_branch_err {α ε : Type} (e : ε) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result α ε) =
      .ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

theorem from_residual_err_ne_ok {α ε₁ ε₂ : Type}
    (inst : core.convert.From ε₂ ε₁) (e : ε₁) (x : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α inst
      (core.result.Result.Err e : core.result.Result Never ε₁) ≠
      .ok (core.result.Result.Ok x) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  rw [result_bind_eq_ok_iff] at h
  obtain ⟨_, _, hEq⟩ := h
  simp at hEq

#print axioms spliceBytes_length
#print axioms spliceBytes_getElem_within
#print axioms proposedSliceArrayEq8Param_sat
#print axioms proposedSliceArrayEq8Param_refutable
#print axioms pubkey_ne_false_iff
#print axioms result_bind_eq_ok_iff
#print axioms from_residual_err_ne_ok

end V2.Funds2.RuntimeRows24
