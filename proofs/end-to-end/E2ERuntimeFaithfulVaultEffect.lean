import PoolInvocationEnv7
import PoolNativeLamportBounds32
import AspisVaultEveryWrite6
import AspisVaultPoolFold12
import AspisMarkerFullFold33
import contracts.EntryData
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import E2ENativeExhaustedJoin
import E2EForeignPoolCpis
import AspisPoolHashPageDecode3

/-!
# M-F1-9 Round 4: Deriving R4 (`RuntimePoolVaultEffect`) from Adopted `RuntimeFaithfulPool33`

Replaces the Round 3 runtime hypothesis R4 (`RuntimePoolVaultEffectWith`,
`E2ENativeExhaustedJoin.lean:740`) with **THEOREMS** derived from the owner-adopted row
`AspisContracts.RuntimeFaithfulPool33` (`PoolInvocationEnv7.lean:441`, adopted 9 Dec 2026
with conditions, discharged by `processTraceAt7_logged_writes_and_transfers_ok` at `:2012`)
together with companion already-adopted SDK / CPI / write / lamport rows.

## Field-by-field derivation status for R4 (`RuntimePoolVaultEffectWith`)

Given a successful top-level Pool invocation `root : Execution21` (`root.RootSuccess`) at
syscall environment `env : InvocationSyscalls7` (specialized to `frozenSyscalls7` where
`processAt7 frozenSyscalls7 = processor.process_instruction` by `rfl`), obeying
`AspisContracts.RuntimeFaithfulPool33 env program_id accounts data u s v w lamportPost root`:

1. **`hRow` (`AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost`)**: already-adopted
   V2 row (`NativeSolRuntimeBoundaryV2.lean:86`), companion to `RuntimeFaithfulPool33`.
2. **`hWithdrawSync`**: **PROVED AS A THEOREM** from `RuntimeFaithfulPool33` + adopted rows
   (`faithful33_withdraw_sync`). Zero extra assumptions.
3. **`hTransferFeeSync`**: **PROVED AS A THEOREM** from `RuntimeFaithfulPool33` + adopted rows
   (`faithful33_transfer_fee_sync`). Zero extra assumptions.
4. **`hWithdrawFeeSync`**: **PROVED AS A THEOREM** from `RuntimeFaithfulPool33` + adopted rows
   (`faithful33_withdraw_fee_sync`). Moreover, the Finding 3.3 alias-overflow guard
   `destAcc.key = payAcc.key → ...` is **VACUOUSLY DISCHARGED** (`False.elim`) by
   `unique_accounts_disjoint` (since `destAcc` is at `token_start + 1` and `payAcc` at
   `token_start + 2`).
5. **`hDisjointPreserves`**:
   - **Non-debiting preservation** (`NativeVaultShape` preserved AND
     `(root.pre vaultKey).copied_lamports.val ≤ (root.post vaultKey).copied_lamports.val`)
     is **PROVED AS A THEOREM** for **ALL 8** `PoolVaultDisjointCall` cases from
     `RuntimeFaithfulPool33` + adopted `PoolCpiOwnerWriteRow` (`CandidateRuntimePoolOwnerWrite`,
     adopted 8 Dec 2026) + adopted `AccountWriteBoundary.poolFrame12` + adopted
     `transferLamportsPoolFnV2` + `SystemBuilders12` + `EntryOwner8` + `EntryData` +
     `PoolBorrowCarried` (`faithful33_disjoint_nondebiting`).
   - Exact equality `root.post vaultKey = root.pre vaultKey` is additionally **PROVED** for
     `terminalNativeNoFeePrivate` and `terminalOtherNativeVault` (`faithful33_disjoint_terminal_exact`).
6. **`hDepositSync`**:
   - `(root.pre vaultKey).copied_lamports = plan1.vault_before` follows from `hBeforeSync`
     (adopted `EntryLamports` + `PoolLamportsCarried`).
   - **WITHOUT** any unsigned copy-two readback row, `RuntimeFaithfulPool33` + adopted
     `PoolCpiOwnerWriteRow` + `poolFrame12` STILL proves `NativeVaultShape` preservation and
     `(root.pre vaultKey).copied_lamports.val ≤ (root.post vaultKey).copied_lamports.val`
     (`faithful33_deposit_nondebiting_without_readback`, zero debit!).
   - To recover exact `root.post vaultKey = vault_after` (crediting `+ inputs.amount` into
     `sumDeposited`), one explicit read-back fact does NOT follow from `RuntimeFaithfulPool33`
     or existing `contracts/` files: `UnsignedCopyTwoVaultReadback` (the unsigned 2-account
     counterpart of adopted `RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt`,
     `contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean:11`, realizing the R2F
     read-back clause of `RuntimeCpi`). Given `UnsignedCopyTwoVaultReadback`, `hDepositSync`
     is **PROVED AS A THEOREM** (`faithful33_deposit_sync`).
7. **`hBeforeSync`**: does NOT follow from `RuntimeFaithfulPool33` alone (which constrains
   `root.post`, not `AccountInfo.impl.lamports`); **PROVED** in 2 lines from adopted
   `AspisContracts.EntryLamports` (`contracts/EntryLamports.lean:11`) + `PoolLamportsCarried`
   (`PoolNativeLamportBounds32.lean:30`, ADOPTED ROW, owner, 9 Dec 2026; not a standalone file in `contracts/`).
8. **`hRentEq`**: does NOT follow from `RuntimeFaithfulPool33`; explicit cluster Rent sysvar
   lower-bound assumption (`Rent::minimum_balance rent 0 ≥ rentMin`, `ClusterRentMinAt`: ADOPTED ROW, owner, 9 Dec 2026).

Zero `sorry`, zero new axioms, zero `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.FaithfulVaultEffect

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment
open AspisRefine.NativeSol
open AspisRefine.Pool
open AspisRefine.Pool.Logged28
open AspisRefine.Pool.Combined30
open AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Primitive3
open AspisRefine.State.Log5
open AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisSequenceInvariants.NativeBounds32
open AspisE2E.Exhaustiveness
open AspisE2E.ForeignPoolCpis

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private abbrev bind_ok_inv := @AspisRefine.Pool.bind_ok_inv

private theorem proj_trace30_ok {R A : Type}
    {t : Trace R A} {m : Result A} {l0 l1 : List (Entry R)} {a : A}
    (hSim : Projects Prod.fst (t l0) m) (hTr : t l0 = .ok (a, l1)) :
    m = .ok a := by
  unfold Projects at hSim
  rw [hTr] at hSim
  simpa only [bind_ok] using hSim.symm

private theorem bind_plain30_inv {R α β : Type}
    (m : Result α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind (plain m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  have h1 := Result.ok_injective heq
  have ha : a' = a := congrArg Prod.fst h1
  have hs : s = s' := congrArg Prod.snd h1
  subst ha; subst hs
  exact ⟨a', hm', hf⟩

private theorem bind_plain32_inv {R α β : Type}
    (m : Result α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind (plain32 m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  have h1 := Result.ok_injective heq
  have ha : a' = a := congrArg Prod.fst h1
  have hs : s = s' := congrArg Prod.snd h1
  subst ha; subst hs
  exact ⟨a', hm', hf⟩

private theorem usize_wrapping_add_small (x y : Usize) (h : x.val + y.val < 2 ^ 32) :
    (Std.Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.numBits, Usize.numBits]
    rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
  omega

private theorem bind_trace30_inv {R α β : Type}
    (t : Trace R α) (f : α → Trace R β)
    (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem bind_trace32_inv {R α β : Type}
    (t : Trace32 R α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain32_ok_inv {R α : Type} (m : Result α) (s s' : List (Entry32 R)) (a : α)
    (h : plain32 m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain32 at h
  obtain ⟨a', hm, heq⟩ := bind_ok_inv _ _ _ h
  have h1 := Result.ok_injective heq
  have ha : a' = a := congrArg Prod.fst h1
  have hs : s = s' := congrArg Prod.snd h1
  subst ha; subst hs
  exact ⟨hm, rfl⟩

/-! ## 1. Adopted Companion Rows, Missing Residual Rows, and Helpers -/

/-- **ADOPTED Solana runtime ownership rule** (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec
~21:04 UTC; identical to `PoolDoubleSpendPreserve58.PoolCpiOwnerWriteRow`):
for any CPI `ix` with `ix.program_id ≠ pool` and any key `k` with `(before k).copied_owner = pool`,
data and owner are unchanged and lamports do not decrease (a non-owner may only credit). -/
def PoolCpiOwnerWriteRow (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) : Prop :=
  ∀ ix before key, (before key).copied_owner = pool → ix.program_id ≠ pool →
    (∀ infos,
      (u ix infos before key).copied_data = (before key).copied_data ∧
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (u ix infos before key).copied_lamports.val) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_data = (before key).copied_data ∧
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (s ix infos seeds before key).copied_lamports.val) ∧
    (∀ infos,
      (v ix infos before key).copied_data = (before key).copied_data ∧
      (v ix infos before key).copied_owner = (before key).copied_owner ∧
      (before key).copied_lamports.val ≤ (v ix infos before key).copied_lamports.val)

/-- **ADOPTED ROW (owner, 9 Dec 2026)** for `hDepositSync` (repaired text; the round-4 text is discarded):
Occurrence-indexed unsigned 2-account CPI read-back for the `AS8D` native deposit System transfer
(`account_write.invoke_copy_two_v1`, `account_write.rs:113-143`, R2F clause of `RuntimeCpi` from
`ASPIS-TRUST-ROWS-20261112.md:103`), the unsigned counterpart of adopted
`AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt`
(`contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean:11`).

**Round 5 Finding 4 fix**: pins `rent` to `env.rent` and pins `infos` to the exact 3-account slice
produced by `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts` (so index `1`
is the vault account `vaultKey`). Without pinning `infos`, quantifying over arbitrary 3-account
slices conflicts with `PoolCpiOwnerWriteRow` on any Solana runtime where `invoke` accepts permuted
`account_infos` `[vault, source, system]` (see `round4_unconstrained_readback_unsatisfiable` in
`E2ENativeDepositNonVacuity.lean`). -/
def UnsignedCopyTwoVaultReadback
    (env : InvocationSyscalls7)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (root : Execution21) : Prop :=
  ∀ (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (laneAcc curPage : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1)
    (token_start expected_accounts : Usize)
    (plan plan1 : pair_forest.DepositTransferPlanV1)
    (nplan1 : vault.NativeDepositTransferPlanV1)
    (writable_page_index : Usize)
    (created_page_data_len : Option Usize)
    (updated_native_source_lamports : Option U64)
    (pre : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (native_accounts : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 3#usize)
    (back : core.result.Result (Array solana_account_info.AccountInfo 3#usize)
      solana_program_error.ProgramError → Unit)
    (source_after vault_after : account_write.AccountCopyV1),
    env.rent = .ok (.Ok rent) →
    pair_forest.load_deposit_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok laneAcc →
    Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok curPage →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    pair_forest.select_deposit_page_mode_v1 program_id accounts laneAcc curPage
      inputs.lane inputs.append.root_sequence true = .ok (.Ok (mode, token_start, expected_accounts)) →
    pair_forest.plan_deposit_transfer_v1 program_id accounts inputs
      token_start expected_accounts true rent = .ok (.Ok plan) →
    pair_forest.prepare_deposit_writable_page_v1 (logged solana) program_id accounts laneAcc curPage
      mode true token_start rent ((), []) =
      .ok (.Ok (writable_page_index, created_page_data_len, updated_native_source_lamports), ((), pre)) →
    pair_forest.adjust_deposit_transfer_plan_v1 plan updated_native_source_lamports = .ok (.Ok plan1) →
    plan1 = .Native nplan1 →
    nplan1.vault = vaultKey →
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      accounts { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } =
      .ok native_accounts →
    vault.exact_native_deposit_transfer_account_infos_v1 native_accounts = .ok (.Ok infos, back) →
    account_write.invoke_copy_two_v1 nplan1.instruction (Array.to_slice infos) 0#usize 1#usize =
      .ok (.Ok (source_after, vault_after)) →
    u nplan1.instruction (Array.to_slice infos)
      (fold u s v w root.pre (pre.map Entry.pool)) vaultKey = vault_after

/-- **ADOPTED ROW (owner, 9 Dec 2026)** for `hRentEq`:
cluster 0-byte rent-exempt minimum is at least `rentMin` for the invocation's `Rent` sysvar. -/
def ClusterRentMinAt (env : InvocationSyscalls7) (rentMin : Nat) : Prop :=
  ∀ rent : solana_rent.Rent,
    env.rent = .ok (.Ok rent) →
    ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val

/-- Complete bundle of **ADOPTED** runtime/SDK rows (centered on
`AspisContracts.RuntimeFaithfulPool33`) plus the 3 explicitly documented non-`RuntimeFaithfulPool33`
facts (`hRentEq`, `lamportsCarried`, `hDepositReadback`), replacing R4 (`RuntimePoolVaultEffect`)
for one top-level Pool invocation `root : Execution21` at syscall env `env`. -/
structure FaithfulPoolVaultBundle
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8)
    (root : Execution21) : Type where
  u : InvocationPostState
  s : SignedInvocationPostState
  v : InvocationPostState
  w : WriteDataPostState
  lamportPost : TransferLamportsPostState
  faithful33 : AspisContracts.RuntimeFaithfulPool33 env program_id accounts instruction_data
    u s v w lamportPost root
  lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost
  writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w
  ownerRow : PoolCpiOwnerWriteRow program_id u s v
  eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq
  clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
  metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta
  builders : SystemBuilders12
  createExecute : SignedCopyOneSemantics
  createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute
  createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable
  allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable
  assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
  transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable
  unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u
  signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s
  createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s
  invoke : InvocationSemantics
  verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke
  verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v
  system : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  systemId : solana_sdk_ids.system_program.id = .ok system
  tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token
  hPoolNeSys : program_id ≠ system
  hPoolNeTok : program_id ≠ token
  entryOwner : EntryOwner8 accounts root.pre
  cellBytes : PoolCellBytes
  borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes
  entryData : AspisContracts.EntryData cellBytes accounts root
  cellLamports : PoolCellLamports
  entryLamports : AspisContracts.EntryLamports cellLamports accounts root
  lamportsCarried : PoolLamportsCarried cellLamports
  hRentEq : ClusterRentMinAt env rentMin
  hDepositReadback : UnsignedCopyTwoVaultReadback env u s v w program_id vaultKey accounts instruction_data root

/-- Non-debiting vault effect on `root : Execution21`: preserves `NativeVaultShape` and never
decreases `vaultKey`'s lamports. -/
def NonDebitingVaultTransition
    (program_id vaultKey : solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) : Prop :=
  NativeVaultShape program_id (before vaultKey) →
    NativeVaultShape program_id (after vaultKey) ∧
    (before vaultKey).copied_lamports.val ≤ (after vaultKey).copied_lamports.val

private theorem accountCopyV1_ext (a b : account_write.AccountCopyV1)
    (hOwn : a.copied_owner = b.copied_owner)
    (hLam : a.copied_lamports.val = b.copied_lamports.val)
    (hData : a.copied_data = b.copied_data) : a = b := by
  cases a with | mk o1 l1 d1 =>
  cases b with | mk o2 l2 d2 =>
  simp only at hOwn hLam hData
  have hL : l1 = l2 := UScalar.eq_of_val_eq hLam
  subst hOwn; subst hL; subst hData; rfl

/-- `hBeforeSync` derived in 2 lines from adopted `AspisContracts.EntryLamports` +
`PoolLamportsCarried`. (Does NOT follow from `RuntimeFaithfulPool33` alone.) -/
theorem faithful33_before_sync
    {cellLamports : PoolCellLamports}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    (entryLamports : AspisContracts.EntryLamports cellLamports accounts root)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64)
    (hi : Slice.index_usize accounts i = .ok acc)
    (hlam : solana_account_info.AccountInfo.impl.lamports acc = .ok lam) :
    (root.pre acc.key).copied_lamports = lam := by
  rw [← entryLamports i acc hi, ← lamportsCarried acc lam hlam]

/-- Helper: `load_deposit_inputs_v1` requires the `AS8D` 4-byte magic prefix. -/
theorem load_deposit_inputs_magic
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.DepositInputsV1)
    (hLoad : pair_forest.load_deposit_inputs_v1 program_id accounts data = .ok (.Ok inputs)) :
    HasPoolMagic data 65#u8 83#u8 56#u8 68#u8 := by
  unfold pair_forest.load_deposit_inputs_v1 at hLoad
  obtain ⟨r, hr, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨r1, hr1, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  obtain ⟨cf, hcf, hLoad⟩ := bind_ok_inv _ _ _ hLoad
  cases r with
  | Err e =>
    unfold core.result.Result.map_err at hr1
    obtain ⟨e', _, hr1⟩ := bind_ok_inv _ _ _ hr1
    have hr1Eq : r1 = .Err e' := Result.ok_injective hr1.symm; subst r1
    have hcfEq : cf = .Break (.Err e') := Result.ok_injective hcf.symm; subst cf
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hLoad
    obtain ⟨_, _, hLoad⟩ := bind_ok_inv _ _ _ hLoad
    cases Result.ok_injective hLoad
  | Ok dec =>
    unfold pair_forest.decode_pair_forest_deposit_instruction_v1
      deposit_transport.decode_deposit_instruction_with_magic_v1 at hr
    by_cases h1 : Slice.len data < deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
    · simp only [h1, ↓reduceIte] at hr; cases Result.ok_injective hr
    · simp only [h1, ↓reduceIte] at hr
      obtain ⟨i2, _, hr⟩ := bind_ok_inv _ _ _ hr
      by_cases h2 : Slice.len data > i2
      · simp only [h2, ↓reduceIte] at hr; cases Result.ok_injective hr
      · simp only [h2, ↓reduceIte] at hr
        obtain ⟨magic, hMag, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨sArr, hsArr, hr⟩ := bind_ok_inv _ _ _ hr
        obtain ⟨b, hb, hr⟩ := bind_ok_inv _ _ _ hr
        cases b with
        | true => simp only [↓reduceIte] at hr; cases Result.ok_injective hr
        | false =>
          unfold core.cmp.PartialEq.ne.trait_default Slice.Insts.CoreCmpPartialEqSlice at hb
          dsimp only at hb
          obtain ⟨bEq, hbEq, hNot⟩ := bind_ok_inv _ _ _ hb
          cases bEq with
          | false => cases Result.ok_injective hNot
          | true =>
            have hDec : decide (magic.val = sArr.val) = true :=
              Result.ok_injective ((slice_u8_eq_decide magic sArr).symm.trans hbEq)
            have hsVal : sArr.val = [65#u8, 83#u8, 56#u8, 68#u8] := by
              have hs' : sArr = Array.to_slice pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC :=
                Result.ok_injective hsArr.symm
              rw [hs']
              unfold pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC
              rfl
            exact ⟨magic, hMag, by rw [← hsVal]; exact of_decide_eq_true hDec⟩

/-! ## 2. Write Exclusion for `NativeVaultShape` (0-byte Pool-Owned Account) -/

private theorem account_data_len_eq_pre_length
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (i : Usize) (a : solana_account_info.AccountInfo) (len : Usize)
    (hi : Slice.index_usize accounts i = .ok a)
    (hLen : pair_forest.account_data_len_v1 a = .ok (.Ok len)) :
    len.val = (root.pre a.key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at hLen
  obtain ⟨⟨r, rel⟩, hBorrow, hLen⟩ := bind_ok_inv _ _ _ hLen
  cases r with
  | Err _ => cases Result.ok_injective hLen
  | Ok guard =>
    obtain ⟨s, hDeref, hLen⟩ := bind_ok_inv _ _ _ hLen
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hLen)
    subst hEq
    have hBytes := borrowCarried a guard rel s hBorrow hDeref
    have hEntry := entryData i a hi
    rw [hBytes, hEntry]
    rfl

private theorem account_data_len_pos_ne_vault
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id vaultKey : solana_pubkey.Pubkey}
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (i : Usize) (a : solana_account_info.AccountInfo) (len : Usize)
    (hi : Slice.index_usize accounts i = .ok a)
    (hLen : pair_forest.account_data_len_v1 a = .ok (.Ok len))
    (hPos : 0 < len.val) :
    a.key ≠ vaultKey := by
  intro hEq
  have hL := account_data_len_eq_pre_length borrowCarried entryData i a len hi hLen
  rw [hEq, hShape.2] at hL
  simp only [List.length_nil] at hL
  omega

private theorem system_owned_ne_vault
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id system vaultKey : solana_pubkey.Pubkey}
    (entryOwner : EntryOwner8 accounts root.pre)
    (hPoolNeSys : program_id ≠ system)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (i : Usize) (a : solana_account_info.AccountInfo)
    (hi : Slice.index_usize accounts i = .ok a)
    (hSys : a.owner = system) :
    a.key ≠ vaultKey := by
  intro hEq
  have hO := entryOwner i a hi
  rw [hEq, hShape.1, hSys] at hO
  exact hPoolNeSys hO.symm

/-- Any account accepted by `processor.plan_fresh_program_pda` with `0 < exact_bytes.val`
cannot be the 0-byte Pool-owned `vaultKey`. -/
theorem plan_fresh_program_pda_ne_empty_vault
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id vaultKey : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (entryOwner : EntryOwner8 accounts root.pre)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (i : Usize) (a : solana_account_info.AccountInfo)
    (expected : solana_pubkey.Pubkey) (exact_bytes : Usize)
    (prep : processor.FreshPdaPreparationV1)
    (hi : Slice.index_usize accounts i = .ok a)
    (hPos : 0 < exact_bytes.val)
    (hPlan : processor.plan_fresh_program_pda a program_id expected exact_bytes = .ok (.Ok prep)) :
    a.key ≠ vaultKey := by
  intro hEq
  have hOwn : a.owner = program_id := by
    have hO := entryOwner i a hi
    rw [hEq, hShape.1] at hO; exact hO
  unfold processor.plan_fresh_program_pda at hPlan
  obtain ⟨b, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan
  by_cases hb : b = true
  · simp only [hb, ↓reduceIte] at hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; cases Result.ok_injective hPlan
  · simp only [hb, ↓reduceIte] at hPlan
    by_cases hEx : a.executable = true
    · simp only [hEx, ↓reduceIte] at hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; cases Result.ok_injective hPlan
    · simp only [hEx, ↓reduceIte] at hPlan
      by_cases hSig : a.is_signer = true
      · simp only [hSig, ↓reduceIte] at hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; cases Result.ok_injective hPlan
      · simp only [hSig, ↓reduceIte] at hPlan
        by_cases hWr : a.is_writable = true
        · simp only [hWr, ↓reduceIte] at hPlan
          rw [eqRow a.owner program_id] at hPlan
          simp only [hOwn, decide_true, bind_ok, ↓reduceIte] at hPlan
          obtain ⟨⟨r, rel⟩, hBorrow, hPlan⟩ := bind_ok_inv _ _ _ hPlan
          cases r with
          | Err _ => cases Result.ok_injective hPlan
          | Ok guard =>
            obtain ⟨s, hDeref, hPlan⟩ := bind_ok_inv _ _ _ hPlan
            by_cases hNe : (Slice.len s != exact_bytes) = true
            · simp only [hNe, ↓reduceIte] at hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; cases Result.ok_injective hPlan
            · have hLenEq : Slice.len s = exact_bytes := by
                simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at hNe; exact hNe
              have hBytes := borrowCarried a guard rel s hBorrow hDeref
              have hEntry := entryData i a hi
              have hVal : s.val.length = (root.pre a.key).copied_data.deref.val.length := by rw [hBytes, hEntry]
              have hVal2 : exact_bytes.val = s.val.length := by rw [← hLenEq]; rfl
              rw [hEq, hShape.2] at hVal; simp only [List.length_nil] at hVal; omega
        · simp only [hWr, ↓reduceIte] at hPlan; obtain ⟨_, _, hPlan⟩ := bind_ok_inv _ _ _ hPlan; cases Result.ok_injective hPlan

private theorem write_range_fits_pos
    (len start stop blen : Usize)
    (hFit : pair_forest.write_range_fits_v1 len start stop blen = .ok true)
    (hPos : 0 < blen.val) :
    0 < len.val := by
  unfold pair_forest.write_range_fits_v1 at hFit
  by_cases hle : start ≤ stop
  · simp only [hle, ↓reduceIte] at hFit
    obtain ⟨diff, hDiff, hFit⟩ := bind_ok_inv _ _ _ hFit
    by_cases heq : diff = blen
    · simp only [heq, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at hFit
      have hDiffVal : diff.val = stop.val - start.val := by
        have h1 : diff = Std.Usize.wrapping_sub stop start := Result.ok_injective hDiff.symm
        subst h1
        have hle' : start.bv.toNat ≤ stop.bv.toNat := hle
        change (stop.bv - start.bv).toNat = stop.bv.toNat - start.bv.toNat
        exact BitVec.toNat_sub_of_le hle'
      have hStopLe : stop.val ≤ len.val := hFit
      have hB : blen.val = stop.val - start.val := by rw [← heq]; exact hDiffVal
      have hLeN : start.val ≤ stop.val := hle
      omega
    · simp only [heq, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true] at hFit
  · simp only [hle, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true] at hFit

private theorem root_page_write_fits_pos
    (pw : pair_forest.RootPageWriteV1) (len : Usize)
    (hFit : pair_forest.root_page_write_fits_v1 pw len = .ok true) :
    0 < len.val := by
  cases pw with
  | TwoRootPrefix pfx =>
    unfold pair_forest.root_page_write_fits_v1 at hFit
    obtain ⟨s, hs, hFit⟩ := bind_ok_inv _ _ _ hFit
    obtain ⟨i1, _, hFit⟩ := bind_ok_inv _ _ _ hFit
    have hsEq : s = Array.to_slice pfx := Result.ok_injective hs.symm
    subst hsEq
    have hLen : (Slice.len (Array.to_slice pfx)).val = 128 := by simp [Slice.len, Array.to_slice, pfx.property]
    exact write_range_fits_pos len 0#usize i1 (Slice.len (Array.to_slice pfx)) hFit (by omega)
  | OneRootPrefix pfx =>
    unfold pair_forest.root_page_write_fits_v1 at hFit
    obtain ⟨s, hs, hFit⟩ := bind_ok_inv _ _ _ hFit
    obtain ⟨i1, _, hFit⟩ := bind_ok_inv _ _ _ hFit
    have hsEq : s = Array.to_slice pfx := Result.ok_injective hs.symm
    subst hsEq
    have hLen : (Slice.len (Array.to_slice pfx)).val = 96 := by simp [Slice.len, Array.to_slice, pfx.property]
    exact write_range_fits_pos len 0#usize i1 (Slice.len (Array.to_slice pfx)) hFit (by omega)
  | AppendOne app =>
    unfold pair_forest.root_page_write_fits_v1 at hFit
    obtain ⟨s, hs, hFit⟩ := bind_ok_inv _ _ _ hFit
    obtain ⟨b, hb, hFit⟩ := bind_ok_inv _ _ _ hFit
    by_cases hbT : b = true
    · subst hbT
      have hsEq : s = Array.to_slice app.root_bytes := Result.ok_injective hs.symm
      subst hsEq
      have hLen : (Slice.len (Array.to_slice app.root_bytes)).val = 32 := by
        simp [Slice.len, Array.to_slice, app.root_bytes.property]
      exact write_range_fits_pos len app.root_start app.root_end
        (Slice.len (Array.to_slice app.root_bytes)) hb (by omega)
    · simp only [hbT, ↓reduceIte, Result.ok.injEq, Bool.false_eq_true] at hFit

private theorem write_emit_inv {R : Type}
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (init out : List (Entry R))
    (h : AspisRefine.Pool.Combined30.write a start stop bytes init = .ok (.Ok (), out)) :
    out = init ++ [.WRITE a start stop bytes (.Ok ())] := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨ans, _, h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp only at h1 h2
  subst h1
  exact h2.symm

private theorem rootWrites_only_page {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (init out : List (Entry R))
    (h : rootWrites page pw init = .ok (.Ok (), out)) :
    ∀ e ∈ out, e ∈ init ∨ ∃ start stop bytes, e = .WRITE page start stop bytes (.Ok ()) := by
  cases pw with
  | TwoRootPrefix pfx =>
    unfold rootWrites at h
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    rw [write_emit_inv _ _ _ _ _ _ h]
    intro e he
    rcases List.mem_append.mp he with hIn | hNew
    · exact Or.inl hIn
    · simp only [List.mem_singleton] at hNew; exact Or.inr ⟨_, _, _, hNew⟩
  | OneRootPrefix pfx =>
    unfold rootWrites at h
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    rw [write_emit_inv _ _ _ _ _ _ h]
    intro e he
    rcases List.mem_append.mp he with hIn | hNew
    · exact Or.inl hIn
    · simp only [List.mem_singleton] at hNew; exact Or.inr ⟨_, _, _, hNew⟩
  | AppendOne app =>
    unfold rootWrites at h
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r1, mid, hw1, h⟩ := bind_trace30_inv _ _ _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [plain, StateT.pure, pure, bind_ok] at h
      have he := Result.ok_injective h; cases congrArg Prod.fst he
    | Ok u1 =>
      cases u1
      have hMid := write_emit_inv _ _ _ _ _ _ hw1
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      rw [write_emit_inv _ _ _ _ _ _ h, hMid]
      intro e he
      rcases List.mem_append.mp he with hM | hN2
      · rcases List.mem_append.mp hM with hIn | hN1
        · exact Or.inl hIn
        · simp only [List.mem_singleton] at hN1; exact Or.inr ⟨_, _, _, hN1⟩
      · simp only [List.mem_singleton] at hN2; exact Or.inr ⟨_, _, _, hN2⟩

/-- Every `.WRITE` in `checkpointTrace` targets an account `a.key ≠ vaultKey`. -/
theorem checkpointTrace_writes_ne_vault {R : Type}
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id system vaultKey : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : EntryOwner8 accounts root.pre)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log30 : List (Entry R))
    (h : checkpointTrace inst program_id accounts data rent r [] = .ok ((.Ok (), s), log30)) :
    ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log30 → a.key ≠ vaultKey := by
  obtain ⟨ma, ca, _, ms, _, mi, pre, hMaIdx, hCaIdx, _, _, hMaLen, _, hMsChk, hLogEq, _, _⟩ :=
    checkpoint_source_facts eqRow inst program_id system accounts data rent r s log30 systemId h
  have hMaNe : ma.key ≠ vaultKey := by
    apply account_data_len_pos_ne_vault borrowCarried entryData hShape _ ma ms hMaIdx hMaLen
    have hLen : (Array.to_slice mi).val.length = 384 := by simp [Array.to_slice, mi.property]
    have h1 := hMsChk.2.1; have h2 := hMsChk.2.2; omega
  have hCaNe : ca.key ≠ vaultKey := by
    have hPlan : ∃ expected prep,
        processor.plan_fresh_program_pda ca program_id expected
          aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES =
          .ok (.Ok prep) := by
      unfold checkpointTrace at h
      trace_steps h
      all_goals
        try casesm* _ × _
        trace_steps h
        have he := Result.ok_injective h
        try casesm* _ × _
        cases he
        try casesm* Unit
        simp only [Aeneas.Std.lift, Result.ok.injEq] at *
        subst_vars
        have hCaSame : _ = ca := Result.ok_injective
          ((by assumption : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok _).symm.trans hCaIdx)
        rw [← hCaSame]
        exact ⟨_, _, by assumption⟩
    obtain ⟨expected, prep, hPrep⟩ := hPlan
    have h192 : 0 < aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES.val := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES; decide
    exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
      hShape _ ca expected _ prep hCaIdx h192 hPrep
  intro a start stop bytes answer hMem
  rw [hLogEq] at hMem
  rcases List.mem_append.mp hMem with hPre | hW
  · obtain ⟨_, _, hBad⟩ := List.mem_map.mp hPre; cases hBad
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with h1 | h2
    · cases h1; exact hCaNe
    · cases h2; exact hMaNe

/-- Every `.WRITE` in `depositTrace` targets an account `a.key ≠ vaultKey`. -/
theorem depositTrace_writes_ne_vault {R : Type}
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id vaultKey : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (entryOwner : EntryOwner8 accounts root.pre)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log30 : List (Entry R))
    (h : depositTrace inst program_id accounts data rent r [] = .ok ((.Ok (), s), log30)) :
    ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log30 → a.key ≠ vaultKey := by
  unfold depositTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r0, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r0 with
  | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
  | Ok inputs =>
    obtain ⟨la, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cp, hcp, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨isNat, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r1, hr1, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
    | Ok sel =>
      rcases sel with ⟨mode, token_start, expected_accounts⟩
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
      | Ok plan =>
        obtain ⟨⟨r3, rt1⟩, l1, hPrep, h⟩ := bind_trace30_inv _ _ _ _ _ h
        cases r3 with
        | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
        | Ok prep =>
          rcases prep with ⟨wi, cr, upd⟩
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
          | Ok plan1 =>
            obtain ⟨⟨r5, rt2⟩, l2, hSettle, h⟩ := bind_trace30_inv _ _ _ _ _ h
            cases r5 with
            | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at h; cases congrArg (fun x => x.1.1) (Result.ok_injective h)
            | Ok u5 =>
              cases u5
              obtain ⟨r6, l3, hDW, h⟩ := bind_trace30_inv _ _ _ _ _ h
              simp only [plain, StateT.pure, pure, bind_ok] at h
              have hFinal := Result.ok_injective h
              have hr6 : r6 = .Ok () := congrArg (fun x => x.1.1) hFinal
              have hl3 : l3 = log30 := congrArg Prod.snd hFinal
              subst r6; subst l3
              have hNoWriteL2 : ∀ a lo hi b ans, Entry.WRITE a lo hi b ans ∈ l2 → False := by
                unfold prepare_deposit_writable_page_v1Trace at hPrep
                unfold settle_deposit_transfer_v1Trace at hSettle
                obtain ⟨_, _, hL1⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hPrep
                obtain ⟨_, _, hL2⟩ := collect_inv _ Entry.pool l1 l2 _ rt2 hSettle
                intro a lo hi b ans hIn
                rw [hL2, hL1] at hIn
                simp only [List.nil_append, List.mem_append, List.mem_map] at hIn
                rcases hIn with ⟨_, _, hBad⟩ | ⟨_, _, hBad⟩ <;> cases hBad
              unfold depositWrites at hDW
              dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
              obtain ⟨la2, hla2, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              obtain ⟨⟨pageIdx, pageWrite, pageErr⟩, hpw, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              obtain ⟨pa, hpa, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              obtain ⟨rll, hrll, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              cases rll with
              | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
              | Ok ll =>
                obtain ⟨rpl, hrpl, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                cases rpl with
                | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                | Ok pl =>
                  obtain ⟨sLane, hsLane, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                  obtain ⟨iLane, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                  obtain ⟨bFitL, hbFitL, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                  cases bFitL with
                  | true =>
                    simp only [↓reduceIte] at hDW
                    obtain ⟨bFitP, hbFitP, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    cases bFitP with
                    | true =>
                      simp only [↓reduceIte] at hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      obtain ⟨rW1, lMid, hW1, hDW⟩ := bind_trace30_inv _ _ _ _ _ hDW
                      cases rW1 with
                      | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                      | Ok uW1 =>
                        cases uW1
                        have hLMid := write_emit_inv _ _ _ _ _ _ hW1
                        have hLaNe : la2.key ≠ vaultKey := by
                          have hSL : sLane = Array.to_slice inputs.next_lane_image := Result.ok_injective hsLane.symm
                          rw [hSL] at hbFitL
                          have h768 : (Slice.len (Array.to_slice inputs.next_lane_image)).val = 768 := by
                            simp [Slice.len, Array.to_slice, inputs.next_lane_image.property]
                          have hLlPos := write_range_fits_pos ll 0#usize iLane _ hbFitL (by omega)
                          exact account_data_len_pos_ne_vault borrowCarried entryData hShape _ la2 ll hla2 hrll hLlPos
                        have hPaNe : pa.key ≠ vaultKey := by
                          have hPlPos := root_page_write_fits_pos pageWrite pl hbFitP
                          cases cr with
                          | none =>
                            exact account_data_len_pos_ne_vault borrowCarried entryData hShape _ pa pl hpa hrpl hPlPos
                          | some sz =>
                            have hWiEq : pageIdx = wi := deposit_page_write_index mode wi la2.key inputs pageIdx pageWrite pageErr hpw
                            subst pageIdx
                            unfold prepare_deposit_writable_page_v1Trace at hPrep
                            obtain ⟨_, hPrepLog, _⟩ := collect_inv _ Entry.pool [] l1 _ rt1 hPrep
                            have hSelIdx := prepared_deposit_page_index (logged inst) program_id accounts la cp
                              mode isNat token_start rent (r, []) (rt1, _) wi (some sz) upd hPrepLog
                            cases mode with
                            | ExistingSamePage _ =>
                              have hPrepPlain := proj_trace30_ok (prepare_deposit_writable_page_v1Trace_simulation
                                inst program_id accounts la cp _ isNat token_start rent r []) hPrep
                              unfold pair_forest.prepare_deposit_writable_page_v1 at hPrepPlain
                              have hEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hPrepPlain))
                              cases congrArg (fun x => x.2.1) hEq
                            | FreshGenesis prepG bumpG =>
                              simp only [selected_deposit_page] at hSelIdx
                              rw [hSelIdx] at hpa
                              have hPaEq : pa = cp := Result.ok_injective (hpa.symm.trans hcp)
                              subst pa
                              unfold pair_forest.select_deposit_page_mode_v1 at hr1
                              rw [AspisRefine.PoolHash3.page_size3] at hr1
                              trace_steps hr1
                              all_goals
                                try (have hO := core.result.Result.Ok.inj (Result.ok_injective hr1); cases hO)
                                exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
                                  hShape _ cp _ 8256#usize prepG hcp (by decide) (by assumption)
                            | FreshRollover prepR pageNumR bumpR =>
                              simp only [selected_deposit_page] at hSelIdx
                              rw [hSelIdx] at hpa
                              unfold pair_forest.select_deposit_page_mode_v1 at hr1
                              rw [AspisRefine.PoolHash3.page_size3] at hr1
                              trace_steps hr1
                              all_goals
                                try (have hO := core.result.Result.Ok.inj (Result.ok_injective hr1); cases hO)
                                have hPaSame : _ = pa := Result.ok_injective
                                  ((by assumption : Slice.index_usize accounts 3#usize = .ok _).symm.trans hpa)
                                rw [← hPaSame]
                                exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
                                  hShape 3#usize _ _ 8256#usize prepR (by assumption) (by decide) (by assumption)
                        intro a start stop bytes answer hMem
                        rcases rootWrites_only_page pa pageWrite lMid log30 hDW _ hMem with hInMid | ⟨_, _, _, hEq⟩
                        · rw [hLMid] at hInMid
                          rcases List.mem_append.mp hInMid with hInL2 | hLaW
                          · exact False.elim (hNoWriteL2 a start stop bytes answer hInL2)
                          · simp only [List.mem_singleton] at hLaW; cases hLaW; exact hLaNe
                        · cases hEq; exact hPaNe
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)

/-- Every `.WRITE` in `initializeTrace` targets an account `a.key ≠ vaultKey`. -/
theorem initializeTrace_writes_ne_vault {R : Type}
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id system vaultKey : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : EntryOwner8 accounts root.pre)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (inst : processor.PoolCpiRuntimeV1 R)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (log30 : List (Entry R))
    (h : initializeTrace inst program_id accounts data rent r [] = .ok ((.Ok (), s), log30)) :
    ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log30 → a.key ≠ vaultKey := by
  obtain ⟨_, _, _, _, writes, _, _, hLogEq, hFacts⟩ :=
    initialize_source_facts eqRow inst program_id system accounts data rent r s log30 systemId h
  have hSlotNe : ∀ (slot : Usize), slot.val < 9 → ∀ a,
      Slice.index_usize accounts slot = .ok a → a.key ≠ vaultKey := by
    have hProc := proj_trace30_ok (initializeTrace_simulation inst program_id accounts data rent r []) h
    have hPlanCall :
        (∃ pl, pair_forest.plan_initialize_accounts_v1 program_id accounts = .ok (.Ok pl)) ∨
        (∃ pl, pair_forest.plan_native_initialize_accounts_v1 program_id accounts rent = .ok (.Ok pl)) := by
      unfold pair_forest.process_pair_forest_initialize_with_runtime_v1 at hProc
      trace_steps hProc
      all_goals
        first
        | exact Or.inl ⟨_, by assumption⟩
        | (have hNat : ∃ d, pair_forest.process_pair_forest_native_initialize_with_runtime_v1
              inst program_id accounts d rent r = .ok (.Ok (), s) := ⟨_, by assumption⟩
           obtain ⟨d, hNat⟩ := hNat
           unfold pair_forest.process_pair_forest_native_initialize_with_runtime_v1 at hNat
           trace_steps hNat
           all_goals exact Or.inr ⟨_, by assumption⟩)
    intro slot hBound a hi
    have hLaneBytes768 :
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok (768#usize) := by
      rw [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
        aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_ACCOUNT_BYTES,
        aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_HEADER_BYTES,
        aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
      rw [AspisRefine.Parser.usize_mul_result 32#usize 20#usize 640#usize (by decide)]
      simp only [bind_ok]
      rw [AspisRefine.Parser.usize_add_result 48#usize 640#usize 688#usize (by decide)]
      simp only [bind_ok]
      exact AspisRefine.Parser.usize_add_result 80#usize 688#usize 768#usize (by decide)
    have hLaneNe : ∀ (slotIdx : Usize) (laneByte : U8) (mp : solana_pubkey.Pubkey)
        (la : solana_account_info.AccountInfo) (pl : processor.FreshPdaPreparationV1 × U8),
        Slice.index_usize accounts slotIdx = .ok la →
        pair_forest.plan_initialize_lane_v1 program_id mp la laneByte = .ok (.Ok pl) →
        la.key ≠ vaultKey := by
      intro slotIdx laneByte mp la pl hla hL
      unfold pair_forest.plan_initialize_lane_v1 at hL
      rw [hLaneBytes768] at hL
      trace_steps hL
      all_goals
        exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
          hShape slotIdx la _ 768#usize _ hla (by decide) (by assumption)
    have hCases : slot = 0#usize ∨ slot = 1#usize ∨ slot = 2#usize ∨ slot = 3#usize ∨
        slot = 4#usize ∨ slot = 5#usize ∨ slot = 6#usize ∨ slot = 7#usize ∨ slot = 8#usize := by
      have : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨ slot.val = 4 ∨
          slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
      rcases this with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
      · exact Or.inl (UScalar.eq_of_val_eq h0)
      · exact Or.inr (Or.inl (UScalar.eq_of_val_eq h1))
      · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h5))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h6)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq h7))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq h8))))))))
    have h384 : 0 < aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES.val := by
      unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES; decide
    have hAdd1 : ∀ k r : Usize, (1#usize).val + k.val = r.val → r.val < 2 ^ 32 →
        Std.Usize.wrapping_add 1#usize k = r := fun k r hkr hlt =>
      UScalar.eq_of_val_eq ((usize_wrapping_add_small 1#usize k (by omega)).trans hkr)
    have hW0 : Std.Usize.wrapping_add 1#usize 0#usize = 1#usize := hAdd1 0#usize 1#usize (by decide) (by decide)
    have hW1 : Std.Usize.wrapping_add 1#usize 1#usize = 2#usize := hAdd1 1#usize 2#usize (by decide) (by decide)
    have hW2 : Std.Usize.wrapping_add 1#usize 2#usize = 3#usize := hAdd1 2#usize 3#usize (by decide) (by decide)
    have hW3 : Std.Usize.wrapping_add 1#usize 3#usize = 4#usize := hAdd1 3#usize 4#usize (by decide) (by decide)
    have hW4 : Std.Usize.wrapping_add 1#usize 4#usize = 5#usize := hAdd1 4#usize 5#usize (by decide) (by decide)
    have hW5 : Std.Usize.wrapping_add 1#usize 5#usize = 6#usize := hAdd1 5#usize 6#usize (by decide) (by decide)
    have hW6 : Std.Usize.wrapping_add 1#usize 6#usize = 7#usize := hAdd1 6#usize 7#usize (by decide) (by decide)
    have hW7 : Std.Usize.wrapping_add 1#usize 7#usize = 8#usize := hAdd1 7#usize 8#usize (by decide) (by decide)
    rcases hPlanCall with ⟨pl, hPl⟩ | ⟨pl, hPl⟩
    · unfold pair_forest.plan_initialize_accounts_v1 at hPl
      simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX, pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX,
        hW0, hW1, hW2, hW3, hW4, hW5, hW6, hW7, lift, bind_ok] at hPl
      trace_steps hPl
      all_goals
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hM : ∃ m exp prep,
              processor.plan_fresh_program_pda m program_id exp
                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep) ∧
              Slice.index_usize accounts 0#usize = .ok m :=
            ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨m, exp, prep, hpm, hm⟩ := hM
          have : m = a := Result.ok_injective (hm.symm.trans hi); subst m
          exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
            hShape 0#usize a exp _ prep hi h384 hpm
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 0#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 1#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 1#usize 0#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 1#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 2#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 2#usize 1#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 2#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 3#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 3#usize 2#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 3#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 4#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 4#usize 3#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 4#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 5#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 5#usize 4#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 5#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 6#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 6#usize 5#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 6#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 7#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 7#usize 6#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 7#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 8#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 8#usize 7#u8 mp a pl hi hpl
    · unfold pair_forest.plan_native_initialize_accounts_v1 at hPl
      simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX, pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX,
        hW0, hW1, hW2, hW3, hW4, hW5, hW6, hW7, lift, bind_ok] at hPl
      trace_steps hPl
      all_goals
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hM : ∃ m exp prep,
              processor.plan_fresh_program_pda m program_id exp
                aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES = .ok (.Ok prep) ∧
              Slice.index_usize accounts 0#usize = .ok m :=
            ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨m, exp, prep, hpm, hm⟩ := hM
          have : m = a := Result.ok_injective (hm.symm.trans hi); subst m
          exact plan_fresh_program_pda_ne_empty_vault eqRow entryOwner borrowCarried entryData
            hShape 0#usize a exp _ prep hi h384 hpm
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 0#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 1#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 1#usize 0#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 1#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 2#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 2#usize 1#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 2#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 3#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 3#usize 2#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 3#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 4#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 4#usize 3#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 4#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 5#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 5#usize 4#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 5#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 6#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 6#usize 5#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 6#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 7#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 7#usize 6#u8 mp a pl hi hpl
        · have hL : ∃ mp la pl,
              pair_forest.plan_initialize_lane_v1 program_id mp la 7#u8 = .ok (.Ok pl) ∧
              Slice.index_usize accounts 8#usize = .ok la := ⟨_, _, _, by assumption, by assumption⟩
          obtain ⟨mp, la, pl, hpl, hla⟩ := hL; have : la = a := Result.ok_injective (hla.symm.trans hi); subst la
          exact hLaneNe 8#usize 7#u8 mp a pl hi hpl
  intro a start stop bytes answer hMem
  rw [hLogEq] at hMem
  rcases List.mem_append.mp hMem with hPre | hW
  · obtain ⟨_, _, hBad⟩ := List.mem_map.mp hPre; cases hBad
  · obtain ⟨slot, index, _, hBound, hIdx, hi, _, _, _, _, _⟩ := hFacts a start stop bytes answer hW
    have hSame : index = slot := Result.ok_injective (hIdx.symm.trans (initialize_index slot hBound))
    subst index
    exact hSlotNe slot hBound a hi

/-! ## 3. Foreign-CPI + `PoolCpiOwnerWriteRow` Non-Debiting Fold Preservation -/

/-- Generic non-debiting fold preservation for any `Combined30` log whose `.pool` CPIs
all target programs `≠ pool`, with zero `.verifier` CPIs, and whose `.WRITE` entries
exclude `vaultKey`. -/
theorem fold_foreign_preserves_vault_nondebiting {R : Type}
    (pool vaultKey : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (before : PhysicalAccountState) (log30 : List (Entry R))
    (hPoolCpi : ∀ c, Entry.pool c ∈ log30 → (instruction c).program_id ≠ pool)
    (hNoVer : ∀ c, Entry.verifier c ∉ log30)
    (hWriteExcl : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log30 → a.key ≠ vaultKey)
    (hShape : NativeVaultShape pool (before vaultKey)) :
    NativeVaultShape pool (fold u s v w before log30 vaultKey) ∧
    (before vaultKey).copied_lamports.val ≤ (fold u s v w before log30 vaultKey).copied_lamports.val := by
  induction log30 generalizing before with
  | nil => exact ⟨hShape, le_refl _⟩
  | cons e rest ih =>
    have hPoolTail : ∀ c, Entry.pool c ∈ rest → (instruction c).program_id ≠ pool :=
      fun c hc => hPoolCpi c (List.mem_cons_of_mem _ hc)
    have hNoVerTail : ∀ c, Entry.verifier c ∉ rest :=
      fun c hc => hNoVer c (List.mem_cons_of_mem _ hc)
    have hExTail : ∀ a lo hi b ans, Entry.WRITE a lo hi b ans ∈ rest → a.key ≠ vaultKey :=
      fun a lo hi b ans hm => hWriteExcl a lo hi b ans (List.mem_cons_of_mem _ hm)
    have hStep : NativeVaultShape pool (effect u s v w before e vaultKey) ∧
        (before vaultKey).copied_lamports.val ≤ (effect u s v w before e vaultKey).copied_lamports.val := by
      cases e with
      | pool c =>
        have hNe := hPoolCpi c List.mem_cons_self
        obtain ⟨hU, hS, _⟩ := ownerRow (instruction c) before vaultKey hShape.1 hNe
        cases c with
        | invoke _ _ ix infos _ =>
          have h := hU infos; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_copy_v1 _ _ ix infos _ _ =>
          have h := hU infos; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_copy_two_v1 _ _ ix infos _ _ _ =>
          have h := hU infos; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_signed _ _ ix infos seeds _ =>
          have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_signed_copy_v1 _ _ ix infos seeds _ _ =>
          have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
          have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
        | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
          have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [effect, poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | verifier c => exact False.elim (hNoVer c List.mem_cons_self)
      | WRITE a lo hi b ans =>
        have hSame := writeFrame a lo hi b before vaultKey (hWriteExcl a lo hi b ans List.mem_cons_self)
        dsimp only [effect]
        rw [hSame]; exact ⟨hShape, le_refl _⟩
    obtain ⟨hNextShape, hNextLe⟩ := ih (effect u s v w before e) hPoolTail hNoVerTail hExTail hStep.1
    exact ⟨hNextShape, le_trans hStep.2 hNextLe⟩

/-! ## 4. Unified Magic-Pinned Inversion of `processTraceAt7` -/

private inductive DispatchedWithMagic
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) : Prop where
  | init (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : HasPoolMagic data 65#u8 83#u8 56#u8 73#u8)
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : initializeTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagic env program_id accounts data log
  | checkpoint (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : HasPoolMagic data 65#u8 83#u8 56#u8 67#u8)
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : checkpointTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagic env program_id accounts data log
  | deposit (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : HasPoolMagic data 65#u8 83#u8 56#u8 68#u8)
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : depositTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagic env program_id accounts data log
  | terminal (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hM : HasPoolMagic data 65#u8 83#u8 81#u8 56#u8)
      (hClock : env.clock = .ok (.Ok clock))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : run32 solana program_id accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log)) :
      DispatchedWithMagic env program_id accounts data log

private theorem processTraceAt7_with_magic
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7 env program_id accounts data [] = .ok (.Ok (), log)) :
    DispatchedWithMagic env program_id accounts data log := by
  have hMkMagic : ∀ (magic sArr : Slice U8) (c0 c1 c2 c3 : U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        data { «end» := 4#usize } = .ok magic →
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        (Array.make 4#usize [c0, c1, c2, c3]) () = .ok sArr →
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic sArr = .ok true →
      HasPoolMagic data c0 c1 c2 c3 := by
    intro magic sArr c0 c1 c2 c3 hM hs hEq
    have hsVal : sArr.val = [c0, c1, c2, c3] := by
      have hs' : sArr = Array.to_slice (Array.make 4#usize [c0, c1, c2, c3]) := Result.ok_injective hs.symm
      rw [hs']; rfl
    have hDec : decide (magic.val = sArr.val) = true :=
      Result.ok_injective ((slice_u8_eq_decide magic sArr).symm.trans hEq)
    exact ⟨magic, hM, by rw [← hsVal]; exact of_decide_eq_true hDec⟩
  unfold processTraceAt7 at hTr
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    SeqRight.seqRight] at hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
  obtain ⟨r, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
  obtain ⟨cf, hcf, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hTr
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
  | Ok u =>
    have hcfEq : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    by_cases hLt : Slice.len data < 4#usize
    · simp only [hLt, ↓reduceIte] at hTr
      obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hTr; cases Result.ok_injective hBad
    · simp only [hLt, ↓reduceIte] at hTr
      obtain ⟨r1, log1, hDisp, hTr⟩ := bind_trace32_inv _ _ _ _ _ hTr
      cases r1 with
      | Err _ => obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hTr; cases Result.ok_injective hBad
      | Ok res =>
        cases res with
        | Err _ =>
          obtain ⟨_, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
          obtain ⟨_, _, hTr⟩ := bind_plain32_inv _ _ _ _ _ hTr
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hTr; cases Result.ok_injective hBad
        | Ok u1 =>
          cases u1
          obtain ⟨_, hLogEq⟩ := plain32_ok_inv _ _ _ _ hTr; subst log1
          unfold dispatchTraceAt7 at hDisp
          dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
          obtain ⟨magic, hMag, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
          obtain ⟨s0, hs0, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
          obtain ⟨b0, hb0, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
          cases b0 with
          | true =>
            simp only [↓reduceIte] at hDisp
            obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
            obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
            cases rr with
            | Err e =>
              have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
              obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
              unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
              obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
            | Ok rent =>
              have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
              obtain ⟨⟨r2, rtOut⟩, log2, hInit32, hDisp⟩ := bind_trace32_inv _ _ _ _ _ hDisp
              obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv _ _ _ _ hDisp
              have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
              subst r2; subst log2; cases rtOut
              obtain ⟨log30, hInit30, hMap⟩ := liftTrace30_inv _ [] log _ hInit32
              simp only [List.nil_append] at hMap
              exact .init rent log30 (hMkMagic magic s0 _ _ _ _ hMag hs0 hb0) hrr hInit30 hMap
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
            obtain ⟨s1, hs1, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
            obtain ⟨b1, hb1, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hDisp
              obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
              obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
              cases rr with
              | Err e =>
                have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
              | Ok rent =>
                have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                obtain ⟨⟨r2, rtOut⟩, log2, hChk32, hDisp⟩ := bind_trace32_inv _ _ _ _ _ hDisp
                obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv _ _ _ _ hDisp
                have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                subst r2; subst log2; cases rtOut
                obtain ⟨log30, hChk30, hMap⟩ := liftTrace30_inv _ [] log _ hChk32
                simp only [List.nil_append] at hMap
                exact .checkpoint rent log30 (hMkMagic magic s1 _ _ _ _ hMag hs1 hb1) hrr hChk30 hMap
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
              obtain ⟨s2, hs2, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
              obtain ⟨b2, hb2, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
              cases b2 with
              | true =>
                simp only [↓reduceIte] at hDisp
                obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                cases rr with
                | Err e =>
                  have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                  obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
                  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                  obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                | Ok rent =>
                  have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                  obtain ⟨⟨r2, rtOut⟩, log2, hDep32, hDisp⟩ := bind_trace32_inv _ _ _ _ _ hDisp
                  obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv _ _ _ _ hDisp
                  have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                  subst r2; subst log2; cases rtOut
                  obtain ⟨log30, hDep30, hMap⟩ := liftTrace30_inv _ [] log _ hDep32
                  simp only [List.nil_append] at hMap
                  exact .deposit rent log30 (hMkMagic magic s2 _ _ _ _ hMag hs2 hb2) hrr hDep30 hMap
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
                obtain ⟨s3, hs3, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                obtain ⟨b3, hb3, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                cases b3 with
                | true =>
                  simp only [↓reduceIte] at hDisp
                  obtain ⟨rc, hrc, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                  obtain ⟨cfc, hcfc, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                  cases rc with
                  | Err e =>
                    have : cfc = .Break (.Err e) := Result.ok_injective hcfc.symm; subst cfc
                    obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
                    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                    obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                  | Ok clock =>
                    have : cfc = .Continue clock := Result.ok_injective hcfc.symm; subst cfc
                    obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                    obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv _ _ _ _ _ hDisp
                    cases rr with
                    | Err e =>
                      have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                      obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
                      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                      obtain ⟨_, _, hBad⟩ := bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                    | Ok rent =>
                      have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                      obtain ⟨⟨r2, rtOut⟩, log2, hRun, hDisp⟩ := bind_trace32_inv _ _ _ _ _ hDisp
                      obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv _ _ _ _ hDisp
                      have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                      subst r2; subst log2; cases rtOut
                      exact .terminal clock rent (hMkMagic magic s3 _ _ _ _ hMag hs3 hb3) hrc hrr hRun
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
                  obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hDisp
                  cases core.result.Result.Ok.inj (Result.ok_injective hBad)

private theorem processTraceAt7_terminal_of_magic
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7 env program_id accounts data [] = .ok (.Ok (), log))
    (hMagic : HasPoolMagic data 65#u8 83#u8 81#u8 56#u8) :
    ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent),
      env.clock = .ok (.Ok clock) ∧
      env.rent = .ok (.Ok rent) ∧
      run32 solana program_id accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log) := by
  cases processTraceAt7_with_magic env program_id accounts data log hTr with
  | init _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM
  | checkpoint _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM
  | deposit _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM
  | terminal clock rent _ hCk hRt hRun => exact ⟨clock, rent, hCk, hRt, hRun⟩

private theorem processTraceAt7_deposit_of_magic
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7 env program_id accounts data [] = .ok (.Ok (), log))
    (hMagic : HasPoolMagic data 65#u8 83#u8 56#u8 68#u8) :
    ∃ (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      env.rent = .ok (.Ok rent) ∧
      depositTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30) ∧
      log = log30.map liftEntry30 := by
  cases processTraceAt7_with_magic env program_id accounts data log hTr with
  | init _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM
  | checkpoint _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM
  | deposit rent log30 _ hRt hDep hMap => exact ⟨rent, log30, hRt, hDep, hMap⟩
  | terminal _ _ hM _ _ _ => cases hasPoolMagic_eq hMagic hM

/-! ## 5. Terminal (`ASQ8`) `fold32` Projections — Proving `hWithdrawSync`, `hTransferFeeSync`, `hWithdrawFeeSync` -/

private theorem terminalWrites32_preserves_key
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize)
    (l4 out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hW : terminalWrites32 accounts layout lane verified image created l4 = .ok (.Ok (), out))
    (st : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (hExcl : ∀ (la pa ma : solana_account_info.AccountInfo) (pi : Usize),
      Slice.index_usize accounts 2#usize = .ok la →
      (pi.val = 3 ∨ pi.val = 4) →
      Slice.index_usize accounts pi = .ok pa →
      Slice.index_usize accounts layout.marker_index = .ok ma →
      la.key ≠ key ∧ pa.key ≠ key ∧ ma.key ≠ key)
    (hPageIdx : ∀ (la : solana_account_info.AccountInfo) (pi : Usize) (pw : pair_forest.RootPageWriteV1) (pe : error.PoolV1ProgramError),
      Slice.index_usize accounts 2#usize = .ok la →
      ∀ pv, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok pv →
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root pv.verified_afterstate = .ok (pi, pw, pe) →
      pi.val = 3 ∨ pi.val = 4) :
    fold32 u s v w lamportPost st out key = fold32 u s v w lamportPost st l4 key := by
  obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW
  rw [hOutEq, fold32_append, fold32_map_liftEntry30]
  generalize fold32 u s v w lamportPost st l4 = st4
  have hAllW : ∀ e ∈ w30, ∃ a lo hi b ans, e = .WRITE a lo hi b ans ∧ a.key ≠ key := by
    unfold terminalWrites at hW30
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hW30
    obtain ⟨la, hla, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨pv, hpv, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨⟨pi, pw, pe⟩, hpw, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨pa, hpa, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨ma, hma, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨hLaNe, hPaNe, hMaNe⟩ := hExcl la pa ma pi hla (hPageIdx la pi pw pe hla pv hpv hpw) hpa hma
    obtain ⟨r0, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    cases r0 with
    | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
    | Ok _ =>
      obtain ⟨r1, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
      cases r1 with
      | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
      | Ok _ =>
        obtain ⟨r2, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
        cases r2 with
        | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
        | Ok _ =>
          obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          obtain ⟨b0, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          cases b0 with
          | true =>
            simp only [↓reduceIte] at hW30
            obtain ⟨b1, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hW30
              obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              obtain ⟨b2, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              cases b2 with
              | true =>
                simp only [↓reduceIte] at hW30
                obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                obtain ⟨r3, lA, hWLa, hW30⟩ := bind_trace30_inv _ _ _ _ _ hW30
                cases r3 with
                | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
                | Ok u3 =>
                  cases u3
                  have hLA := write_emit_inv _ _ _ _ _ _ hWLa
                  obtain ⟨r4, lB, hWPa, hW30⟩ := bind_trace30_inv _ _ _ _ _ hW30
                  cases r4 with
                  | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
                  | Ok u4 =>
                    cases u4
                    obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                    have hLB := write_emit_inv _ _ _ _ _ _ hW30
                    intro e he
                    rw [hLB] at he
                    rcases List.mem_append.mp he with hInB | hMa
                    · rcases rootWrites_only_page pa pw lA lB hWPa e hInB with hInA | ⟨_, _, _, hEq⟩
                      · rw [hLA] at hInA
                        simp only [List.nil_append, List.mem_singleton] at hInA
                        exact ⟨la, _, _, _, _, hInA, hLaNe⟩
                      · exact ⟨pa, _, _, _, _, hEq, hPaNe⟩
                    · simp only [List.mem_singleton] at hMa
                      exact ⟨ma, _, _, _, _, hMa, hMaNe⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hW30
                obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hW30
              obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hW30
            obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
            simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
  clear hW hW30 hOutEq hExcl hPageIdx
  induction w30 generalizing st4 with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, lo, hi, b, ans, hEq, hNe⟩ := hAllW e List.mem_cons_self
    subst hEq
    have hStep : @effect processor.SolanaPoolCpiRuntimeV1 u s v w st4 (.WRITE a lo hi b ans) key = st4 key :=
      writeFrame a lo hi b st4 key hNe
    have hNext := ih (@effect processor.SolanaPoolCpiRuntimeV1 u s v w st4 (.WRITE a lo hi b ans))
      (fun x hx => hAllW x (List.mem_cons_of_mem _ hx))
    simpa only [fold, List.foldl_cons, hStep] using hNext

/-- **R4 FIELD 1 (`hWithdrawSync`) PROVED AS A THEOREM FROM `RuntimeFaithfulPool33`**! -/
theorem faithful33_withdraw_sync
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc destAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (wplan : vault.NativeWithdrawalTransferPlanV1)
    (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hW : inputs.withdrawal = true)
    (hNoF : inputs.has_fee = false)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hDest : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc)
    (hTr : account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()))
    (hVaultKey : vaultAcc.key = vaultKey) :
    root.post vaultKey = b.lamportPost vaultAcc destAcc wplan.amount root.pre vaultKey := by
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  obtain ⟨clock, rent', _, hRent', hRun⟩ :=
    processTraceAt7_terminal_of_magic env program_id accounts instruction_data log hLog hMagic
  have hRentEq : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent))
  subst rent'
  obtain ⟨inputs', layout', ready, plan, feePlan, created, r1, r2, verified, host1, master', image,
    l1, l2, l3, l4, hLoad', hp32, hv32, hMaster', hs32, hf32, _, hw32⟩ :=
    run32_stages solana program_id accounts instruction_data clock.slot rent () () log hRun
  have hInEq : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad))
  subst inputs'
  have hMEq : master' = masterAcc := Result.ok_injective (hMaster'.symm.trans hMaster)
  subst master'
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, isNatP, ma, payer, sysAcc, planned, hMasterP, hNatP, hma, hpayer, _, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨masterP2, isNatP2, hMasterP2, hNatP2, _, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay'⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  have : isNatL = true := Result.ok_injective (hNatL.symm.trans hNat); subst isNatL
  have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat); subst isNatP
  have : isNatP2 = true := Result.ok_injective (hNatP2.symm.trans hNat); subst isNatP2
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  have : masterP2 = masterAcc := Result.ok_injective (hMasterP2.symm.trans hMaster); subst masterP2
  have : layout' = layout := core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay)); subst layout'
  have : plan = some (.Native wplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanW.symm.trans hWPlan)); subst plan
  have hFeeNone : feePlan = none := by
    unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
    rw [hNoF] at hPlanF; simp only [Bool.false_eq_true, ↓reduceIte] at hPlanF
    exact (core.result.Result.Ok.inj (Result.ok_injective hPlanF)).symm
  subst feePlan
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee true inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame b.clone b.createMeta b.allocateMeta b.assignMeta b.transferMeta
      b.createExecute b.createBoundary b.s b.u b.unsignedFrame b.signedFrame b.createFrame
      b.v b.w root.pre () r1 pre program_id masterAcc ma payer sysAcc (terminalMarkerSeeds inputs)
      planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact verifier_fold b.metas b.invoke b.verifierBoundary b.u b.s b.v b.w b.verifierFrame
      (fold32 b.u b.s b.v b.w b.lamportPost root.pre l1) program_id accounts inputs layout
      clock.slot () host1 verified [] l2_30 hv30
  have hTs1Val : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 := by
    exact usize_wrapping_add_small layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)
  have hSt2V : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultAcc.key = root.pre vaultAcc.key := by
    rw [hL2Eq]
    exact hL1Frame _ (unique _ _ vaultAcc payer hVault hpayer (by omega))
      (unique _ _ vaultAcc ma hVault hma (by omega))
  have hSt2D : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 destAcc.key = root.pre destAcc.key := by
    rw [hL2Eq]
    exact hL1Frame _ (unique _ _ destAcc payer hDest hpayer (by omega))
      (unique _ _ destAcc ma hDest hma (by omega))
  obtain ⟨_, va, da, hva, hda, _, hl3⟩ :=
    settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start wplan l2 l3 hs32
  have : va = vaultAcc := Result.ok_injective (hva.symm.trans hVault); subst va
  have : da = destAcc := Result.ok_injective (hda.symm.trans hDest); subst da
  obtain ⟨_, hl4⟩ := hf32
  have hPostEq : root.post vaultAcc.key = fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultAcc.key := by
    rw [hEnd]
    have hW := terminalWrites32_preserves_key (u := b.u) (s := b.s) (v := b.v) (lamportPost := b.lamportPost)
      b.writeFrame accounts layout inputs.lane verified image created
      l4 log hw32 root.pre vaultAcc.key
      (fun la pa ma' pi hla hpi hpa hma' =>
        ⟨unique 2#usize layout.token_start la vaultAcc hla hVault (by change (2 : Nat) ≠ layout.token_start.val; omega),
         unique pi layout.token_start pa vaultAcc hpa hVault (by omega),
         unique layout.marker_index layout.token_start ma' vaultAcc hma' hVault (by omega)⟩)
      (fun la pi pw pe _ _ _ htp =>
        (terminal_page_index_source program_id accounts inputs.lane inputs.withdrawal inputs.has_fee
          true inputs.hints layout hLay la.key _ pi pw pe htp).1)
    rw [hW, hl4]
  obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
    plan_withdrawal_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints true rent wplan hWPlan
  have : va' = vaultAcc := Result.ok_injective (hva'.symm.trans hVault); subst va'
  have : da' = destAcc := Result.ok_injective (hda'.symm.trans hDest); subst da'
  have hPreV : (root.pre vaultAcc.key).copied_lamports = wplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLam
  have hPreD : (root.pre destAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ destAcc _ hDest hDLam
  have hSubPre : wplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSub
  have hAddPre : (root.pre destAcc.key).copied_lamports.val + wplan.amount.val < 2 ^ 64 := by rw [hPreD]; exact hAdd
  have hEff2 := b.lamportBoundary vaultAcc destAcc wplan.amount
    (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) hNe
    (by rw [hSt2V]; exact hSubPre) (by rw [hSt2D]; exact hAddPre) hTr
  have hEff0 := b.lamportBoundary vaultAcc destAcc wplan.amount root.pre hNe hSubPre hAddPre hTr
  subst hVaultKey
  rw [hPostEq, hl3, fold32_append]
  change b.lamportPost vaultAcc destAcc wplan.amount (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) vaultAcc.key =
    b.lamportPost vaultAcc destAcc wplan.amount root.pre vaultAcc.key
  apply accountCopyV1_ext
  · rw [hEff2.2.2.1, hSt2V, hEff0.2.2.1]
  · have h1 := hEff2.1; rw [hSt2V] at h1; have h2 := hEff0.1; omega
  · rw [hEff2.2.2.2.1, hSt2V, hEff0.2.2.2.1]

/-- **R4 FIELD 2 (`hTransferFeeSync`) PROVED AS A THEOREM FROM `RuntimeFaithfulPool33`**! -/
theorem faithful33_transfer_fee_sync
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc payAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (fplan : vault.NativeWithdrawalTransferPlanV1)
    (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hNoW : inputs.withdrawal = false)
    (hHasF : inputs.has_fee = true)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hPay : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payAcc)
    (hTr : account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()))
    (hVaultKey : vaultAcc.key = vaultKey) :
    root.post vaultKey = b.lamportPost vaultAcc payAcc fplan.amount root.pre vaultKey := by
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  obtain ⟨clock, rent', _, hRent', hRun⟩ :=
    processTraceAt7_terminal_of_magic env program_id accounts instruction_data log hLog hMagic
  have : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent)); subst rent'
  obtain ⟨inputs', layout', ready, plan, feePlan, created, r1, r2, verified, host1, master', image,
    l1, l2, l3, l4, hLoad', hp32, hv32, hMaster', hs32, hf32, _, hw32⟩ :=
    run32_stages solana program_id accounts instruction_data clock.slot rent () () log hRun
  have : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad)); subst inputs'
  have : master' = masterAcc := Result.ok_injective (hMaster'.symm.trans hMaster); subst master'
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, isNatP, ma, payer, sysAcc, planned, hMasterP, hNatP, hma, hpayer, _, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨masterP2, isNatP2, hMasterP2, hNatP2, _, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay'⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  have : isNatL = true := Result.ok_injective (hNatL.symm.trans hNat); subst isNatL
  have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat); subst isNatP
  have : isNatP2 = true := Result.ok_injective (hNatP2.symm.trans hNat); subst isNatP2
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  have : masterP2 = masterAcc := Result.ok_injective (hMasterP2.symm.trans hMaster); subst masterP2
  have : layout' = layout := core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay)); subst layout'
  have hPlanNone : plan = none := by
    have hFields := load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad
    cases hPub : inputs.request.public with
    | Withdrawal pub =>
      have := (hFields.1 pub hPub).1; rw [hNoW] at this; cases this
    | PrivateTransfer pub =>
      unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
      rw [hPub] at hPlanW
      exact (core.result.Result.Ok.inj (Result.ok_injective hPlanW)).symm
  subst plan
  have : feePlan = some (.Native fplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanF.symm.trans hFPlan)); subst feePlan
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee true inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame b.clone b.createMeta b.allocateMeta b.assignMeta b.transferMeta
      b.createExecute b.createBoundary b.s b.u b.unsignedFrame b.signedFrame b.createFrame
      b.v b.w root.pre () r1 pre program_id masterAcc ma payer sysAcc (terminalMarkerSeeds inputs)
      planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact verifier_fold b.metas b.invoke b.verifierBoundary b.u b.s b.v b.w b.verifierFrame
      (fold32 b.u b.s b.v b.w b.lamportPost root.pre l1) program_id accounts inputs layout
      clock.slot () host1 verified [] l2_30 hv30
  have hTs1Val : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 := by
    exact usize_wrapping_add_small layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)
  obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts masterAcc layout.token_start l2 l3 hs32
  subst l3
  have hSt3V : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultAcc.key = root.pre vaultAcc.key := by
    rw [hL2Eq]
    exact hL1Frame _ (unique _ _ vaultAcc payer hVault hpayer (by omega))
      (unique _ _ vaultAcc ma hVault hma (by omega))
  have hSt3P : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 payAcc.key = root.pre payAcc.key := by
    rw [hL2Eq]
    exact hL1Frame _ (unique _ _ payAcc payer hPay hpayer (by omega))
      (unique _ _ payAcc ma hPay hma (by omega))
  obtain ⟨_, va, pa, hva, hpa, _, hl4⟩ :=
    feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal fplan l2 l4 hf32
  rw [hNoW] at hpa; simp only [Bool.false_eq_true, ↓reduceIte] at hpa
  have : va = vaultAcc := Result.ok_injective (hva.symm.trans hVault); subst va
  have : pa = payAcc := Result.ok_injective (hpa.symm.trans hPay); subst pa
  have hPostEq : root.post vaultAcc.key = fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 vaultAcc.key := by
    rw [hEnd]
    exact terminalWrites32_preserves_key b.writeFrame accounts layout inputs.lane verified image created
      l4 log hw32 root.pre vaultAcc.key
      (fun la pa' ma' pi hla hpi hpa' hma' =>
        ⟨unique 2#usize layout.token_start la vaultAcc hla hVault (by change (2 : Nat) ≠ layout.token_start.val; omega),
         unique pi layout.token_start pa' vaultAcc hpa' hVault (by omega),
         unique layout.marker_index layout.token_start ma' vaultAcc hma' hVault (by omega)⟩)
      (fun la pi pw pe _ _ _ htp =>
        (terminal_page_index_source program_id accounts inputs.lane inputs.withdrawal inputs.has_fee
          true inputs.hints layout hLay la.key _ pi pw pe htp).1)
  obtain ⟨_, _, va', pa', hva', hpa', hNe, hPLam, hAdd, hVLam, hSub⟩ :=
    plan_fee_after_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true none fplan rent hPlanW hFPlan
  rw [hNoW] at hpa'; simp only [Bool.false_eq_true, ↓reduceIte] at hpa'
  have : va' = vaultAcc := Result.ok_injective (hva'.symm.trans hVault); subst va'
  have : pa' = payAcc := Result.ok_injective (hpa'.symm.trans hPay); subst pa'
  have hPreV : (root.pre vaultAcc.key).copied_lamports = fplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLam
  have hPreP : (root.pre payAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ payAcc _ hPay hPLam
  have hSubPre : fplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSub
  have hAddPre : (root.pre payAcc.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by rw [hPreP]; exact hAdd
  have hEff2 := b.lamportBoundary vaultAcc payAcc fplan.amount
    (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) hNe
    (by rw [hSt3V]; exact hSubPre) (by rw [hSt3P]; exact hAddPre) hTr
  have hEff0 := b.lamportBoundary vaultAcc payAcc fplan.amount root.pre hNe hSubPre hAddPre hTr
  subst hVaultKey
  rw [hPostEq, hl4, fold32_append]
  change b.lamportPost vaultAcc payAcc fplan.amount (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) vaultAcc.key =
    b.lamportPost vaultAcc payAcc fplan.amount root.pre vaultAcc.key
  apply accountCopyV1_ext
  · rw [hEff2.2.2.1, hSt3V, hEff0.2.2.1]
  · have h1 := hEff2.1; rw [hSt3V] at h1; have h2 := hEff0.1; omega
  · rw [hEff2.2.2.2.1, hSt3V, hEff0.2.2.2.1]

/-- **R4 FIELD 3 (`hWithdrawFeeSync`) PROVED AS A THEOREM FROM `RuntimeFaithfulPool33`**
(including vacuous discharge of the Finding 3.3 alias-overflow guard via `unique_accounts_disjoint`)! -/
theorem faithful33_withdraw_fee_sync
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1)
    (masterAcc vaultAcc destAcc payAcc : solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (wplan fplan : vault.NativeWithdrawalTransferPlanV1)
    (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8)
    (hRent : env.rent = .ok (.Ok rent))
    (hLoad : pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hNat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hW : inputs.withdrawal = true)
    (hHasF : inputs.has_fee = true)
    (hLay : pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout))
    (hWPlan : pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))))
    (hFPlan : pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))))
    (hVault : Slice.index_usize accounts layout.token_start = .ok vaultAcc)
    (hDest : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc)
    (hPay : Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payAcc)
    (hTrW : account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()))
    (hTrF : account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()))
    (hVaultKey : vaultAcc.key = vaultKey) :
    (destAcc.key = payAcc.key →
      (root.pre payAcc.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
    root.post vaultKey = b.lamportPost vaultAcc payAcc fplan.amount
      (b.lamportPost vaultAcc destAcc wplan.amount root.pre) vaultKey := by
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  obtain ⟨clock, rent', _, hRent', hRun⟩ :=
    processTraceAt7_terminal_of_magic env program_id accounts instruction_data log hLog hMagic
  have : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent)); subst rent'
  obtain ⟨inputs', layout', ready, plan, feePlan, created, r1, r2, verified, host1, master', image,
    l1, l2, l3, l4, hLoad', hp32, hv32, hMaster', hs32, hf32, _, hw32⟩ :=
    run32_stages solana program_id accounts instruction_data clock.slot rent () () log hRun
  have : inputs' = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad'.symm.trans hLoad)); subst inputs'
  have : master' = masterAcc := Result.ok_injective (hMaster'.symm.trans hMaster); subst master'
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, isNatP, ma, payer, sysAcc, planned, hMasterP, hNatP, hma, hpayer, _, hPlanW, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨masterP2, isNatP2, hMasterP2, hNatP2, _, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay'⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout' ready plan feePlan created hprep
  have : isNatL = true := Result.ok_injective (hNatL.symm.trans hNat); subst isNatL
  have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat); subst isNatP
  have : isNatP2 = true := Result.ok_injective (hNatP2.symm.trans hNat); subst isNatP2
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  have : masterP2 = masterAcc := Result.ok_injective (hMasterP2.symm.trans hMaster); subst masterP2
  have : layout' = layout := core.result.Result.Ok.inj (Result.ok_injective (hLay'.symm.trans hLay)); subst layout'
  have : plan = some (.Native wplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanW.symm.trans hWPlan)); subst plan
  have : feePlan = some (.Native fplan) := core.result.Result.Ok.inj (Result.ok_injective (hPlanF.symm.trans hFPlan)); subst feePlan
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee true inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hTs1Val : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 := by
    exact usize_wrapping_add_small layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)
  have hTs2Val : (Std.Usize.wrapping_add layout.token_start 2#usize).val = layout.token_start.val + 2 := by
    exact usize_wrapping_add_small layout.token_start 2#usize (by change layout.token_start.val + 2 < 2 ^ 32; omega)
  have hDestNePay : destAcc.key ≠ payAcc.key := unique _ _ destAcc payAcc hDest hPay (by omega)
  have hVaultNePay : vaultAcc.key ≠ payAcc.key := unique _ _ vaultAcc payAcc hVault hPay (by omega)
  refine ⟨fun hEq => False.elim (hDestNePay hEq), ?_⟩
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame b.clone b.createMeta b.allocateMeta b.assignMeta b.transferMeta
      b.createExecute b.createBoundary b.s b.u b.unsignedFrame b.signedFrame b.createFrame
      b.v b.w root.pre () r1 pre program_id masterAcc ma payer sysAcc (terminalMarkerSeeds inputs)
      planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact verifier_fold b.metas b.invoke b.verifierBoundary b.u b.s b.v b.w b.verifierFrame
      (fold32 b.u b.s b.v b.w b.lamportPost root.pre l1) program_id accounts inputs layout
      clock.slot () host1 verified [] l2_30 hv30
  have hSt2V : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultAcc.key = root.pre vaultAcc.key := by
    rw [hL2Eq]; exact hL1Frame _ (unique _ _ vaultAcc payer hVault hpayer (by omega)) (unique _ _ vaultAcc ma hVault hma (by omega))
  have hSt2D : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 destAcc.key = root.pre destAcc.key := by
    rw [hL2Eq]; exact hL1Frame _ (unique _ _ destAcc payer hDest hpayer (by omega)) (unique _ _ destAcc ma hDest hma (by omega))
  have hSt2P : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 payAcc.key = root.pre payAcc.key := by
    rw [hL2Eq]; exact hL1Frame _ (unique _ _ payAcc payer hPay hpayer (by omega)) (unique _ _ payAcc ma hPay hma (by omega))
  obtain ⟨_, va1, da1, hva1, hda1, _, hl3⟩ :=
    settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start wplan l2 l3 hs32
  have : va1 = vaultAcc := Result.ok_injective (hva1.symm.trans hVault); subst va1
  have : da1 = destAcc := Result.ok_injective (hda1.symm.trans hDest); subst da1
  obtain ⟨_, va2, pa2, hva2, hpa2, _, hl4⟩ :=
    feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal fplan l3 l4 hf32
  rw [hW] at hpa2; simp only [↓reduceIte] at hpa2
  have : va2 = vaultAcc := Result.ok_injective (hva2.symm.trans hVault); subst va2
  have : pa2 = payAcc := Result.ok_injective (hpa2.symm.trans hPay); subst pa2
  have hPostEq : root.post vaultAcc.key = fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 vaultAcc.key := by
    rw [hEnd]
    exact terminalWrites32_preserves_key b.writeFrame accounts layout inputs.lane verified image created
      l4 log hw32 root.pre vaultAcc.key
      (fun la pa' ma' pi hla hpi hpa' hma' =>
        ⟨unique 2#usize layout.token_start la vaultAcc hla hVault (by change (2 : Nat) ≠ layout.token_start.val; omega),
         unique pi layout.token_start pa' vaultAcc hpa' hVault (by omega),
         unique layout.marker_index layout.token_start ma' vaultAcc hma' hVault (by omega)⟩)
      (fun la pi pw pe _ _ _ htp =>
        (terminal_page_index_source program_id accounts inputs.lane inputs.withdrawal inputs.has_fee
          true inputs.hints layout hLay la.key _ pi pw pe htp).1)
  obtain ⟨_, vaW, daW, hvaW, hdaW, hNeW, hVLamW, hDLamW, hSubW, hAddW⟩ :=
    plan_withdrawal_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints true rent wplan hWPlan
  have : vaW = vaultAcc := Result.ok_injective (hvaW.symm.trans hVault); subst vaW
  have : daW = destAcc := Result.ok_injective (hdaW.symm.trans hDest); subst daW
  obtain ⟨_, _, vaF, paF, hvaF, hpaF, hNeF, hPLamF, hAddF, vbF, hVLamF, hSumLe⟩ :=
    plan_fee_after_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
      layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true (some (.Native wplan)) fplan rent hWPlan hFPlan
  rw [hW] at hpaF; simp only [↓reduceIte] at hpaF
  have : vaF = vaultAcc := Result.ok_injective (hvaF.symm.trans hVault); subst vaF
  have : paF = payAcc := Result.ok_injective (hpaF.symm.trans hPay); subst paF
  have hPreV : (root.pre vaultAcc.key).copied_lamports = wplan.vault_before :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLamW
  have hPreVF : (root.pre vaultAcc.key).copied_lamports = vbF :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc _ hVault hVLamF
  have hPreD : (root.pre destAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ destAcc _ hDest hDLamW
  have hPreP : (root.pre payAcc.key).copied_lamports = _ :=
    faithful33_before_sync b.entryLamports b.lamportsCarried _ payAcc _ hPay hPLamF
  have hSubWPre : wplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by rw [hPreV]; exact hSubW
  have hAddWPre : (root.pre destAcc.key).copied_lamports.val + wplan.amount.val < 2 ^ 64 := by rw [hPreD]; exact hAddW
  have hSumPre : wplan.amount.val + fplan.amount.val ≤ (root.pre vaultAcc.key).copied_lamports.val := by
    rw [hPreVF]; exact hSumLe
  have hAddFPre : (root.pre payAcc.key).copied_lamports.val + fplan.amount.val < 2 ^ 64 := by rw [hPreP]; exact hAddF
  set st2 := fold32 b.u b.s b.v b.w b.lamportPost root.pre l2
  set st3 := b.lamportPost vaultAcc destAcc wplan.amount st2
  set st3Ref := b.lamportPost vaultAcc destAcc wplan.amount root.pre
  have hEffW2 := b.lamportBoundary vaultAcc destAcc wplan.amount st2 hNeW
    (by rw [hSt2V]; exact hSubWPre) (by rw [hSt2D]; exact hAddWPre) hTrW
  have hEffW0 := b.lamportBoundary vaultAcc destAcc wplan.amount root.pre hNeW hSubWPre hAddWPre hTrW
  have hSt3VEq : st3 vaultAcc.key = st3Ref vaultAcc.key := by
    apply accountCopyV1_ext
    · exact (hEffW2.2.2.1.trans (by rw [hSt2V])).trans hEffW0.2.2.1.symm
    · have h1 := hEffW2.1; rw [hSt2V] at h1; have h2 := hEffW0.1
      change (b.lamportPost vaultAcc destAcc wplan.amount st2 vaultAcc.key).copied_lamports.val =
        (b.lamportPost vaultAcc destAcc wplan.amount root.pre vaultAcc.key).copied_lamports.val
      omega
    · exact (hEffW2.2.2.2.1.trans (by rw [hSt2V])).trans hEffW0.2.2.2.1.symm
  have hSt3PEq : st3 payAcc.key = root.pre payAcc.key := by
    exact (hEffW2.2.2.2.2.2.2 payAcc.key (Ne.symm hVaultNePay) (Ne.symm hDestNePay)).trans hSt2P
  have hSt3RefPEq : st3Ref payAcc.key = root.pre payAcc.key :=
    hEffW0.2.2.2.2.2.2 payAcc.key (Ne.symm hVaultNePay) (Ne.symm hDestNePay)
  have hSubFRef : fplan.amount.val ≤ (st3Ref vaultAcc.key).copied_lamports.val := by
    have hW0 := hEffW0.1
    change fplan.amount.val ≤ (b.lamportPost vaultAcc destAcc wplan.amount root.pre vaultAcc.key).copied_lamports.val
    omega
  have hEffF3 := b.lamportBoundary vaultAcc payAcc fplan.amount st3 hNeF
    (by rw [hSt3VEq]; exact hSubFRef) (by rw [hSt3PEq]; exact hAddFPre) hTrF
  have hEffF0 := b.lamportBoundary vaultAcc payAcc fplan.amount st3Ref hNeF
    hSubFRef (by rw [hSt3RefPEq]; exact hAddFPre) hTrF
  subst hVaultKey
  rw [hPostEq, hl4, fold32_append, hl3, fold32_append]
  change b.lamportPost vaultAcc payAcc fplan.amount st3 vaultAcc.key =
    b.lamportPost vaultAcc payAcc fplan.amount st3Ref vaultAcc.key
  apply accountCopyV1_ext
  · rw [hEffF3.2.2.1, hSt3VEq, hEffF0.2.2.1]
  · have h1 := hEffF3.1; rw [hSt3VEq] at h1; have h2 := hEffF0.1; omega
  · rw [hEffF3.2.2.2.1, hSt3VEq, hEffF0.2.2.2.1]

/-! ## 6. Deposit (`AS8D`) `fold32` Projections — With & Without `UnsignedCopyTwoVaultReadback` -/

/-- **WITHOUT `UnsignedCopyTwoVaultReadback`**: `RuntimeFaithfulPool33` + adopted
`PoolCpiOwnerWriteRow` + adopted `poolFrame12` STILL proves that ANY successful `AS8D` deposit
preserves `NativeVaultShape` and NEVER debits `vaultKey`! -/
theorem faithful33_deposit_nondebiting_without_readback
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8) :
    NonDebitingVaultTransition program_id vaultKey root.pre root.post := by
  intro hShape
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  obtain ⟨rent, log30, _, hDep, hMap⟩ :=
    processTraceAt7_deposit_of_magic env program_id accounts instruction_data log hLog hMagic
  rw [hEnd, hMap, fold32_map_liftEntry30]
  have hPoolNeSysAll : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → program_id ≠ sys :=
    fun sys hSys => by
      have : sys = b.system := Result.ok_injective (hSys.symm.trans b.systemId)
      subst this; exact b.hPoolNeSys
  obtain ⟨hCpis, hNoVer⟩ := deposit_cpis_foreign b.builders program_id b.token hPoolNeSysAll
    b.hPoolNeTok b.tokenId solana accounts instruction_data rent () () log30 hDep
  exact fold_foreign_preserves_vault_nondebiting program_id vaultKey
    b.u b.s b.v b.w b.ownerRow b.writeFrame root.pre log30 hCpis hNoVer
    (depositTrace_writes_ne_vault b.eqRow b.entryOwner b.borrowCarried b.entryData hShape
      solana instruction_data rent () () log30 hDep)
    hShape

/-- **R4 FIELD 4 (`hDepositSync`) PROVED AS A THEOREM FROM `RuntimeFaithfulPool33`**
(using `EntryLamports` + `PoolLamportsCarried` for `vault_before`, and explicit
`UnsignedCopyTwoVaultReadback` for unsigned `invoke_copy_two_v1` post-state read-back)! -/
theorem faithful33_deposit_sync
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (rent : solana_rent.Rent)
    (inputs : pair_forest.DepositInputsV1)
    (plan1 : vault.NativeDepositTransferPlanV1)
    (infos : Array solana_account_info.AccountInfo 3#usize)
    (source_after vault_after : account_write.AccountCopyV1)
    (hMagic : HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8)
    (hRent : env.rent = .ok (.Ok rent))
    (hRun : NativeDepositForwardRun solana program_id accounts instruction_data rent ()
      inputs plan1 infos source_after vault_after ())
    (hVaultKey : plan1.vault = vaultKey) :
    (root.pre vaultKey).copied_lamports = plan1.vault_before ∧
    root.post vaultKey = vault_after := by
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  obtain ⟨rent', log30, hRent', hDep, hMap⟩ :=
    processTraceAt7_deposit_of_magic env program_id accounts instruction_data log hLog hMagic
  have : rent' = rent := core.result.Result.Ok.inj (Result.ok_injective (hRent'.symm.trans hRent)); subst rent'
  have hWritesNe := depositTrace_writes_ne_vault b.eqRow b.entryOwner b.borrowCarried b.entryData hShape
    solana instruction_data rent () () log30 hDep
  obtain ⟨laneAcc, curPage, mode, token_start, expected_accounts, plan0, wi, cr, upd,
    rt1, native_accounts, hLoad, hLane, hCur, hNat, hMode, hPlan0, hPrep, hAdj, hSlice, hExact, hInvoke⟩ := hRun
  have hBeforeEq : (root.pre vaultKey).copied_lamports = plan1.vault_before := by
    have hKeep : plan1.vault = plan0.vault ∧ plan1.vault_before = plan0.vault_before := by
      unfold pair_forest.adjust_deposit_transfer_plan_v1 at hAdj
      cases upd with
      | none =>
        have hE := core.result.Result.Ok.inj (Result.ok_injective hAdj)
        injection hE with hN; rw [← hN]; exact ⟨rfl, rfl⟩
      | some uLam =>
        simp only at hAdj
        obtain ⟨o, _, hAdj⟩ := bind_ok_inv _ _ _ hAdj
        cases o with
        | none => obtain ⟨_, _, hAdj⟩ := bind_ok_inv _ _ _ hAdj; cases Result.ok_injective hAdj
        | some _ =>
          have hE := core.result.Result.Ok.inj (Result.ok_injective hAdj)
          injection hE with hN; rw [← hN]; exact ⟨rfl, rfl⟩
    have hFromPlan0 : ∃ poolKey natAccs,
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
          accounts { start := token_start, «end» := Std.Usize.wrapping_add token_start 3#usize } = .ok natAccs ∧
        vault.plan_native_deposit_transfer_from_identity_v1 program_id poolKey
          inputs.master.identity natAccs inputs.amount rent = .ok (.Ok plan0) := by
      unfold pair_forest.plan_deposit_transfer_v1 at hPlan0
      simp only [↓reduceIte] at hPlan0
      obtain ⟨r0, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
      obtain ⟨cf0, hcf0, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
      cases r0 with
      | Err e =>
        have : cf0 = .Break (.Err e) := Result.ok_injective hcf0.symm; subst cf0
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hPlan0
        obtain ⟨_, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0; cases Result.ok_injective hPlan0
      | Ok u0 =>
        cases u0; have : cf0 = .Continue () := Result.ok_injective hcf0.symm; subst cf0
        obtain ⟨r1, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
        obtain ⟨cf1, hcf1, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
        cases r1 with
        | Err e =>
          have : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm; subst cf1
          unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hPlan0
          obtain ⟨_, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0; cases Result.ok_injective hPlan0
        | Ok u1 =>
          cases u1; have : cf1 = .Continue () := Result.ok_injective hcf1.symm; subst cf1
          obtain ⟨end3, hEnd3, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
          have : end3 = Std.Usize.wrapping_add token_start 3#usize := Result.ok_injective hEnd3.symm; subst end3
          obtain ⟨natAccs, hNatAccs, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
          obtain ⟨mAcc, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
          obtain ⟨rP, hrP, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
          obtain ⟨cfP, hcfP, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0
          cases rP with
          | Err e =>
            have : cfP = .Break (.Err e) := Result.ok_injective hcfP.symm; subst cfP
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hPlan0
            obtain ⟨_, _, hPlan0⟩ := bind_ok_inv _ _ _ hPlan0; cases Result.ok_injective hPlan0
          | Ok np =>
            have : cfP = .Continue np := Result.ok_injective hcfP.symm; subst cfP
            have hEq := core.result.Result.Ok.inj (Result.ok_injective hPlan0)
            injection hEq with hN; rw [← hN]
            exact ⟨mAcc.key, natAccs, hNatAccs, hrP⟩
    obtain ⟨poolKey, natAccs, hNatAccs, hrP⟩ := hFromPlan0
    have hVBounds : ∃ va, Slice.index_usize natAccs 1#usize = .ok va ∧
        va.key = plan0.vault ∧
        solana_account_info.AccountInfo.impl.lamports va = .ok plan0.vault_before := by
      unfold vault.plan_native_deposit_transfer_from_identity_v1 at hrP
      obtain ⟨⟨r3, _⟩, hr3, hrP⟩ := bind_ok_inv _ _ _ hrP
      cases r3 with
      | Err _ => cases Result.ok_injective hrP
      | Ok three =>
        obtain ⟨va1, hva1, hThree1⟩ : ∃ va1, Slice.index_usize natAccs 1#usize = .ok va1 ∧
            Array.index_usize three 1#usize = .ok va1 := by
          unfold vault.exact_three_native_deposit_accounts at hr3
          trace_steps hr3
          all_goals
            have hEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hr3))
            rw [← hEq]
            exact ⟨_, by assumption, rfl⟩
        obtain ⟨_, _, hrP⟩ := bind_ok_inv _ _ _ hrP
        obtain ⟨ai1, hai1, hrP⟩ := bind_ok_inv _ _ _ hrP
        have : ai1 = va1 := Result.ok_injective (hai1.symm.trans hThree1); subst ai1
        trace_steps hrP
        all_goals
          have hOk := core.result.Result.Ok.inj (Result.ok_injective hrP)
          cases hOk
          exact ⟨va1, hva1, rfl, by assumption⟩
    obtain ⟨va, hVaIdx, hVaKey, hVaLam⟩ := hVBounds
    obtain ⟨_, hAccIdx⟩ := range_account_index accounts natAccs token_start _ 1#usize va hNatAccs hVaIdx
    have hLam := faithful33_before_sync b.entryLamports b.lamportsCarried _ va plan0.vault_before hAccIdx hVaLam
    rw [← hVaultKey, hKeep.1, hKeep.2, ← hVaKey]; exact hLam
  refine ⟨hBeforeEq, ?_⟩
  unfold depositTrace at hDep
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDep
  obtain ⟨r0, hr0, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : r0 = .Ok inputs := Result.ok_injective (hr0.symm.trans hLoad); subst r0
  obtain ⟨la, hla, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : la = laneAcc := Result.ok_injective (hla.symm.trans hLane); subst la
  obtain ⟨cp, hcp, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : cp = curPage := Result.ok_injective (hcp.symm.trans hCur); subst cp
  obtain ⟨isNat, hnat, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : isNat = true := Result.ok_injective (hnat.symm.trans hNat); subst isNat
  obtain ⟨r1, hr1, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : r1 = .Ok (mode, token_start, expected_accounts) := Result.ok_injective (hr1.symm.trans hMode); subst r1
  obtain ⟨r2, hr2, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : r2 = .Ok (.Native plan0) := Result.ok_injective (hr2.symm.trans hPlan0); subst r2
  obtain ⟨⟨r3, rt1'⟩, l1, hPrepTr, hDep⟩ := bind_trace30_inv _ _ _ _ _ hDep
  unfold prepare_deposit_writable_page_v1Trace at hPrepTr
  obtain ⟨pre, hPrepLog, hL1Eq⟩ := collect_inv _ Entry.pool [] l1 _ rt1' hPrepTr
  simp only [List.nil_append] at hL1Eq
  have hPrepProj := proj_trace30_ok (prepare_deposit_writable_page_v1Trace_simulation
    solana program_id accounts laneAcc curPage mode true token_start rent () []) hPrepTr
  have hR3Eq : (r3, rt1') = (.Ok (wi, cr, upd), rt1) := Result.ok_injective (hPrepProj.symm.trans hPrep)
  have hr3 : r3 = .Ok (wi, cr, upd) := congrArg Prod.fst hR3Eq
  have hrt1 : rt1' = rt1 := congrArg Prod.snd hR3Eq
  subst r3; subst rt1'; cases rt1
  obtain ⟨r4, hr4, hDep⟩ := bind_plain30_inv _ _ _ _ _ hDep
  have : r4 = .Ok (.Native plan1) := Result.ok_injective (hr4.symm.trans hAdj); subst r4
  obtain ⟨⟨r5, rt2'⟩, l2, hSettleTr, hDep⟩ := bind_trace30_inv _ _ _ _ _ hDep
  cases r5 with
  | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDep; cases congrArg (fun x => x.1.1) (Result.ok_injective hDep)
  | Ok u5 =>
    cases u5
    obtain ⟨r6, l3, hDW, hDep⟩ := bind_trace30_inv _ _ _ _ _ hDep
    simp only [plain, StateT.pure, pure, bind_ok] at hDep
    have hFin := Result.ok_injective hDep
    have hr6 : r6 = .Ok () := congrArg (fun x => x.1.1) hFin
    have hl3 : l3 = log30 := congrArg Prod.snd hFin
    subst r6; subst l3
    unfold settle_deposit_transfer_v1Trace at hSettleTr
    obtain ⟨postCalls, hSettleLog, hL2Eq⟩ := collect_inv _ Entry.pool l1 l2 _ rt2' hSettleTr
    obtain ⟨_, hExact0⟩ := hExact
    have hPostCalls : postCalls = [CallRecord.invoke_copy_two_v1 () () plan1.instruction
        (Array.to_slice infos) 0#usize 1#usize (.Ok (source_after, vault_after))] := by
      unfold pair_forest.settle_deposit_transfer_v1 at hSettleLog
      obtain ⟨end3, hEnd3, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have : end3 = Std.Usize.wrapping_add token_start 3#usize := Result.ok_injective hEnd3.symm; subst end3
      obtain ⟨na, hna, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have : na = native_accounts := Result.ok_injective (hna.symm.trans hSlice); subst na
      obtain ⟨⟨rEx, _⟩, hrEx, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have : rEx = .Ok infos := congrArg Prod.fst (Result.ok_injective (hrEx.symm.trans hExact0)); subst rEx
      obtain ⟨sInf, hsInf, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have : sInf = Array.to_slice infos := Result.ok_injective hsInf.symm; subst sInf
      obtain ⟨⟨rInv, ⟨rtOut, cs⟩⟩, hInvLog, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      dsimp only [logged] at hInvLog
      unfold appendCall at hInvLog
      have hInvCall : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1
          () plan1.instruction (Array.to_slice infos) 0#usize 1#usize =
          .ok (.Ok (source_after, vault_after), ()) := hInvoke
      rw [hInvCall] at hInvLog
      simp only [bind_ok] at hInvLog
      have hInvPair := Result.ok_injective hInvLog
      have hrInv : rInv = .Ok (source_after, vault_after) := (congrArg Prod.fst hInvPair).symm
      have hcs : cs = [CallRecord.invoke_copy_two_v1 () () plan1.instruction
          (Array.to_slice infos) 0#usize 1#usize (.Ok (source_after, vault_after))] :=
        (congrArg (fun x => x.2.2) hInvPair).symm
      rw [hrInv] at hSettleLog
      obtain ⟨cf, hcf, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have hcfEq : cf = .Continue (source_after, vault_after) := Result.ok_injective hcf.symm
      rw [hcfEq] at hSettleLog
      obtain ⟨_, _, hSettleLog⟩ := bind_ok_inv _ _ _ hSettleLog
      have hPostEq : postCalls = cs := (congrArg (fun x => x.2.2) (Result.ok_injective hSettleLog)).symm
      exact hPostEq.trans hcs
    have hDWPres : fold b.u b.s b.v b.w root.pre log30 vaultKey =
        fold b.u b.s b.v b.w root.pre l2 vaultKey := by
      have hTail : ∃ wTail, log30 = l2 ++ wTail ∧
          ∀ e ∈ wTail, ∃ a lo hi b' ans, e = .WRITE a lo hi b' ans := by
        unfold depositWrites at hDW
        dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
        obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
        obtain ⟨⟨_, pageWr, _⟩, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
        obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
        obtain ⟨rll, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
        cases rll with
        | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
        | Ok _ =>
          obtain ⟨rpl, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
          cases rpl with
          | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
          | Ok _ =>
            obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
            obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
            obtain ⟨bL, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
            cases bL with
            | true =>
              simp only [↓reduceIte] at hDW
              obtain ⟨bP, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              cases bP with
              | true =>
                simp only [↓reduceIte] at hDW
                obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                obtain ⟨rW1, lM, hW1, hDW⟩ := bind_trace30_inv _ _ _ _ _ hDW
                cases rW1 with
                | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                | Ok uW1 =>
                  cases uW1
                  have hLM := write_emit_inv _ _ _ _ _ _ hW1
                  cases pageWr with
                  | TwoRootPrefix pfx =>
                    unfold rootWrites at hDW
                    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                    refine ⟨[_, _], by rw [hEnd2, hLM, List.append_assoc]; rfl, ?_⟩
                    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
                  | OneRootPrefix pfx =>
                    unfold rootWrites at hDW
                    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                    refine ⟨[_, _], by rw [hEnd2, hLM, List.append_assoc]; rfl, ?_⟩
                    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                    rcases he with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
                  | AppendOne app =>
                    unfold rootWrites at hDW
                    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDW
                    obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                    obtain ⟨rA, lA, hWA, hDW⟩ := bind_trace30_inv _ _ _ _ _ hDW
                    cases rA with
                    | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
                    | Ok uA =>
                      cases uA
                      have hLA := write_emit_inv _ _ _ _ _ _ hWA
                      obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                      have hEnd2 := write_emit_inv _ _ _ _ _ _ hDW
                      refine ⟨[_, _, _], by rw [hEnd2, hLA, hLM, List.append_assoc, List.append_assoc]; rfl, ?_⟩
                      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hDW
                obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
                simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDW
              obtain ⟨_, _, hDW⟩ := bind_plain30_inv _ _ _ _ _ hDW
              simp only [plain, StateT.pure, pure, bind_ok] at hDW; cases congrArg Prod.fst (Result.ok_injective hDW)
      obtain ⟨wTail, hEqTail, hOnlyW⟩ := hTail
      rw [hEqTail, fold_append]
      generalize fold b.u b.s b.v b.w root.pre l2 = st2
      have hExTail : ∀ e ∈ wTail, ∃ a lo hi b' ans, e = .WRITE a lo hi b' ans ∧ a.key ≠ vaultKey := by
        intro e he
        obtain ⟨a, lo, hi, b', ans, rfl⟩ := hOnlyW e he
        exact ⟨a, lo, hi, b', ans, rfl, hWritesNe a lo hi b' ans (by rw [hEqTail]; exact List.mem_append_right _ he)⟩
      clear hEqTail hOnlyW
      induction wTail generalizing st2 with
      | nil => rfl
      | cons e rest ih =>
        obtain ⟨a, lo, hi, b', ans, rfl, hNe⟩ := hExTail e List.mem_cons_self
        have hStep : @effect processor.SolanaPoolCpiRuntimeV1 b.u b.s b.v b.w st2 (.WRITE a lo hi b' ans) vaultKey = st2 vaultKey :=
          b.writeFrame a lo hi b' st2 vaultKey hNe
        have hNext := ih (@effect processor.SolanaPoolCpiRuntimeV1 b.u b.s b.v b.w st2 (.WRITE a lo hi b' ans))
          (fun x hx => hExTail x (List.mem_cons_of_mem _ hx))
        simpa only [fold, List.foldl_cons, hStep] using hNext
    have hAccWriteInvoke : account_write.invoke_copy_two_v1 plan1.instruction
        (Array.to_slice infos) 0#usize 1#usize = .ok (.Ok (source_after, vault_after)) := by
      have hInv := hInvoke
      unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at hInv
      obtain ⟨rA, hrA, hEndInv⟩ := bind_ok_inv _ _ _ hInv
      have : rA = .Ok (source_after, vault_after) := congrArg Prod.fst (Result.ok_injective hEndInv)
      subst this; exact hrA
    rw [hEnd, hMap, fold32_map_liftEntry30, hDWPres, hL2Eq, hL1Eq, hPostCalls, fold_append]
    simp only [List.map_cons, List.map_nil, fold, List.foldl_cons, List.foldl_nil, effect, poolEffect]
    exact b.hDepositReadback rent inputs laneAcc curPage mode token_start expected_accounts
      (.Native plan0) (.Native plan1) plan1 wi cr upd pre native_accounts infos _ source_after vault_after
      hRent hLoad hLane hCur hNat hMode hPlan0 hPrepLog hAdj rfl hVaultKey hSlice hExact0 hAccWriteInvoke

/-! ## 7. Disjoint Calls (`PoolVaultDisjointCall`): Non-Debiting Preservation + Terminal Exactness -/

private theorem terminal_spl_plan_program_id
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (is_native : Bool) (rent : solana_rent.Rent)
    (sp : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 pool accounts masterAcc master request
      token_start hints is_native rent = .ok (.Ok (some (.Spl sp)))) :
    sp.instruction.program_id = token := by
  unfold pair_forest.plan_terminal_withdrawal_v1 at h
  cases hPub : request.public <;> rw [hPub] at h
  · simp at h
  · cases is_native <;> simp at h
    trace_steps h
    all_goals
      have hWp := core.result.Result.Ok.inj (Result.ok_injective h)
      injection hWp with hWp'; injection hWp' with hSpEq; rw [← hSpEq]
      have hLegacy : ∃ a1 a2 a3 a4 a5 a6,
          vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool a1 a2 a3 a4 a5 a6 = .ok (.Ok _) :=
        ⟨_, _, _, _, _, _, by assumption⟩
      obtain ⟨_, _, _, _, _, _, hLegacy⟩ := hLegacy
      unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hLegacy
      accepted_steps hLegacy
      all_goals
        have hTc := AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8 metas _ _ _ _ _ _ _ _ _ _ (by assumption)
        exact Result.ok_injective (hTc.1.symm.trans tokenId)

private theorem terminal_spl_fee_program_id
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (pool token : solana_pubkey.Pubkey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee is_native : Bool)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1) (rent : solana_rent.Rent)
    (fsp : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 pool accounts masterAcc master request
      token_start hints withdrawal has_fee is_native plan rent = .ok (.Ok (some (.Spl fsp)))) :
    fsp.instruction.program_id = token := by
  have hInner : ∀ (f : vault.LegacyWithdrawalTransferPlanV1),
      pair_forest.plan_terminal_fee_v1 pool accounts masterAcc master request
        token_start hints withdrawal is_native rent = .ok (.Ok (.Spl f)) →
      f.instruction.program_id = token := by
    intro f hf
    unfold pair_forest.plan_terminal_fee_v1 at hf
    cases is_native <;> simp at hf
    trace_steps hf
    all_goals
      have hR := core.result.Result.Ok.inj (Result.ok_injective hf)
      injection hR with hEq; rw [← hEq]
      have hLegacy : ∃ a1 a2 a3 a4 a5 a6,
          vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool a1 a2 a3 a4 a5 a6 = .ok (.Ok _) :=
        ⟨_, _, _, _, _, _, by assumption⟩
      obtain ⟨_, _, _, _, _, _, hLegacy⟩ := hLegacy
      unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at hLegacy
      accepted_steps hLegacy
      all_goals
        have hTc := AspisRefine.Pool.VaultConfig.Prefix8.checked_instruction8 metas _ _ _ _ _ _ _ _ _ _ (by assumption)
        exact Result.ok_injective (hTc.1.symm.trans tokenId)
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  cases has_fee with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      cases plan with
      | none =>
        have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
        injection hEq with hVal; rw [hVal] at hr; exact hInner fsp hr
      | some twpv =>
        cases val with
        | Spl fee =>
          cases twpv with
          | Spl w =>
            obtain ⟨o, _, h⟩ := bind_ok_inv _ _ _ h
            cases o with
            | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | some _ =>
              dsimp only at h
              obtain ⟨o1, _, h⟩ := bind_ok_inv _ _ _ h
              cases o1 with
              | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | some _ =>
                dsimp only at h
                have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
                injection hEq with hVal; injection hVal with hFee
                have hIxEq : fee.instruction = fsp.instruction := by
                  have h1 := congrArg vault.LegacyWithdrawalTransferPlanV1.instruction hFee
                  exact h1
                rw [← hIxEq]; exact hInner fee hr
          | Native _ =>
            have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
            injection hEq with hVal; injection hVal with hFee; rw [hFee] at hr; exact hInner fsp hr
        | Native fee =>
          cases twpv with
          | Spl _ =>
            have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
            injection hEq with hVal; cases hVal
          | Native w =>
            obtain ⟨o, _, h⟩ := bind_ok_inv _ _ _ h
            cases o with
            | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | some _ =>
              dsimp only at h
              obtain ⟨o2, _, h⟩ := bind_ok_inv _ _ _ h
              cases o2 with
              | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | some _ =>
                dsimp only at h
                obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
                split at h
                · obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
                · have hEq := core.result.Result.Ok.inj (Result.ok_injective h)
                  injection hEq with hVal; cases hVal

private theorem settle_spl_withdrawal_calls_ne {R : Type}
    (program_id token : solana_pubkey.Pubkey) (hPoolNeTok : program_id ≠ token)
    (inst : processor.PoolCpiRuntimeV1 R)
    (r1 r2 : R) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (token_start : Usize)
    (sp : vault.LegacyWithdrawalTransferPlanV1) (hSpTok : sp.instruction.program_id = token)
    (post : List (CallRecord R))
    (hsettle : pair_forest.settle_terminal_withdrawal_v1 (logged inst) (r1, []) accounts masterAcc
      token_start (some (.Spl sp)) = .ok (.Ok (), (r2, post))) :
    ∀ c ∈ post, (instruction c).program_id ≠ program_id := by
  unfold pair_forest.settle_terminal_withdrawal_v1 at hsettle
  obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
  obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
  obtain ⟨⟨r, _⟩, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
  cases r with
  | Err _ => cases Result.ok_injective hsettle
  | Ok infos =>
    obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    obtain ⟨⟨r1, ⟨rt1, cs1⟩⟩, hInv, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    dsimp only [logged] at hInv
    unfold appendCall at hInv
    obtain ⟨⟨_, _⟩, _, hInvEq⟩ := bind_ok_inv _ _ _ hInv
    have hCs1 : cs1 = [CallRecord.invoke_signed_copy_two_v1 _ _ sp.instruction _ _ _ _ _] :=
      (congrArg (fun x => x.2.2) (Result.ok_injective hInvEq)).symm
    obtain ⟨cf, hcf, hsettle⟩ := bind_ok_inv _ _ _ hsettle
    cases cf with
    | Break _ =>
      obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
      have hPostEq : post = cs1 := (congrArg (fun x => x.2.2) (Result.ok_injective hsettle)).symm
      rw [hPostEq, hCs1]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      change sp.instruction.program_id ≠ program_id
      rw [hSpTok]; exact Ne.symm hPoolNeTok
    | Continue _ =>
      obtain ⟨_, _, hsettle⟩ := bind_ok_inv _ _ _ hsettle
      have hPostEq : post = cs1 := (congrArg (fun x => x.2.2) (Result.ok_injective hsettle)).symm
      rw [hPostEq, hCs1]
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      change sp.instruction.program_id ≠ program_id
      rw [hSpTok]; exact Ne.symm hPoolNeTok

private theorem terminal_spl_settle_preserves_vault_nondebiting
    {program_id token : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    (ownerRow : PoolCpiOwnerWriteRow program_id u s v)
    (hPoolNeTok : program_id ≠ token)
    (r1 r2 : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (token_start : Usize)
    (sp : vault.LegacyWithdrawalTransferPlanV1)
    (hSpTok : sp.instruction.program_id = token)
    (l2 l3 : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hs32 : settleTrace32 solana r1 accounts masterAcc token_start (some (.Spl sp)) l2 =
      .ok ((.Ok (), r2), l3))
    (st : PhysicalAccountState) (vaultKey : solana_pubkey.Pubkey)
    (hShape : NativeVaultShape program_id (fold32 u s v w lamportPost st l2 vaultKey)) :
    NativeVaultShape program_id (fold32 u s v w lamportPost st l3 vaultKey) ∧
    (fold32 u s v w lamportPost st l2 vaultKey).copied_lamports.val ≤
      (fold32 u s v w lamportPost st l3 vaultKey).copied_lamports.val := by
  obtain ⟨l3_30, hs30, hl3_eq⟩ := liftTrace30_inv _ l2 l3 _ hs32
  unfold settleTrace at hs30
  obtain ⟨post, hsettle, hl3_30⟩ := collect_inv _ Entry.pool [] l3_30 _ r2 hs30
  simp only [List.nil_append] at hl3_30
  have hAllNe := settle_spl_withdrawal_calls_ne program_id token hPoolNeTok solana r1 r2 accounts
    masterAcc token_start sp hSpTok post hsettle
  rw [hl3_eq, fold32_append, fold32_map_liftEntry30, hl3_30]
  generalize fold32 u s v w lamportPost st l2 = st2 at hShape ⊢
  clear hs32 hs30 hl3_eq hl3_30 hsettle
  induction post generalizing st2 with
  | nil => exact ⟨hShape, le_refl _⟩
  | cons c rest ih =>
    have hNe := hAllNe c List.mem_cons_self
    obtain ⟨hU, hS, _⟩ := ownerRow (instruction c) st2 vaultKey hShape.1 hNe
    have hStep : NativeVaultShape program_id (poolEffect u s st2 c vaultKey) ∧
        (st2 vaultKey).copied_lamports.val ≤ (poolEffect u s st2 c vaultKey).copied_lamports.val := by
      cases c with
      | invoke _ _ ix infos _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_copy_v1 _ _ ix infos _ _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed _ _ ix infos seeds _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
    obtain ⟨hNextS, hNextL⟩ := ih (fun x hx => hAllNe x (List.mem_cons_of_mem _ hx))
      (poolEffect u s st2 c) hStep.1
    exact ⟨hNextS, le_trans hStep.2 hNextL⟩

private theorem terminal_spl_fee_preserves_vault_nondebiting
    {program_id token : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    (ownerRow : PoolCpiOwnerWriteRow program_id u s v)
    (hPoolNeTok : program_id ≠ token)
    (r2 r3 : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (token_start : Usize) (withdrawal : Bool)
    (fsp : vault.LegacyWithdrawalTransferPlanV1)
    (hSpTok : fsp.instruction.program_id = token)
    (l3 l4 : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hf32 : feeTrace32 solana r2 accounts masterAcc token_start withdrawal (.Spl fsp) l3 =
      .ok ((.Ok (), r3), l4))
    (st : PhysicalAccountState) (vaultKey : solana_pubkey.Pubkey)
    (hShape : NativeVaultShape program_id (fold32 u s v w lamportPost st l3 vaultKey)) :
    NativeVaultShape program_id (fold32 u s v w lamportPost st l4 vaultKey) ∧
    (fold32 u s v w lamportPost st l3 vaultKey).copied_lamports.val ≤
      (fold32 u s v w lamportPost st l4 vaultKey).copied_lamports.val := by
  obtain ⟨l4_30, hf30, hl4_eq⟩ := liftTrace30_inv _ l3 l4 _ hf32
  unfold feeTrace at hf30
  obtain ⟨post, hfee, hl4_30⟩ := collect_inv _ Entry.pool [] l4_30 _ r3 hf30
  simp only [List.nil_append] at hl4_30
  have hAllNe : ∀ c ∈ post, (instruction c).program_id ≠ program_id := by
    unfold pair_forest.settle_terminal_fee_v1 at hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨⟨_, _⟩, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨⟨_, _⟩, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨⟨_, _⟩, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨⟨_, _⟩, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨_, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨⟨_, _⟩, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    obtain ⟨sSlice, _, hfee⟩ := bind_ok_inv _ _ _ hfee
    exact settle_spl_withdrawal_calls_ne program_id token hPoolNeTok solana r2 r3 sSlice
      masterAcc 0#usize fsp hSpTok post hfee
  rw [hl4_eq, fold32_append, fold32_map_liftEntry30, hl4_30]
  generalize fold32 u s v w lamportPost st l3 = st3 at hShape ⊢
  clear hf32 hf30 hl4_eq hl4_30 hfee
  induction post generalizing st3 with
  | nil => exact ⟨hShape, le_refl _⟩
  | cons c rest ih =>
    have hNe := hAllNe c List.mem_cons_self
    obtain ⟨hU, hS, _⟩ := ownerRow (instruction c) st3 vaultKey hShape.1 hNe
    have hStep : NativeVaultShape program_id (poolEffect u s st3 c vaultKey) ∧
        (st3 vaultKey).copied_lamports.val ≤ (poolEffect u s st3 c vaultKey).copied_lamports.val := by
      cases c with
      | invoke _ _ ix infos _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_copy_v1 _ _ ix infos _ _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => have h := hU infos; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed _ _ ix infos seeds _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => have h := hS infos seeds; dsimp only [instruction] at h; dsimp only [poolEffect]; exact ⟨⟨h.2.1.trans hShape.1, by rw [h.1]; exact hShape.2⟩, h.2.2⟩
    obtain ⟨hNextS, hNextL⟩ := ih (fun x hx => hAllNe x (List.mem_cons_of_mem _ hx))
      (poolEffect u s st3 c) hStep.1
    exact ⟨hNextS, le_trans hStep.2 hNextL⟩

/-- Direct `terminalWrites32` preservation of `vaultKey` under `NativeVaultShape`. -/
private theorem terminalWrites32_preserves_vault
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lamportPost : TransferLamportsPostState}
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id vaultKey : solana_pubkey.Pubkey}
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (image : Array U8 208#usize) (created : Option Usize)
    (l4 out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hW : terminalWrites32 accounts layout lane verified image created l4 = .ok (.Ok (), out))
    (hMaNeAll : ∀ ma, Slice.index_usize accounts layout.marker_index = .ok ma → ma.key ≠ vaultKey)
    (st : PhysicalAccountState) :
    fold32 u s v w lamportPost st out vaultKey = fold32 u s v w lamportPost st l4 vaultKey := by
  obtain ⟨w30, hW30, hOutEq⟩ := liftTrace30_inv _ l4 out _ hW
  rw [hOutEq, fold32_append, fold32_map_liftEntry30]
  generalize fold32 u s v w lamportPost st l4 = st4
  have hAllW : ∀ e ∈ w30, ∃ a lo hi b ans, e = .WRITE a lo hi b ans ∧ a.key ≠ vaultKey := by
    unfold terminalWrites at hW30
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hW30
    obtain ⟨la, hla, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨⟨pi, pw, _⟩, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨pa, hpa, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨ma, hma, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    obtain ⟨r0, hr0, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
    cases r0 with
    | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
    | Ok ll =>
      obtain ⟨r1, hr1, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
      cases r1 with
      | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
      | Ok pl =>
        obtain ⟨r2, hr2, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
        cases r2 with
        | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
        | Ok ml =>
          obtain ⟨sL, hsL, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          obtain ⟨iL, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          obtain ⟨b0, hb0, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
          cases b0 with
          | true =>
            simp only [↓reduceIte] at hW30
            obtain ⟨b1, hb1, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hW30
              obtain ⟨sM, hsM, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              obtain ⟨b2, hb2, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              cases b2 with
              | true =>
                simp only [↓reduceIte] at hW30
                have hSL : sL = Array.to_slice verified.next_lane_image := Result.ok_injective hsL.symm
                rw [hSL] at hb0
                have hLlPos := write_range_fits_pos ll 0#usize iL _ hb0
                  (by simp [Slice.len, Array.to_slice, verified.next_lane_image.property])
                have hPlPos := root_page_write_fits_pos pw pl hb1
                have hLaNe := account_data_len_pos_ne_vault borrowCarried entryData hShape 2#usize la ll hla hr0 hLlPos
                have hPaNe := account_data_len_pos_ne_vault borrowCarried entryData hShape pi pa pl hpa hr1 hPlPos
                have hMaNe : ma.key ≠ vaultKey := hMaNeAll ma hma
                obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                obtain ⟨r3, lA, hWLa, hW30⟩ := bind_trace30_inv _ _ _ _ _ hW30
                cases r3 with
                | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
                | Ok u3 =>
                  cases u3
                  have hLA := write_emit_inv _ _ _ _ _ _ hWLa
                  obtain ⟨r4, lB, hWPa, hW30⟩ := bind_trace30_inv _ _ _ _ _ hW30
                  cases r4 with
                  | Err _ => simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
                  | Ok u4 =>
                    cases u4
                    obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                    have hLB := write_emit_inv _ _ _ _ _ _ hW30
                    intro e he
                    rw [hLB] at he
                    rcases List.mem_append.mp he with hInB | hMa
                    · rcases rootWrites_only_page pa pw lA lB hWPa e hInB with hInA | ⟨_, _, _, hEq⟩
                      · rw [hLA] at hInA
                        simp only [List.nil_append, List.mem_singleton] at hInA
                        exact ⟨la, _, _, _, _, hInA, hLaNe⟩
                      · exact ⟨pa, _, _, _, _, hEq, hPaNe⟩
                    · simp only [List.mem_singleton] at hMa
                      exact ⟨ma, _, _, _, _, hMa, hMaNe⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hW30
                obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
                simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hW30
              obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
              simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hW30
            obtain ⟨_, _, hW30⟩ := bind_plain30_inv _ _ _ _ _ hW30
            simp only [plain, StateT.pure, pure, bind_ok] at hW30; cases congrArg Prod.fst (Result.ok_injective hW30)
  clear hW hW30 hOutEq hMaNeAll
  induction w30 generalizing st4 with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨a, lo, hi, b, ans, hEq, hNe⟩ := hAllW e List.mem_cons_self
    subst hEq
    have hStep : @effect processor.SolanaPoolCpiRuntimeV1 u s v w st4 (.WRITE a lo hi b ans) vaultKey = st4 vaultKey :=
      writeFrame a lo hi b st4 vaultKey hNe
    have hNext := ih (@effect processor.SolanaPoolCpiRuntimeV1 u s v w st4 (.WRITE a lo hi b ans))
      (fun x hx => hAllW x (List.mem_cons_of_mem _ hx))
    simpa only [fold, List.foldl_cons, hStep] using hNext

private theorem classify_marker_ne_vault
    {cellBytes : PoolCellBytes}
    {accounts : Slice solana_account_info.AccountInfo}
    {root : Execution21}
    {program_id system vaultKey : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hPoolNeSys : program_id ≠ system)
    (entryOwner : EntryOwner8 accounts root.pre)
    (borrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entryData : AspisContracts.EntryData cellBytes accounts root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (i : Usize) (ma : solana_account_info.AccountInfo)
    (hma : Slice.index_usize accounts i = .ok ma)
    (prep : nullifier.NullifierMarkerPreparationV1)
    (hCls : nullifier.classify_nullifier_marker_account_v1 program_id ma = .ok (.Ok prep)) :
    ma.key ≠ vaultKey := by
  unfold nullifier.classify_nullifier_marker_account_v1 at hCls
  by_cases hEx : ma.executable = true
  · simp only [hEx, ↓reduceIte] at hCls; obtain ⟨_, _, hCls⟩ := bind_ok_inv _ _ _ hCls; cases Result.ok_injective hCls
  · simp only [hEx, ↓reduceIte] at hCls
    by_cases hSg : ma.is_signer = true
    · simp only [hSg, ↓reduceIte] at hCls; obtain ⟨_, _, hCls⟩ := bind_ok_inv _ _ _ hCls; cases Result.ok_injective hCls
    · simp only [hSg, ↓reduceIte] at hCls
      by_cases hWr : ma.is_writable = true
      · simp only [hWr, ↓reduceIte] at hCls
        obtain ⟨b, hb, hCls⟩ := bind_ok_inv _ _ _ hCls
        cases b with
        | true =>
          simp only [↓reduceIte] at hCls
          obtain ⟨⟨r, rel⟩, hr, hCls⟩ := bind_ok_inv _ _ _ hCls
          cases r with
          | Err _ => cases Result.ok_injective hCls
          | Ok data =>
            obtain ⟨s, hs, hCls⟩ := bind_ok_inv _ _ _ hCls
            by_cases hLen : (Slice.len s != aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES) = true
            · simp only [hLen, ↓reduceIte] at hCls; obtain ⟨_, _, hCls⟩ := bind_ok_inv _ _ _ hCls; cases Result.ok_injective hCls
            · have hEq208 : Slice.len s = aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES := by
                by_contra hne; exact hLen (by simp [bne_iff_ne, hne])
              have hPos : 0 < (Slice.len s).val := by
                rw [hEq208]
                unfold aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
                decide
              intro hEq
              have hCell : s = cellBytes ma.data := borrowCarried ma data rel s hr hs
              have hPreLen : (root.pre ma.key).copied_data.deref.val.length = (Slice.len s).val := by
                rw [← entryData i ma hma, ← hCell]; rfl
              rw [hEq, hShape.2] at hPreLen
              exact absurd hPreLen.symm (Nat.ne_of_gt hPos)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hCls
          obtain ⟨p, hp, hCls⟩ := bind_ok_inv _ _ _ hCls
          obtain ⟨b1, hb1, hCls⟩ := bind_ok_inv _ _ _ hCls
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hCls
            obtain ⟨_, _, hCls⟩ := bind_ok_inv _ _ _ hCls; cases Result.ok_injective hCls
          | true =>
            have hpEq : p = system := Result.ok_injective (hp.symm.trans systemId); subst p
            rw [eqRow] at hb1
            have hOwn : ma.owner = system := of_decide_eq_true (Result.ok_injective hb1)
            exact system_owned_ne_vault entryOwner hPoolNeSys hShape i ma hma hOwn
      · simp only [hWr, ↓reduceIte] at hCls; obtain ⟨_, _, hCls⟩ := bind_ok_inv _ _ _ hCls; cases Result.ok_injective hCls

private theorem prepare_terminal_payer_and_marker_facts {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (rt rtOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (hprep : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent rt =
      .ok (.Ok (layout, ready, plan, feePlan, created), rtOut)) :
    (∃ payer sysAcc,
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      processor.require_payer_and_system_program payer sysAcc = .ok (.Ok ())) ∧
    (∃ ma prep,
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      nullifier.classify_nullifier_marker_account_v1 program ma = .ok (.Ok prep)) := by
  have hFromRes : ∀ {T E F : Type} (c : core.convert.From F E) (e : E) (v : T),
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T c (.Err e) ≠ .ok (.Ok v) := by
    intro T E F c e v h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
  have hLayOrig := prepare_layout_call inst program accounts inputs rent rt rtOut layout ready plan feePlan created hprep
  unfold pair_forest.prepare_terminal_marker_v1 at hprep
  obtain ⟨ai, _, hprep⟩ := bind_ok_inv _ _ _ hprep
  obtain ⟨isN, hisN, hprep⟩ := bind_ok_inv _ _ _ hprep
  obtain ⟨r, hr, hprep⟩ := bind_ok_inv _ _ _ hprep
  obtain ⟨cf, hcf, hprep⟩ := bind_ok_inv _ _ _ hprep
  cases cf with
  | Break e =>
    obtain ⟨rE, hrE, hprep⟩ := bind_ok_inv _ _ _ hprep
    have hOk : rE = .Ok (layout, ready, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hprep)
    subst hOk; cases e with | Ok _ => cases r <;> cases Result.ok_injective hcf | Err e => exact absurd hrE (hFromRes _ _ _)
  | Continue val =>
    have hValEq : val = layout := by
      have hL : pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane
          inputs.withdrawal inputs.has_fee isN inputs.hints = .ok (.Ok val) := by
        cases r with
        | Err e => cases Result.ok_injective hcf
        | Ok v =>
          have : v = val := by cases Result.ok_injective hcf; rfl
          subst this; exact hr
      obtain ⟨isNL, hNL, hLay⟩ := hLayOrig
      have : isNL = isN := Result.ok_injective (hNL.symm.trans hisN)
      subst this
      exact core.result.Result.Ok.inj (Result.ok_injective (hL.symm.trans hLay))
    subst val
    obtain ⟨ai1, hai1, hprep⟩ := bind_ok_inv _ _ _ hprep
    obtain ⟨ai2, hai2, hprep⟩ := bind_ok_inv _ _ _ hprep
    obtain ⟨r1, hr1, hprep⟩ := bind_ok_inv _ _ _ hprep
    obtain ⟨cf1, hcf1, hprep⟩ := bind_ok_inv _ _ _ hprep
    cases r1 with
    | Err e =>
      have hcf1Eq : cf1 = .Break (.Err e) := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨rE, hrE, hprep⟩ := bind_ok_inv _ _ _ hprep
      have hOk : rE = .Ok (layout, ready, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hprep)
      subst hOk; exact absurd hrE (hFromRes _ _ _)
    | Ok u1 =>
      cases u1
      have hcf1Eq : cf1 = .Continue () := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨ai3, _, hprep⟩ := bind_ok_inv _ _ _ hprep
      obtain ⟨r2, _, hprep⟩ := bind_ok_inv _ _ _ hprep
      obtain ⟨cf2, hcf2, hprep⟩ := bind_ok_inv _ _ _ hprep
      cases r2 with
      | Err e =>
        have hcf2Eq : cf2 = .Break (.Err e) := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨rE, hrE, hprep⟩ := bind_ok_inv _ _ _ hprep
        have hOk : rE = .Ok (layout, ready, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hprep)
        subst hOk; exact absurd hrE (hFromRes _ _ _)
      | Ok u2 =>
        cases u2
        have hcf2Eq : cf2 = .Continue () := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨ai4, hai4, hprep⟩ := bind_ok_inv _ _ _ hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv _ _ _ hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv _ _ _ hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv _ _ _ hprep
        obtain ⟨r3, hr3, hprep⟩ := bind_ok_inv _ _ _ hprep
        obtain ⟨cf3, hcf3, hprep⟩ := bind_ok_inv _ _ _ hprep
        cases r3 with
        | Err e =>
          have hcf3Eq : cf3 = .Break (.Err e) := Result.ok_injective hcf3.symm; subst cf3
          obtain ⟨rE, hrE, hprep⟩ := bind_ok_inv _ _ _ hprep
          have hOk : rE = .Ok (layout, ready, plan, feePlan, created) := congrArg Prod.fst (Result.ok_injective hprep)
          subst hOk; exact absurd hrE (hFromRes _ _ _)
        | Ok planned =>
          have hCls : ∃ prep, nullifier.classify_nullifier_marker_account_v1 program ai4 = .ok (.Ok prep) := by
            unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at hr3
            obtain ⟨re, _, hr3⟩ := bind_ok_inv _ _ _ hr3
            obtain ⟨re1, _, hr3⟩ := bind_ok_inv _ _ _ hr3
            obtain ⟨cfe, hcfe, hr3⟩ := bind_ok_inv _ _ _ hr3
            cases re1 with
            | Err e =>
              have : cfe = .Break (.Err e) := Result.ok_injective hcfe.symm; subst cfe
              exact absurd hr3 (hFromRes _ _ _)
            | Ok _ =>
              have : cfe = .Continue _ := Result.ok_injective hcfe.symm; subst cfe
              obtain ⟨_, _, hr3⟩ := bind_ok_inv _ _ _ hr3
              obtain ⟨_, _, hr3⟩ := bind_ok_inv _ _ _ hr3
              obtain ⟨ra, _, hr3⟩ := bind_ok_inv _ _ _ hr3
              obtain ⟨cfa, hcfa, hr3⟩ := bind_ok_inv _ _ _ hr3
              cases ra with
              | Err e =>
                have : cfa = .Break (.Err e) := Result.ok_injective hcfa.symm; subst cfa
                exact absurd hr3 (hFromRes _ _ _)
              | Ok _ =>
                have : cfa = .Continue _ := Result.ok_injective hcfa.symm; subst cfa
                obtain ⟨b0, _, hr3⟩ := bind_ok_inv _ _ _ hr3
                by_cases hb0 : b0 = true
                · simp only [hb0, ↓reduceIte] at hr3; obtain ⟨_, _, hr3⟩ := bind_ok_inv _ _ _ hr3; cases Result.ok_injective hr3
                · simp only [hb0, ↓reduceIte] at hr3
                  obtain ⟨b1, _, hr3⟩ := bind_ok_inv _ _ _ hr3
                  by_cases hb1 : b1 = true
                  · simp only [hb1, ↓reduceIte] at hr3; obtain ⟨_, _, hr3⟩ := bind_ok_inv _ _ _ hr3; cases Result.ok_injective hr3
                  · simp only [hb1, ↓reduceIte] at hr3
                    obtain ⟨rc, hrc, hr3⟩ := bind_ok_inv _ _ _ hr3
                    obtain ⟨cfc, hcfc, hr3⟩ := bind_ok_inv _ _ _ hr3
                    cases rc with
                    | Err e =>
                      have : cfc = .Break (.Err e) := Result.ok_injective hcfc.symm; subst cfc
                      exact absurd hr3 (hFromRes _ _ _)
                    | Ok prep => exact ⟨prep, hrc⟩
          obtain ⟨prep, hprepCls⟩ := hCls
          exact ⟨⟨ai1, ai2, hai1, hr1⟩, ⟨ai4, prep, hai4, hprepCls⟩⟩

private theorem plan_native_withdrawal_dest_owner_system
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (va da : solana_account_info.AccountInfo) (dest : solana_pubkey.Pubkey) (amt : U32)
    (hints : Option vault.VaultBumpHintsV1) (rent : solana_rent.Rent)
    (np : vault.NativeWithdrawalTransferPlanV1)
    (h : vault.plan_native_withdrawal_transfer_from_identity_v1 program pool identity va da dest amt hints rent =
      .ok (.Ok np)) :
    da.owner = system := by
  have hSpec := plan_native_withdrawal_spec (pkNe_of_eqRow eqRow) (pkEq_of_eqRow eqRow) program pool
    identity va da dest amt hints rent np h
  obtain ⟨sysId', _, _, _, _, _, _, _, _, _, _, _, hSys', hDOwn, _⟩ := hSpec
  have : sysId' = system := Result.ok_injective (hSys'.symm.trans systemId)
  rw [hDOwn, this]

private theorem plan_terminal_withdrawal_native_dest_owner
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (is_native : Bool) (rent : solana_rent.Rent) (np : vault.NativeWithdrawalTransferPlanV1)
    (da : solana_account_info.AccountInfo)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAcc master request
      token_start hints is_native rent = .ok (.Ok (some (.Native np))))
    (hda : Slice.index_usize accounts (Std.Usize.wrapping_add token_start 1#usize) = .ok da) :
    da.owner = system := by
  cases hPub : request.public with
  | PrivateTransfer pub =>
    have := plan_terminal_withdrawal_private_spec program accounts masterAcc master request
      token_start hints is_native rent (some (.Native np)) pub hPub h
    cases this
  | Withdrawal pub =>
    have hNat : is_native = true := by
      cases is_native with
      | true => rfl
      | false =>
        unfold pair_forest.plan_terminal_withdrawal_v1 at h; rw [hPub] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h; trace_steps h
        all_goals cases core.result.Result.Ok.inj (Result.ok_injective h)
    subst is_native
    obtain ⟨va', da', _, _, wp', hPlanEq, hVa', hDa', _, _, hPl⟩ :=
      plan_terminal_withdrawal_native_spec program accounts masterAcc master request
        token_start hints rent (some (.Native np)) pub hPub h
    injection hPlanEq with h1; injection h1 with h2; subst h2
    have : da' = da := Result.ok_injective (hDa'.symm.trans hda); subst da'
    exact plan_native_withdrawal_dest_owner_system eqRow system systemId program masterAcc.key
      master.identity va' da _ pub.amount _ rent np hPl

private theorem plan_terminal_fee_native_pay_owner
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (token_start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal has_fee is_native : Bool)
    (plan : Option pair_forest.TerminalWithdrawalPlanV1) (rent : solana_rent.Rent)
    (fnp : vault.NativeWithdrawalTransferPlanV1) (pa : solana_account_info.AccountInfo)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts masterAcc master request
      token_start hints withdrawal has_fee is_native plan rent = .ok (.Ok (some (.Native fnp))))
    (hpa : Slice.index_usize accounts
      (Std.Usize.wrapping_add token_start (if withdrawal then 2#usize else 1#usize)) = .ok pa) :
    pa.owner = system := by
  have hHF : has_fee = true := by
    cases has_fee with
    | true => rfl
    | false =>
      unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases core.result.Result.Ok.inj (Result.ok_injective h)
  subst has_fee
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  simp only [↓reduceIte] at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
  | Ok val =>
    have hNat : is_native = true := by
      cases is_native with
      | true => rfl
      | false =>
        have hValSpl : ∃ sp, val = .Spl sp := by
          unfold pair_forest.plan_terminal_fee_v1 at hr
          simp only [Bool.false_eq_true, ↓reduceIte] at hr; trace_steps hr
          all_goals exact ⟨_, (core.result.Result.Ok.inj (Result.ok_injective hr)).symm⟩
        obtain ⟨sp, rfl⟩ := hValSpl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        cases plan with
        | none => have hE := core.result.Result.Ok.inj (Result.ok_injective h); injection hE with hV; cases hV
        | some wp =>
          cases wp with
          | Native _ => have hE := core.result.Result.Ok.inj (Result.ok_injective h); injection hE with hV; cases hV
          | Spl _ =>
            obtain ⟨o, _, h⟩ := bind_ok_inv _ _ _ h
            cases o with
            | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
            | some _ =>
              dsimp only at h
              obtain ⟨o1, _, h⟩ := bind_ok_inv _ _ _ h
              cases o1 with
              | none => dsimp only at h; obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h; cases Result.ok_injective h
              | some _ => dsimp only at h; have hE := core.result.Result.Ok.inj (Result.ok_injective h); injection hE with hV; cases hV
    subst is_native
    obtain ⟨feeAmt, _, va', pa', payout, _, rawFee, _, _, _, hPa', _, _, hPl⟩ :=
      plan_terminal_fee_native_spec program accounts masterAcc master request token_start hints
        withdrawal rent val hr
    have : pa' = pa := Result.ok_injective (hPa'.symm.trans hpa); subst pa'
    exact plan_native_withdrawal_dest_owner_system eqRow system systemId program masterAcc.key
      master.identity va' pa payout feeAmt _ rent rawFee hPl

/-- Helper for terminal prepare + verify + writes: for ANY successful `run32`, when `vaultKey`
has `NativeVaultShape`, `l1` and `l2` preserve `vaultKey` EXACTLY, and `terminalWrites32`
preserves `vaultKey` EXACTLY! -/
private theorem terminal_l1_l2_writes_preserve_vault
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (clock : solana_clock.Clock) (rent : solana_rent.Rent)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (r1 r2 : processor.SolanaPoolCpiRuntimeV1) (verified : pair_forest.TerminalVerifiedV1)
    (host1 : Unit) (masterAcc : solana_account_info.AccountInfo) (image : Array U8 208#usize)
    (l1 l2 l4 out : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hp32 : prepareTrace32 solana program_id accounts inputs rent () [] =
      .ok ((.Ok (layout, ready, plan, feePlan, created), r1), l1))
    (hv32 : verifyTrace32 program_id accounts inputs layout clock.slot () l1 =
      .ok ((.Ok verified, host1), l2))
    (hMaster : Slice.index_usize accounts 0#usize = .ok masterAcc)
    (hw32 : terminalWrites32 accounts layout inputs.lane verified image created l4 = .ok (.Ok (), out)) :
    fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultKey = root.pre vaultKey ∧
    (∀ i a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 a.key = root.pre a.key) ∧
    fold32 b.u b.s b.v b.w b.lamportPost root.pre out vaultKey =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 vaultKey := by
  obtain ⟨l1_30, hp30, hl1_eq⟩ := liftTrace30_inv _ [] l1 _ hp32
  simp only [List.nil_append] at hl1_eq
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, hl1_30⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  simp only [List.nil_append] at hl1_30
  obtain ⟨masterP, _, ma, payer, sysAcc, planned, hMasterP, _, hma, hpayer, _, _, hmake⟩ :=
    prepare_terminal_creation_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨isNatL, _, hLay⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
    spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee isNatL inputs.hints layout hLay
  have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
      Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
    fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
      (fun he => hne (congrArg UScalar.val he)) hx hy
  have hL1Frame : ∀ k', k' ≠ payer.key → k' ≠ ma.key →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 k' = root.pre k' := by
    intro k' hp hm
    rw [hl1_eq, hl1_30, fold32_map_liftEntry30]
    exact marker_log_frame b.clone b.createMeta b.allocateMeta b.assignMeta b.transferMeta
      b.createExecute b.createBoundary b.s b.u b.unsignedFrame b.signedFrame b.createFrame
      b.v b.w root.pre () r1 pre program_id masterAcc ma payer sysAcc (terminalMarkerSeeds inputs)
      planned ready rent created hmake k' hp hm
  obtain ⟨l2_30, hv30, hl2_eq⟩ := liftTrace30_inv _ l1 l2 _ hv32
  have hL2Eq : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 =
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l1 := by
    rw [hl2_eq, fold32_append, fold32_map_liftEntry30]
    exact verifier_fold b.metas b.invoke b.verifierBoundary b.u b.s b.v b.w b.verifierFrame
      (fold32 b.u b.s b.v b.w b.lamportPost root.pre l1) program_id accounts inputs layout
      clock.slot () host1 verified [] l2_30 hv30
  have hTokenL2 : ∀ i a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
      fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 a.key = root.pre a.key := by
    intro i a hi ha
    rw [hL2Eq]
    exact hL1Frame a.key (unique i layout.payer_index a payer ha hpayer (by omega))
      (unique i layout.marker_index a ma ha hma (by omega))
  obtain ⟨⟨p', s', hp', hReqP⟩, ⟨ma', prepCls, hma', hClsM⟩⟩ :=
    prepare_terminal_payer_and_marker_facts (logged solana) program_id accounts inputs rent
      ((), []) (r1, pre) layout ready plan feePlan created hprep
  have hpEq : p' = payer := Result.ok_injective (hp'.symm.trans hpayer); subst p'
  have hmaEq : ma' = ma := Result.ok_injective (hma'.symm.trans hma); subst ma'
  have hPayerSys : payer.owner = b.system := by
    obtain ⟨sysId', hSys', _, _, _, hPOwn, _⟩ :=
      require_payer_and_system_program_spec (pkNe_of_eqRow b.eqRow) payer s' hReqP
    have : sysId' = b.system := Result.ok_injective (hSys'.symm.trans b.systemId)
    rw [hPOwn, this]
  have hPayerNe : vaultKey ≠ payer.key :=
    Ne.symm (system_owned_ne_vault b.entryOwner b.hPoolNeSys hShape layout.payer_index payer hpayer hPayerSys)
  have hMaNe : vaultKey ≠ ma.key :=
    Ne.symm (classify_marker_ne_vault b.eqRow b.systemId b.hPoolNeSys b.entryOwner b.borrowCarried
      b.entryData hShape layout.marker_index ma hma prepCls hClsM)
  have hL2Vault : fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultKey = root.pre vaultKey := by
    rw [hL2Eq]; exact hL1Frame vaultKey hPayerNe hMaNe
  have hMaNeAll : ∀ ma0, Slice.index_usize accounts layout.marker_index = .ok ma0 → ma0.key ≠ vaultKey := by
    intro ma0 hma0
    have : ma0 = ma := Result.ok_injective (hma0.symm.trans hma); subst ma0; exact Ne.symm hMaNe
  exact ⟨hL2Vault, hTokenL2,
    terminalWrites32_preserves_vault b.writeFrame b.borrowCarried b.entryData
      hShape layout inputs.lane verified image created l4 out hw32 hMaNeAll root.pre⟩

/-- **EXACT EQUALITY** (`root.post vaultKey = root.pre vaultKey`) for the two native disjoint
terminal cases (`terminalNativeNoFeePrivate` and `terminalOtherNativeVault`), derived directly
from `RuntimeFaithfulPool33` + adopted rows! -/
theorem faithful33_disjoint_terminal_exact
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (hShape : NativeVaultShape program_id (root.pre vaultKey))
    (hDisj :
      (∃ inputs, HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 ∧
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
        inputs.withdrawal = false ∧ inputs.has_fee = false) ∨
      (∃ inputs layout vaultAcc, HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 ∧
        pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) ∧
        vault.is_native_sol_identity_v1 inputs.master.identity = .ok true ∧
        pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
          inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) ∧
        Slice.index_usize accounts layout.token_start = .ok vaultAcc ∧
        vaultAcc.key ≠ vaultKey)) :
    root.post vaultKey = root.pre vaultKey := by
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  have hMagic : HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 := by
    rcases hDisj with ⟨_, hm, _⟩ | ⟨_, _, _, hm, _⟩ <;> exact hm
  obtain ⟨clock, rent, _, _, hRun⟩ :=
    processTraceAt7_terminal_of_magic env program_id accounts instruction_data log hLog hMagic
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, masterAcc, image,
    l1, l2, l3, l4, hLoad, hp32, hv32, hMaster, hs32, hf32, _, hw32⟩ :=
    run32_stages solana program_id accounts instruction_data clock.slot rent () () log hRun
  obtain ⟨hL2V, hTokL2, hOutEq⟩ := terminal_l1_l2_writes_preserve_vault env program_id vaultKey rentMin
    accounts instruction_data root b hShape clock rent inputs layout ready plan feePlan created
    r1 r2 verified host1 masterAcc image l1 l2 l4 log hp32 hv32 hMaster hw32
  obtain ⟨l1_30, hp30, _⟩ := liftTrace30_inv _ [] l1 _ hp32
  unfold prepareTrace at hp30
  obtain ⟨pre, hprep, _⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
  obtain ⟨masterP, isNatP, hMasterP, hNatP, hPlanW, hPlanF⟩ :=
    prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  obtain ⟨isNatL, hNatL, hLay⟩ :=
    prepare_layout_call (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
      layout ready plan feePlan created hprep
  have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
  rw [hEnd, hOutEq]
  rcases hDisj with ⟨inputs0, _, hLoad0, hNat0, hNoW, hNoF⟩ | ⟨inputs0, layout0, vaultAcc0, _, hLoad0, hNat0, hLay0, hVault0, hVaultNe⟩
  · have : inputs0 = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad0.symm.trans hLoad)); subst inputs0
    have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat0); subst isNatP
    have hPlanNone : plan = none := by
      have hFields := load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad
      cases hPub : inputs.request.public with
      | Withdrawal pub => have := (hFields.1 pub hPub).1; rw [hNoW] at this; cases this
      | PrivateTransfer pub =>
        unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW; rw [hPub] at hPlanW
        exact (core.result.Result.Ok.inj (Result.ok_injective hPlanW)).symm
    have hFeeNone : feePlan = none := by
      unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF; rw [hNoF] at hPlanF
      simp only [Bool.false_eq_true, ↓reduceIte] at hPlanF
      exact (core.result.Result.Ok.inj (Result.ok_injective hPlanF)).symm
    subst plan; subst feePlan
    obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts masterAcc layout.token_start l2 l3 hs32
    obtain ⟨_, hl4⟩ := hf32
    rw [← hl4, hl3, hL2V]
  · have : inputs0 = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad0.symm.trans hLoad)); subst inputs0
    have : isNatP = true := Result.ok_injective (hNatP.symm.trans hNat0); subst isNatP
    have : isNatL = true := Result.ok_injective (hNatL.symm.trans hNat0); subst isNatL
    have : layout0 = layout := core.result.Result.Ok.inj (Result.ok_injective (hLay0.symm.trans hLay)); subst layout0
    obtain ⟨hUnique, hMk, hPk, hTok, _⟩ :=
      spend_layout_checks program_id accounts inputs.lane inputs.withdrawal inputs.has_fee true inputs.hints layout hLay
    have unique : ∀ i j x y, Slice.index_usize accounts i = .ok x →
        Slice.index_usize accounts j = .ok y → i.val ≠ j.val → x.key ≠ y.key :=
      fun i j x y hx hy hne => unique_accounts_disjoint b.eqRow accounts hUnique i j x y
        (fun he => hne (congrArg UScalar.val he)) hx hy
    have hTs1Val : (Std.Usize.wrapping_add layout.token_start 1#usize).val = layout.token_start.val + 1 := by
      exact usize_wrapping_add_small layout.token_start 1#usize (by change layout.token_start.val + 1 < 2 ^ 32; omega)
    have hTs2Val : (Std.Usize.wrapping_add layout.token_start 2#usize).val = layout.token_start.val + 2 := by
      exact usize_wrapping_add_small layout.token_start 2#usize (by change layout.token_start.val + 2 < 2 ^ 32; omega)
    have hL3Pres : fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultKey = root.pre vaultKey ∧
        (∀ i a, layout.token_start.val ≤ i.val → Slice.index_usize accounts i = .ok a →
          (∀ wp, plan = some (.Native wp) →
            i.val ≠ layout.token_start.val → i.val ≠ layout.token_start.val + 1 →
            fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 a.key = root.pre a.key) ∧
          (plan = none → fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 a.key = root.pre a.key)) ∧
        (∀ wp, plan = some (.Native wp) →
          (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultAcc0.key).copied_lamports.val + wp.amount.val =
            (root.pre vaultAcc0.key).copied_lamports.val) := by
      cases hpl : plan with
      | none =>
        rw [hpl] at hs32
        obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts masterAcc layout.token_start l2 l3 hs32
        refine ⟨by rw [hl3, hL2V], ?_, fun _ h => by cases h⟩
        intro i a hi ha
        exact ⟨fun _ h => (by cases h), fun _ => by rw [hl3]; exact hTokL2 i a hi ha⟩
      | some wp =>
        cases wp with
        | Spl sp =>
          rw [hpl] at hPlanW; exfalso
          unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
          cases hPub : inputs.request.public <;> rw [hPub] at hPlanW
          · cases core.result.Result.Ok.inj (Result.ok_injective hPlanW)
          · simp only [↓reduceIte] at hPlanW; trace_steps hPlanW
            all_goals cases core.result.Result.Ok.inj (Result.ok_injective hPlanW)
        | Native wp =>
          rw [hpl] at hs32 hPlanW
          obtain ⟨_, va, da, hva, hda, htr, hl3⟩ :=
            settleTrace32_native_inv solana r1 r2 accounts masterAcc layout.token_start wp l2 l3 hs32
          have : va = vaultAcc0 := Result.ok_injective (hva.symm.trans hVault0); subst va
          obtain ⟨_, va', da', hva', hda', hNe, hVLam, hDLam, hSub, hAdd⟩ :=
            plan_withdrawal_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
              layout.token_start inputs.hints true rent wp hPlanW
          have : va' = vaultAcc0 := Result.ok_injective (hva'.symm.trans hVault0); subst va'
          have : da' = da := Result.ok_injective (hda'.symm.trans hda); subst da'
          have hSt2V := hTokL2 layout.token_start vaultAcc0 (le_refl _) hVault0
          have hSt2D := hTokL2 _ da (by omega) hda
          have hPreV := faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc0 _ hVault0 hVLam
          have hPreD := faithful33_before_sync b.entryLamports b.lamportsCarried _ da _ hda hDLam
          have hEff := b.lamportBoundary vaultAcc0 da wp.amount
            (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2) hNe
            (by rw [hSt2V, hPreV]; exact hSub) (by rw [hSt2D, hPreD]; exact hAdd) htr
          have hDaSys : da.owner = b.system :=
            plan_terminal_withdrawal_native_dest_owner b.eqRow b.system b.systemId program_id accounts
              masterAcc inputs.master inputs.request layout.token_start inputs.hints true rent wp da hPlanW hda
          have hDaNe : da.key ≠ vaultKey :=
            system_owned_ne_vault b.entryOwner b.hPoolNeSys hShape _ da hda hDaSys
          refine ⟨?_, ?_, ?_⟩
          · rw [hl3, fold32_append]
            change b.lamportPost vaultAcc0 da wp.amount _ vaultKey = root.pre vaultKey
            rw [hEff.2.2.2.2.2.2 vaultKey (Ne.symm hVaultNe) (Ne.symm hDaNe), hL2V]
          · intro i a hi ha
            refine ⟨fun wp' _ hi0 hi1 => ?_, fun hBad => by cases hBad⟩
            rw [hl3, fold32_append]
            change b.lamportPost vaultAcc0 da wp.amount _ a.key = root.pre a.key
            rw [hEff.2.2.2.2.2.2 a.key (unique i _ a vaultAcc0 ha hVault0 hi0) (unique i _ a da ha hda (by omega))]
            exact hTokL2 i a hi ha
          · intro wp' hEq
            injection hEq with h1; injection h1 with h2; subst h2
            rw [hl3, fold32_append]
            have hD := hEff.1; rw [hSt2V] at hD; exact hD
    cases hfp : feePlan with
    | none => rw [hfp] at hf32; rw [← hf32.2]; exact hL3Pres.1
    | some fp =>
      cases fp with
      | Spl fsp =>
        rw [hfp] at hPlanF; exfalso
        unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
        cases hHasF : inputs.has_fee <;> rw [hHasF] at hPlanF
        · simp only [Bool.false_eq_true, ↓reduceIte] at hPlanF
          cases core.result.Result.Ok.inj (Result.ok_injective hPlanF)
        · simp only [↓reduceIte] at hPlanF
          obtain ⟨r, hr, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
          cases r with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hPlanF
            obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
          | Ok val =>
            have hValNat : ∃ fn, val = .Native fn := by
              unfold pair_forest.plan_terminal_fee_v1 at hr
              simp only [↓reduceIte] at hr; trace_steps hr
              all_goals exact ⟨_, (core.result.Result.Ok.inj (Result.ok_injective hr)).symm⟩
            obtain ⟨fn, rfl⟩ := hValNat
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
            cases plan with
            | none => have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
            | some wp =>
              cases wp with
              | Spl _ => have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
              | Native _ =>
                obtain ⟨o, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
                cases o with
                | none => dsimp only at hPlanF; obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
                | some _ =>
                  dsimp only at hPlanF
                  obtain ⟨o1, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
                  cases o1 with
                  | none => dsimp only at hPlanF; obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
                  | some _ =>
                    dsimp only at hPlanF
                    obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
                    split at hPlanF
                    · obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
                    · have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
      | Native fnp =>
        rw [hfp] at hf32 hPlanF
        obtain ⟨_, vaF, paF, hvaF, hpaF, htrF, hl4⟩ :=
          feeTrace32_native_inv solana r2 () accounts masterAcc layout.token_start inputs.withdrawal fnp l3 l4 hf32
        have : vaF = vaultAcc0 := Result.ok_injective (hvaF.symm.trans hVault0); subst vaF
        obtain ⟨_, _, vaF', paF', hvaF', hpaF', hNeF, hPLamF, hAddF, hVBound⟩ :=
          plan_fee_after_native_bounds b.eqRow program_id accounts masterAcc inputs.master inputs.request
            layout.token_start inputs.hints inputs.withdrawal inputs.has_fee true plan fnp rent hPlanW hPlanF
        have : vaF' = vaultAcc0 := Result.ok_injective (hvaF'.symm.trans hVault0); subst vaF'
        have : paF' = paF := Result.ok_injective (hpaF'.symm.trans hpaF); subst paF'
        have hPaSys : paF.owner = b.system :=
          plan_terminal_fee_native_pay_owner b.eqRow b.system b.systemId program_id accounts masterAcc
            inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal inputs.has_fee
            true plan rent fnp paF hPlanF hpaF
        have hPaNe : paF.key ≠ vaultKey :=
          system_owned_ne_vault b.entryOwner b.hPoolNeSys hShape _ paF hpaF hPaSys
        have hPreP := faithful33_before_sync b.entryLamports b.lamportsCarried _ paF _ hpaF hPLamF
        have hSt3Bounds : fnp.amount.val ≤ (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultAcc0.key).copied_lamports.val ∧
            (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 paF.key).copied_lamports.val + fnp.amount.val < 2 ^ 64 := by
          cases plan with
          | none =>
            obtain ⟨hVLamF, hSubF⟩ := hVBound
            have hPreV := faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc0 _ hVault0 hVLamF
            have hV3 := (hL3Pres.2.1 layout.token_start vaultAcc0 (le_refl _) hVault0).2 rfl
            have hP3 := (hL3Pres.2.1 _ paF (by cases inputs.withdrawal <;> simp only [↓reduceIte, Bool.false_eq_true, hTs1Val, hTs2Val] <;> omega) hpaF).2 rfl
            exact ⟨by rw [hV3, hPreV]; omega, by rw [hP3, hPreP]; exact hAddF⟩
          | some wp =>
            cases wp with
            | Spl sp => exact False.elim hVBound
            | Native wp =>
              obtain ⟨vbF, hVLamF, hSubF⟩ := hVBound
              have hPreV := faithful33_before_sync b.entryLamports b.lamportsCarried _ vaultAcc0 _ hVault0 hVLamF
              have hDeb := hL3Pres.2.2 wp rfl
              have hWTrue : inputs.withdrawal = true := by
                have hFields := load_terminal_inputs_fields program_id accounts instruction_data inputs hLoad
                cases hPub : inputs.request.public with
                | Withdrawal pub => exact (hFields.1 pub hPub).1
                | PrivateTransfer pub =>
                  have := plan_terminal_withdrawal_private_spec program_id accounts masterAcc inputs.master
                    inputs.request layout.token_start inputs.hints true rent (some (.Native wp)) pub hPub hPlanW
                  cases this
              rw [hWTrue] at hpaF; simp only [↓reduceIte] at hpaF
              have hP3 := (hL3Pres.2.1 _ paF (by rw [hTs2Val]; omega) hpaF).1 wp rfl (by rw [hTs2Val]; omega) (by rw [hTs2Val]; omega)
              exact ⟨by rw [hPreV] at hDeb; omega, by rw [hP3, hPreP]; exact hAddF⟩
        have hEffF := b.lamportBoundary vaultAcc0 paF fnp.amount
          (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3) hNeF hSt3Bounds.1 hSt3Bounds.2 htrF
        rw [hl4, fold32_append]
        change b.lamportPost vaultAcc0 paF fnp.amount _ vaultKey = root.pre vaultKey
        rw [hEffF.2.2.2.2.2.2 vaultKey (Ne.symm hVaultNe) (Ne.symm hPaNe), hL3Pres.1]

/-- **R4 FIELD 5 (`hDisjointPreserves`, non-debiting form) PROVED AS A THEOREM FROM `RuntimeFaithfulPool33`**
for ALL 8 `PoolVaultDisjointCall` cases! -/
theorem faithful33_disjoint_nondebiting
    (env : InvocationSyscalls7)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hProc : processAt7 env program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle env program_id vaultKey rentMin accounts instruction_data root)
    (hDisj : PoolVaultDisjointCall program_id vaultKey accounts instruction_data) :
    NonDebitingVaultTransition program_id vaultKey root.pre root.post := by
  intro hShape
  obtain ⟨log, hLog⟩ := processAt7_success_logged env program_id accounts instruction_data hProc
  have hEnd : root.post = fold32 b.u b.s b.v b.w b.lamportPost root.pre log := b.faithful33 hSucc log hLog
  have hPoolNeSysAll : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → program_id ≠ sys :=
    fun sys hSys => by
      have : sys = b.system := Result.ok_injective (hSys.symm.trans b.systemId)
      subst this; exact b.hPoolNeSys
  cases processTraceAt7_with_magic env program_id accounts instruction_data log hLog with
  | init rent log30 _ _ hInit hMap =>
    rw [hEnd, hMap, fold32_map_liftEntry30]
    obtain ⟨hCpis, hNoVer⟩ := initialize_cpis_foreign b.builders program_id b.token hPoolNeSysAll
      b.hPoolNeTok b.tokenId solana accounts instruction_data rent () () log30 hInit
    exact fold_foreign_preserves_vault_nondebiting program_id vaultKey
      b.u b.s b.v b.w b.ownerRow b.writeFrame root.pre log30 hCpis hNoVer
      (initializeTrace_writes_ne_vault b.eqRow b.systemId b.entryOwner b.borrowCarried
        b.entryData hShape solana instruction_data rent () () log30 hInit)
      hShape
  | checkpoint rent log30 _ _ hChk hMap =>
    rw [hEnd, hMap, fold32_map_liftEntry30]
    obtain ⟨hCpis, hNoVer⟩ := checkpoint_cpis_foreign b.builders program_id hPoolNeSysAll
      solana accounts instruction_data rent () () log30 hChk
    exact fold_foreign_preserves_vault_nondebiting program_id vaultKey
      b.u b.s b.v b.w b.ownerRow b.writeFrame root.pre log30 hCpis hNoVer
      (checkpointTrace_writes_ne_vault b.eqRow b.systemId b.entryOwner b.borrowCarried
        b.entryData hShape solana instruction_data rent () () log30 hChk)
      hShape
  | deposit rent log30 _ _ hDep hMap =>
    rw [hEnd, hMap, fold32_map_liftEntry30]
    obtain ⟨hCpis, hNoVer⟩ := deposit_cpis_foreign b.builders program_id b.token hPoolNeSysAll
      b.hPoolNeTok b.tokenId solana accounts instruction_data rent () () log30 hDep
    exact fold_foreign_preserves_vault_nondebiting program_id vaultKey
      b.u b.s b.v b.w b.ownerRow b.writeFrame root.pre log30 hCpis hNoVer
      (depositTrace_writes_ne_vault b.eqRow b.entryOwner b.borrowCarried
        b.entryData hShape solana instruction_data rent () () log30 hDep)
      hShape
  | terminal clock rent hTermMagic _ _ hRun =>
    cases hDisj with
    | initNativePostInit _ _ _ _ _ hM _ _ _ _ _ => cases hasPoolMagic_eq hTermMagic hM
    | initSpl _ hM _ _ => cases hasPoolMagic_eq hTermMagic hM
    | checkpoint _ _ _ _ hM _ _ _ => cases hasPoolMagic_eq hTermMagic hM
    | depositOtherNativeVault _ _ _ _ _ hM _ _ _ _ _ => cases hasPoolMagic_eq hTermMagic hM
    | depositSpl _ _ hM _ _ => cases hasPoolMagic_eq hTermMagic hM
    | terminalNoFeeTransfer _ _ inputs0 pub0 hM hLoad0 hNat0 hPub0 hNoF =>
      have hNoW : inputs0.withdrawal = false :=
        ((load_terminal_inputs_fields program_id accounts instruction_data inputs0 hLoad0).2 pub0 hPub0).1
      have hEq := faithful33_disjoint_terminal_exact env program_id vaultKey rentMin accounts
        instruction_data root hSucc hProc b hShape (Or.inl ⟨inputs0, hM, hLoad0, hNat0, hNoW, hNoF⟩)
      rw [hEq]; exact ⟨hShape, le_refl _⟩
    | terminalOtherNativeVault _ _ inputs0 lay0 vault0 hM hLoad0 hNat0 hLay0 hVault0 hVaultNe =>
      have hEq := faithful33_disjoint_terminal_exact env program_id vaultKey rentMin accounts
        instruction_data root hSucc hProc b hShape (Or.inr ⟨inputs0, lay0, vault0, hM, hLoad0, hNat0, hLay0, hVault0, hVaultNe⟩)
      rw [hEq]; exact ⟨hShape, le_refl _⟩
    | terminalSpl _ _ inputs0 _ _ _ hLoad0 hNatFalse _ _ =>
      obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, masterAcc, image,
        l1, l2, l3, l4, hLoad, hp32, hv32, hMaster, hs32, hf32, _, hw32⟩ :=
        run32_stages solana program_id accounts instruction_data clock.slot rent () () log hRun
      have : _ = inputs := core.result.Result.Ok.inj (Result.ok_injective (hLoad0.symm.trans hLoad))
      rw [this] at hNatFalse
      obtain ⟨hL2V, _, hOutEq⟩ := terminal_l1_l2_writes_preserve_vault env program_id vaultKey rentMin
        accounts instruction_data root b hShape clock rent inputs layout ready plan feePlan created
        r1 r2 verified host1 masterAcc image l1 l2 l4 log hp32 hv32 hMaster hw32
      obtain ⟨l1_30, hp30, _⟩ := liftTrace30_inv _ [] l1 _ hp32
      unfold prepareTrace at hp30
      obtain ⟨pre, hprep, _⟩ := collect_inv _ Entry.pool [] l1_30 _ r1 hp30
      obtain ⟨masterP, isNatP, hMasterP, hNatP, hPlanW, hPlanF⟩ :=
        prepare_terminal_plans_exact (logged solana) program_id accounts inputs rent ((), []) (r1, pre)
          layout ready plan feePlan created hprep
      have : masterP = masterAcc := Result.ok_injective (hMasterP.symm.trans hMaster); subst masterP
      have : isNatP = false := Result.ok_injective (hNatP.symm.trans hNatFalse); subst isNatP
      have hShape2 : NativeVaultShape program_id (fold32 b.u b.s b.v b.w b.lamportPost root.pre l2 vaultKey) := by
        rw [hL2V]; exact hShape
      have hL3 : NativeVaultShape program_id (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultKey) ∧
          (root.pre vaultKey).copied_lamports.val ≤ (fold32 b.u b.s b.v b.w b.lamportPost root.pre l3 vaultKey).copied_lamports.val := by
        cases hpl : plan with
        | none =>
          rw [hpl] at hs32
          obtain ⟨_, hl3⟩ := settleTrace32_none_inv solana r1 r2 accounts masterAcc layout.token_start l2 l3 hs32
          rw [hl3, hL2V]; exact ⟨hShape, le_refl _⟩
        | some wp =>
          cases wp with
          | Native np =>
            rw [hpl] at hPlanW; exfalso
            unfold pair_forest.plan_terminal_withdrawal_v1 at hPlanW
            cases hPub : inputs.request.public <;> rw [hPub] at hPlanW
            · cases core.result.Result.Ok.inj (Result.ok_injective hPlanW)
            · simp only [Bool.false_eq_true, ↓reduceIte] at hPlanW; trace_steps hPlanW
              all_goals cases core.result.Result.Ok.inj (Result.ok_injective hPlanW)
          | Spl sp =>
            rw [hpl] at hs32 hPlanW
            have hSpTok := terminal_spl_plan_program_id b.metas program_id b.token b.tokenId
              accounts masterAcc inputs.master inputs.request layout.token_start inputs.hints false rent sp hPlanW
            obtain ⟨hS3, hL3⟩ := terminal_spl_settle_preserves_vault_nondebiting b.ownerRow b.hPoolNeTok
              r1 r2 accounts masterAcc layout.token_start sp hSpTok l2 l3 hs32 root.pre vaultKey hShape2
            rw [hL2V] at hL3; exact ⟨hS3, hL3⟩
      have hL4 : NativeVaultShape program_id (fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 vaultKey) ∧
          (root.pre vaultKey).copied_lamports.val ≤ (fold32 b.u b.s b.v b.w b.lamportPost root.pre l4 vaultKey).copied_lamports.val := by
        cases hfp : feePlan with
        | none => rw [hfp] at hf32; rw [← hf32.2]; exact hL3
        | some fp =>
          cases fp with
          | Native fnp =>
            rw [hfp] at hPlanF; exfalso
            unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at hPlanF
            cases hHF : inputs.has_fee <;> rw [hHF] at hPlanF
            · simp only [Bool.false_eq_true, ↓reduceIte] at hPlanF
              cases core.result.Result.Ok.inj (Result.ok_injective hPlanF)
            · simp only [↓reduceIte] at hPlanF
              obtain ⟨r, hr, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
              cases r with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hPlanF
                obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
              | Ok val =>
                have hValSpl : ∃ fsp, val = .Spl fsp := by
                  unfold pair_forest.plan_terminal_fee_v1 at hr
                  simp only [Bool.false_eq_true, ↓reduceIte] at hr; trace_steps hr
                  all_goals exact ⟨_, (core.result.Result.Ok.inj (Result.ok_injective hr)).symm⟩
                obtain ⟨fsp, rfl⟩ := hValSpl
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hPlanF
                cases plan with
                | none => have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
                | some wp =>
                  cases wp with
                  | Native _ => have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
                  | Spl _ =>
                    obtain ⟨o, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
                    cases o with
                    | none => dsimp only at hPlanF; obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
                    | some _ =>
                      dsimp only at hPlanF
                      obtain ⟨o1, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF
                      cases o1 with
                      | none => dsimp only at hPlanF; obtain ⟨_, _, hPlanF⟩ := bind_ok_inv _ _ _ hPlanF; cases Result.ok_injective hPlanF
                      | some _ => dsimp only at hPlanF; have hE := core.result.Result.Ok.inj (Result.ok_injective hPlanF); injection hE with hV; cases hV
          | Spl fsp =>
            rw [hfp] at hf32 hPlanF
            have hFspTok := terminal_spl_fee_program_id b.metas program_id b.token b.tokenId
              accounts masterAcc inputs.master inputs.request layout.token_start inputs.hints
              inputs.withdrawal inputs.has_fee false plan rent fsp hPlanF
            obtain ⟨hS4, hL4⟩ := terminal_spl_fee_preserves_vault_nondebiting b.ownerRow b.hPoolNeTok
              r2 () accounts masterAcc layout.token_start inputs.withdrawal fsp hFspTok l3 l4 hf32
              root.pre vaultKey hL3.1
            exact ⟨hS4, le_trans hL3.2 hL4⟩
      rw [hEnd, hOutEq]; exact hL4

/-! ## 8. Master R4-Derivation Structure & Theorem (`RuntimePoolVaultEffect33`) -/

/-- Repaired R4 conclusion structure whose EVERY SINGLE FIELD is **PROVED AS A THEOREM** from
`FaithfulPoolVaultBundle` (`AspisContracts.RuntimeFaithfulPool33` + companion adopted rows +
the 3 documented non-`RuntimeFaithfulPool33` facts `hRentEq`, `lamportsCarried`, `hDepositReadback`). -/
structure RuntimePoolVaultEffect33With
    (post : TransferLamportsPostState)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (before after : PhysicalAccountState)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) : Prop where
  hRow : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 post
  hRentEq : ∀ rent : solana_rent.Rent,
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    ∃ rU64 : U64, solana_rent.Rent.minimum_balance rent 0#usize = .ok rU64 ∧ rentMin ≤ rU64.val
  hBeforeSync : ∀ (i : Usize) (acc : solana_account_info.AccountInfo) (lam : U64),
    Slice.index_usize accounts i = .ok acc →
    solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
    (before acc.key).copied_lamports = lam
  hDepositSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.DepositInputsV1)
      (plan1 : vault.NativeDepositTransferPlanV1)
      (infos : Array solana_account_info.AccountInfo 3#usize)
      (source_after vault_after : account_write.AccountCopyV1),
    NativeVaultShape program_id (before vaultKey) →
    HasPoolMagic instruction_data 65#u8 83#u8 56#u8 68#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    NativeDepositForwardRun solana program_id accounts instruction_data rent ()
      inputs plan1 infos source_after vault_after () →
    plan1.vault = vaultKey →
    (before vaultKey).copied_lamports = plan1.vault_before ∧
    after vaultKey = vault_after
  hWithdrawSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc destAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = true →
    inputs.has_fee = false →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc →
    account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    after vaultKey = post vaultAcc destAcc wplan.amount before vaultKey
  hTransferFeeSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc payAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (fplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = false →
    inputs.has_fee = true →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true none rent = .ok (.Ok (some (.Native fplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok payAcc →
    account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    after vaultKey = post vaultAcc payAcc fplan.amount before vaultKey
  hWithdrawFeeSync : ∀ (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (masterAcc vaultAcc destAcc payAcc : solana_account_info.AccountInfo)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (wplan fplan : vault.NativeWithdrawalTransferPlanV1),
    HasPoolMagic instruction_data 65#u8 83#u8 81#u8 56#u8 →
    solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
    pair_forest.load_terminal_inputs_v1 program_id accounts instruction_data = .ok (.Ok inputs) →
    Slice.index_usize accounts 0#usize = .ok masterAcc →
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok true →
    inputs.withdrawal = true →
    inputs.has_fee = true →
    pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
      inputs.withdrawal inputs.has_fee true inputs.hints = .ok (.Ok layout) →
    pair_forest.plan_terminal_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints true rent =
      .ok (.Ok (some (.Native wplan))) →
    pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts masterAcc
      inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
      inputs.has_fee true (some (.Native wplan)) rent = .ok (.Ok (some (.Native fplan))) →
    Slice.index_usize accounts layout.token_start = .ok vaultAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok destAcc →
    Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 2#usize) = .ok payAcc →
    account_write.transfer_lamports_v1 vaultAcc destAcc wplan.amount = .ok (.Ok ()) →
    account_write.transfer_lamports_v1 vaultAcc payAcc fplan.amount = .ok (.Ok ()) →
    vaultAcc.key = vaultKey →
    (destAcc.key = payAcc.key →
      (before payAcc.key).copied_lamports.val + wplan.amount.val + fplan.amount.val < 2 ^ 64) ∧
    after vaultKey = post vaultAcc payAcc fplan.amount (post vaultAcc destAcc wplan.amount before) vaultKey
  hDisjointNonDebiting :
    PoolVaultDisjointCall program_id vaultKey accounts instruction_data →
    NonDebitingVaultTransition program_id vaultKey before after

/-- **MASTER R4 DERIVATION THEOREM (frozen syscall env `frozenSyscalls7`)**:
Derives the complete `RuntimePoolVaultEffect33With b.lamportPost` for a successful top-level Pool
invocation `root : Execution21` (`processor.process_instruction = .ok (.Ok ())`) directly from
`FaithfulPoolVaultBundle frozenSyscalls7` (centered on adopted `AspisContracts.RuntimeFaithfulPool33`)! -/
theorem runtimePoolVaultEffect33_of_faithful33
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (accounts : Slice solana_account_info.AccountInfo)
    (instruction_data : Slice U8) (root : Execution21)
    (hSucc : root.RootSuccess)
    (hOk : processor.process_instruction program_id accounts instruction_data = .ok (.Ok ()))
    (b : FaithfulPoolVaultBundle frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data root) :
    RuntimePoolVaultEffect33With b.lamportPost program_id vaultKey rentMin root.pre root.post accounts instruction_data := by
  have hProc : processAt7 frozenSyscalls7 program_id accounts instruction_data = .ok (.Ok ()) := hOk
  refine
    { hRow := b.lamportBoundary
      hRentEq := b.hRentEq
      hBeforeSync := faithful33_before_sync b.entryLamports b.lamportsCarried
      hDepositSync := fun rent inputs plan1 infos sa va hShape hM hR hRun hVK =>
        faithful33_deposit_sync frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data
          root hSucc hProc b hShape rent inputs plan1 infos sa va hM hR hRun hVK
      hWithdrawSync := fun rent inputs mA vA dA lay wp hM hR hL hMa hN hW hNF hLa hWP hV hD hTr hVK =>
        faithful33_withdraw_sync frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data
          root hSucc hProc b rent inputs mA vA dA lay wp hM hR hL hMa hN hW hNF hLa hWP hV hD hTr hVK
      hTransferFeeSync := fun rent inputs mA vA pA lay fp hM hR hL hMa hN hNW hHF hLa hFP hV hP hTr hVK =>
        faithful33_transfer_fee_sync frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data
          root hSucc hProc b rent inputs mA vA pA lay fp hM hR hL hMa hN hNW hHF hLa hFP hV hP hTr hVK
      hWithdrawFeeSync := fun rent inputs mA vA dA pA lay wp fp hM hR hL hMa hN hW hHF hLa hWP hFP hV hD hP hTrW hTrF hVK =>
        faithful33_withdraw_fee_sync frozenSyscalls7 program_id vaultKey rentMin accounts instruction_data
          root hSucc hProc b rent inputs mA vA dA pA lay wp fp hM hR hL hMa hN hW hHF hLa hWP hFP hV hD hP hTrW hTrF hVK
      hDisjointNonDebiting := fun hDisj =>
        faithful33_disjoint_nondebiting frozenSyscalls7 program_id vaultKey rentMin accounts
          instruction_data root hSucc hProc b hDisj }

end AspisE2E.FaithfulVaultEffect
end
