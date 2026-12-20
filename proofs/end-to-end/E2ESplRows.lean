import E2EAdoptedRows20261219
import AspisVaultSequenceSolvency17
import AspisPoolWithdrawalModel
import AspisWithdrawBytes24

/-!
# E2ESplRows — SPL Vault Specification, Physical State Invariant, and Adopted SPL Runtime Rows

Defines the legacy SPL Token vault domain (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only;
Token-2022 and its extensions are out of scope) and the **five ADOPTED (owner, 20 Dec 2026)**
runtime / legacy SPL Token program rows needed to extend V1 end-to-end soundness (`theoremA5`,
`theoremB6_*`) from native SOL pools to legacy SPL Token pools on the frozen HVZK pin
(`1b85fbcc301`), repaired after `docs/end-to-end/AUDIT-SPL.md` and `docs/end-to-end/AUDIT-SPL-2.md`
and audited `PASS-WITH-SCOPE` in `docs/end-to-end/AUDIT-SPL-3.md`.

**STATUS OF EVERY NEW ROW IN THIS FILE: ADOPTED (owner, 20 Dec 2026).**
Scope: legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only; `SPL3-S1` (256-bit SHA-256
cross-program PDA / `create_with_seed` non-collision scope on `SPL-R4`); `SPL3-S2` (four explicit
pre-genesis deployment premises on `*_from_as8i_genesis`).
Exact texts, plain-English explanations, source citations (`solana-program/token` commit
`3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, Agave `4.2.1` `program-runtime/src/cpi.rs`,
`solana-system-program-4.2.1/src/system_processor.rs`, `solana-transaction-context-4.2.1/src/instruction_accounts.rs`,
`solana-transaction-4.1.5/src/lib.rs`, `solana-pubkey-2.4.0/src/lib.rs`, and
`programs/aspis-pool/src/account_write.rs`), coverage boundaries, and satisfiability/refutability
summaries are recorded in `docs/end-to-end/SPL-ROWS-PROPOSED.md` (historical filename retained to
preserve audit links).

Summary of the five ADOPTED rows (owner, 20 Dec 2026):
1. **SPL-R1 (`SignedCopyTwoCpiReadbackRow32`)**: Agave post-CPI readback for the two SPL Pool
   copy wrappers `account_write::invoke_signed_copy_two_v1` (SPL withdrawals/fees) and
   `account_write::invoke_copy_v1` (SPL vault `InitializeAccount3` in `AS8I`).
2. **SPL-R2 (`TokenCpiOwnerWriteRow`)**: Agave System program (`ix.program_id = system`,
   `system ≠ token`, `pool ≠ token`) non-owner write exclusion for `token`-owned accounts and
   `SafeAuthorityOwner` preservation across `SystemSafeOwnerIx` (including `allocate_with_seed`
   guarded by `owner = system ∨ owner = pool ∨ (owner = token ∧ space ≠ 355)`, closing SPL2-F1)
   and the empty-data two-step `allocate(target, space); assign(target, token)` sequence
   (`(before target).copied_data.deref.val.length = 0`, closing SPL2-F3).
3. **SPL-R3 (`SplTokenProgramPoolCpiRow`)**: Legacy SPL Token program (`Tokenkeg`) semantics on
   Pool-emitted tag-18 (`InitializeAccount3`) and tag-12 (`TransferChecked`) CPIs against live clean
   non-native token accounts under a canonical Pool PDA authority with `SafeAuthorityOwner` (in
   `SplVaultShape`) and non-signer `sv.authority` in `infos`.
4. **SPL-R4 (`NonPoolSplTokenCustodyRow`)**: Combined Agave owner-write + legacy SPL Token
   authority-signer custody rule for committed non-Pool roots (`NoPool44 pool root`), narrowed to
   vaults satisfying `SplVaultSpecValid` and `SafeAuthorityOwner pool token system` in
   `SplVaultShape` (closing SPL2-F2 third-program authority hijack; proved from pinned Pool `AS8I`
   code for real Aspis vaults in `E2ESplGenesisBridge.lean`, closing SPL2-F4).
5. **SPL-R5 (`RootPdaNonSignerRow`)**: Agave top-level transaction signature provenance for
   canonical off-curve Pool PDAs: no root instruction carries `a.is_signer = true` for `sv.authority`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.NativeSol AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisE2E.Adopted20261219 AspisE2E.PortH.ProposedRuntime

/-! ## 1. SPL Token Vault Specification, Authority Preconditions, Shape, and Amount Projection -/

/-- Canonical Solana incinerator address (`1nc1nerator11111111111111111111111111111111`), which
legacy `Tokenkeg` `process_burn` (`processor.rs:620`) and `process_close_account` (`processor.rs:689`)
exempt from `validate_owner`. -/
def SOLANA_INCINERATOR_ID : Result solana_pubkey.Pubkey :=
  solana_pubkey.Pubkey.from_str_const (toStr "1nc1nerator11111111111111111111111111111111")

/-- Non-Multisig predicate for a vault authority account: in legacy `Tokenkeg`
(`solana-program/token` commit `3d53b934...`, `program/src/processor.rs:998-1018`, `validate_owner`),
the multisig branch triggers if and only if `owner == crate::id()` (`token`) and
`data_len() == Multisig::get_packed_len()` (`355`). -/
def NotTokenMultisig (token : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  ¬ (a.copied_owner = token ∧ a.copied_data.deref.val.length = 355)

/-- Any account whose owner differs from `token` (in particular, any unallocated System-owned
off-curve Pool PDA authority at genesis) satisfies `NotTokenMultisig`. -/
theorem notTokenMultisig_of_owner_ne {token : solana_pubkey.Pubkey}
    {a : account_write.AccountCopyV1} (hNe : a.copied_owner ≠ token) :
    NotTokenMultisig token a :=
  fun h => hNe h.1

/-- Any account whose data length differs from `355` (in particular, a 0-byte genesis PDA or a
165-byte token account) satisfies `NotTokenMultisig`. -/
theorem notTokenMultisig_of_len_ne {token : solana_pubkey.Pubkey}
    {a : account_write.AccountCopyV1} (hNe : a.copied_data.deref.val.length ≠ 355) :
    NotTokenMultisig token a :=
  fun h => hNe h.2

/-- Any transition preserving `copied_owner` and `copied_data` length preserves `NotTokenMultisig`. -/
theorem notTokenMultisig_of_same_owner_len {token : solana_pubkey.Pubkey}
    {b a : account_write.AccountCopyV1}
    (hOwn : a.copied_owner = b.copied_owner)
    (hLen : a.copied_data.deref.val.length = b.copied_data.deref.val.length)
    (hB : NotTokenMultisig token b) :
    NotTokenMultisig token a := by
  intro ⟨ho, hl⟩
  exact hB ⟨hOwn.symm.trans ho, hLen.symm.trans hl⟩

/-- Safe owner invariant for a legacy SPL vault authority account (`SPL2-F2` repair):
`a` is owned by `system`, `pool`, or `token`, AND is not a 355-byte `token`-owned Multisig
(`NotTokenMultisig token a`).

Excludes every third program `thirdProg ∉ {system, pool, token}` from owning `sv.authority`.
On real Agave `4.2.1` + legacy `Tokenkeg`:
- If `copied_owner = system`: only System program can resize or reassign `sv.authority`, and
  System `allocate`/`assign`/`create_account` require `sv.authority` to sign (impossible for an
  off-curve Pool PDA under `NoPool44` up to SHA-256 cross-program PDA / `create_with_seed`
  collision).
- If `copied_owner = pool`: under `NoPool44`, `pool` is never invoked, so Agave's owner-write
  rule forbids modifying `sv.authority`'s owner or data.
- If `copied_owner = token` with `data_len ≠ 355`: legacy `Tokenkeg` never reallocates or
  reassigns accounts, so `sv.authority` can never become a 355-byte Multisig. -/
def SafeAuthorityOwner (pool token system : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  (a.copied_owner = system ∨ a.copied_owner = pool ∨ a.copied_owner = token) ∧
  NotTokenMultisig token a

theorem safeAuthorityOwner_notTokenMultisig {pool token system : solana_pubkey.Pubkey}
    {a : account_write.AccountCopyV1} (h : SafeAuthorityOwner pool token system a) :
    NotTokenMultisig token a :=
  h.2

theorem safeAuthorityOwner_of_system {pool token system : solana_pubkey.Pubkey}
    (hSysNeTok : system ≠ token) {a : account_write.AccountCopyV1}
    (hOwn : a.copied_owner = system) :
    SafeAuthorityOwner pool token system a :=
  ⟨Or.inl hOwn, notTokenMultisig_of_owner_ne (by rw [hOwn]; exact hSysNeTok)⟩

theorem safeAuthorityOwner_of_pool {pool token system : solana_pubkey.Pubkey}
    (hPoolNeTok : pool ≠ token) {a : account_write.AccountCopyV1}
    (hOwn : a.copied_owner = pool) :
    SafeAuthorityOwner pool token system a :=
  ⟨Or.inr (Or.inl hOwn), notTokenMultisig_of_owner_ne (by rw [hOwn]; exact hPoolNeTok)⟩

theorem safeAuthorityOwner_of_token_len_ne {pool token system : solana_pubkey.Pubkey}
    {a : account_write.AccountCopyV1}
    (hOwn : a.copied_owner = token) (hLen : a.copied_data.deref.val.length ≠ 355) :
    SafeAuthorityOwner pool token system a :=
  ⟨Or.inr (Or.inr hOwn), notTokenMultisig_of_len_ne hLen⟩

theorem safeAuthorityOwner_of_same_owner_len {pool token system : solana_pubkey.Pubkey}
    {b a : account_write.AccountCopyV1}
    (hOwn : a.copied_owner = b.copied_owner)
    (hLen : a.copied_data.deref.val.length = b.copied_data.deref.val.length)
    (hB : SafeAuthorityOwner pool token system b) :
    SafeAuthorityOwner pool token system a :=
  ⟨by rw [hOwn]; exact hB.1, notTokenMultisig_of_same_owner_len hOwn hLen hB.2⟩

/-- Tracked SPL token vault specification (analogue of `NativeVaultSpec`).
Carries the canonical vault token account key, mint key, canonical Pool vault-authority PDA,
and initial post-genesis account image. -/
structure SplVaultSpec where
  vaultKey : solana_pubkey.Pubkey
  mint : solana_pubkey.Pubkey
  authority : solana_pubkey.Pubkey
  initial : account_write.AccountCopyV1

/-- Well-formedness of an `SplVaultSpec` against `(pool, token, system)`:
1. `sv.initial` is a legacy `Tokenkeg`-owned, 165-byte, initialized, clean (`has_delegate = false`,
   `delegated_amount = 0`, `has_close_authority = false`, `is_native = false`) token account
   for `(sv.mint, sv.authority)` (`Initial11`);
2. `sv.authority` is a canonical off-curve Pool vault-authority PDA (`Canonical11 pool sv.authority`);
3. `sv.authority` is neither `system` nor the Solana incinerator address (closing the `process_burn`
   and `process_close_account` exemptions in legacy `Tokenkeg` `processor.rs:620,689`). -/
def SplVaultSpecValid (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec) : Prop :=
  Initial11 token sv.mint sv.authority sv.initial ∧
  Canonical11 pool sv.authority ∧
  sv.authority ≠ system ∧
  (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)

/-- Physical state invariant for a tracked legacy SPL Token vault (analogue of `NativeVaultShape`).
Preserves ownership of `sv.vaultKey` by `token`, all non-amount/non-state custody bytes (`mint`,
`authority`, `delegate`, `is_native`, `delegated_amount`, `close_authority`), liveness (`Initialized`
[1] or `Frozen` [2], so mint freeze/thaw cannot break the invariant without closing the account),
and `SafeAuthorityOwner pool token system (st sv.authority)` (excluding both a 355-byte `Tokenkeg`
Multisig authority AND any third-program owner `thirdProg ∉ {system, pool, token}`, closing
`SPL2-F2`). -/
def SplVaultShape (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (st : PhysicalAccountState) : Prop :=
  (st sv.vaultKey).copied_owner = token ∧
  custodyConfigurationBytes (st sv.vaultKey) = custodyConfigurationBytes sv.initial ∧
  Live11 (st sv.vaultKey) ∧
  SafeAuthorityOwner pool token system (st sv.authority)

/-- Physical SPL token balance (little-endian `u64` at bytes `[64..72]` of a 165-byte token account). -/
def splVaultAmount (a : account_write.AccountCopyV1) : Nat :=
  ledgerValue3 a

/-- A real Aspis vault state with `st sv.vaultKey = sv.initial` and safe authority owner
(e.g., an unallocated System-owned off-curve Pool PDA at genesis, where `copied_owner = system ≠ token`
and data length is `0`) satisfies `SplVaultShape`. -/
theorem splVaultShape_initial {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {st : PhysicalAccountState}
    (hValid : SplVaultSpecValid pool token system sv)
    (hVault : st sv.vaultKey = sv.initial)
    (hAuth : SafeAuthorityOwner pool token system (st sv.authority)) :
    SplVaultShape pool token system sv st := by
  refine ⟨?_, ?_, ?_, hAuth⟩
  · rw [hVault]; exact hValid.1.1
  · rw [hVault]
  · rw [hVault]; exact initial_live13 token sv.mint sv.authority sv.initial hValid.1

/-- Convenience corollary for real Aspis deployments whose authority PDA starts System-owned
(e.g., 0-byte unallocated PDA at genesis) with `system ≠ token`. -/
theorem splVaultShape_initial_of_auth_system {pool token system : solana_pubkey.Pubkey}
    {sv : SplVaultSpec} {st : PhysicalAccountState}
    (hSysNeTok : system ≠ token)
    (hValid : SplVaultSpecValid pool token system sv)
    (hVault : st sv.vaultKey = sv.initial)
    (hAuthSys : (st sv.authority).copied_owner = system) :
    SplVaultShape pool token system sv st :=
  splVaultShape_initial hValid hVault (safeAuthorityOwner_of_system hSysNeTok hAuthSys)

theorem splVaultAmount_some {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {st : PhysicalAccountState}
    (hValid : SplVaultSpecValid pool token system sv) (hShape : SplVaultShape pool token system sv st) :
    vaultAmount1 (st sv.vaultKey) = some (splVaultAmount (st sv.vaultKey)) ∧
    (st sv.vaultKey).copied_data.deref.val.length = 165 := by
  have hSome := custody_amount16 token sv.mint sv.authority sv.initial (st sv.vaultKey)
    hValid.1 hShape.2.1 hShape.2.2.1
  refine ⟨hSome, ?_⟩
  unfold vaultAmount1 at hSome
  split_ifs at hSome with hLen
  · exact hLen

/-- Helper: decoding 8 little-endian bytes via `core.num.U64.from_le_bytes` equals `littleEndian1`. -/
theorem u64_from_le_bytes_val (arr : Array U8 8#usize) :
    (core.num.U64.from_le_bytes arr).val = littleEndian1 arr.val :=
  AspisRefine.BorrowFix24.u64_from_bytes24 arr

private theorem try_branch_ok_eq {α ε : Type} {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rfl
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

/-- Any account data accepted by `vault.parse_legacy_token_account_v1` has length 165,
`vaultAmount1 a = some parsed.amount.val`, `splVaultAmount a = parsed.amount.val`, and
`stateByte11 a = some 1#u8` (hence `Live11 a`). -/
theorem parse_legacy_token_account_facts
    (a : account_write.AccountCopyV1) (parsed : vault.LegacyTokenAccountV1)
    (hParse : vault.parse_legacy_token_account_v1 a.copied_data.deref = .ok (.Ok parsed)) :
    a.copied_data.deref.val.length = 165 ∧
    vaultAmount1 a = some parsed.amount.val ∧
    splVaultAmount a = parsed.amount.val ∧
    stateByte11 a = some 1#u8 := by
  have hLen165 : a.copied_data.deref.val.length = 165 := token_parse_length _ parsed hParse
  have hState : stateByte11 a = some 1#u8 := by
    have hp := hParse
    unfold vault.parse_legacy_token_account_v1 at hp
    accepted_steps hp
    all_goals
      have checked : ∃ x : U8,
          Slice.index_usize a.copied_data.deref vault.TOKEN_ACCOUNT_STATE_OFFSET = .ok x ∧
          ¬ (x != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = true :=
        ⟨_, by assumption, by assumption⟩
      obtain ⟨x, index, ne⟩ := checked
      have eq : x = vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED := by
        simpa only [bne_iff_ne, not_not] using ne
      rw [eq] at index
      simp only [Slice.index_usize, vault.TOKEN_ACCOUNT_STATE_OFFSET,
        vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED] at index
      cases lookup : a.copied_data.deref.val[108]? with
      | none => simp [lookup] at index
      | some value =>
        simp [lookup] at index
        simpa [stateByte11, List.head?_drop, lookup] using index
  have hAmt : parsed.amount.val = littleEndian1 ((a.copied_data.deref.val.drop 64).take 8) := by
    have hp := hParse
    unfold vault.parse_legacy_token_account_v1 at hp
    accepted_steps hp
    all_goals
      have hParsedEq := core.result.Result.Ok.inj (Result.ok_injective hp)
      subst hParsedEq
      have hArr : ∃ (s5 : Slice U8)
          (r5 : core.result.Result (Array U8 8#usize) solana_program_error.ProgramError)
          (arr : Array U8 8#usize),
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            a.copied_data.deref
            { start := vault.TOKEN_ACCOUNT_AMOUNT_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATE_OFFSET } = .ok s5 ∧
          vault.token_array 8#usize s5 = .ok r5 ∧
          core.result.Result.Insts.CoreOpsTry.branch r5 = .ok (.Continue arr) ∧
          Aeneas.Std.lift (core.num.U64.from_le_bytes arr) = .ok _ :=
        ⟨_, _, _, by assumption, by assumption, by assumption, by assumption⟩
      obtain ⟨s5, r5, arr, hIdx5, hTokArr, hBr5, hLift⟩ := hArr
      rw [try_branch_ok_eq hBr5] at hTokArr
      have hAmtEq : core.num.U64.from_le_bytes arr = _ := Result.ok_injective hLift
      rw [← hAmtEq, u64_from_le_bytes_val]
      have hs5Val : s5.val = (a.copied_data.deref.val.drop 64).take 8 := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
          vault.TOKEN_ACCOUNT_AMOUNT_OFFSET, vault.TOKEN_ACCOUNT_DELEGATE_OFFSET] at hIdx5
        split at hIdx5
        · have he := Result.ok_injective hIdx5
          rw [← he]
          simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
        · exact False.elim (by have hm := congrArg Result.match hIdx5; simp at hm)
      have hArrVal : arr.val = s5.val := by
        unfold vault.token_array at hTokArr
        simp only [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err] at hTokArr
        split at hTokArr
        · simp only [bind_tc_eq, bind_ok] at hTokArr
          have he := core.result.Result.Ok.inj (Result.ok_injective hTokArr)
          rw [← he]; simp [Array.from_val]
        · simp only [bind_tc_eq, bind_ok] at hTokArr
          obtain ⟨_, _, hErr⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTokArr
          cases Result.ok_injective hErr
      rw [hArrVal, hs5Val]
  have hVA : vaultAmount1 a = some parsed.amount.val := by
    simp only [vaultAmount1, hLen165, ↓reduceIte, hAmt]
  exact ⟨hLen165, hVA, by simp [splVaultAmount, ledgerValue3, hVA], hState⟩

/-- Non-debiting SPL vault transition: preserves `SplVaultShape` (including `SafeAuthorityOwner`
on `sv.authority`) and does not decrease `splVaultAmount`. -/
def NonDebitingSplTransition (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (b a : PhysicalAccountState) : Prop :=
  SplVaultShape pool token system sv b →
    SplVaultShape pool token system sv a ∧
    splVaultAmount (b sv.vaultKey) ≤ splVaultAmount (a sv.vaultKey)

/-- Any transition preserving `copied_owner` and `copied_data` at `sv.vaultKey` and preserving
`SafeAuthorityOwner` at `sv.authority` is non-debiting. -/
theorem nonDebitingSpl_of_same_owner_data {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {b a : PhysicalAccountState}
    (hOwn : (a sv.vaultKey).copied_owner = (b sv.vaultKey).copied_owner)
    (hData : (a sv.vaultKey).copied_data = (b sv.vaultKey).copied_data)
    (hAuth : SafeAuthorityOwner pool token system (b sv.authority) →
      SafeAuthorityOwner pool token system (a sv.authority)) :
    NonDebitingSplTransition pool token system sv b a := by
  intro hShape
  refine ⟨⟨hOwn.trans hShape.1, ?_, ?_, hAuth hShape.2.2.2⟩, ?_⟩
  · unfold custodyConfigurationBytes at *; rw [hOwn, hData]; exact hShape.2.1
  · unfold Live11 stateByte11 at *; rw [hData]; exact hShape.2.2.1
  · unfold splVaultAmount ledgerValue3 vaultAmount1; rw [hData]

/-- Composition of two non-debiting SPL vault transitions. -/
theorem nonDebitingSpl_trans {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {s0 s1 s2 : PhysicalAccountState}
    (h1 : NonDebitingSplTransition pool token system sv s0 s1)
    (h2 : NonDebitingSplTransition pool token system sv s1 s2) :
    NonDebitingSplTransition pool token system sv s0 s2 := by
  intro hShape
  obtain ⟨hS1, hL1⟩ := h1 hShape
  obtain ⟨hS2, hL2⟩ := h2 hS1
  exact ⟨hS2, Nat.le_trans hL1 hL2⟩

/-- `FailedTransactionRow43` (already adopted in `AdoptedTxRows`) preserves SPL vault shape
(including `SafeAuthorityOwner` on `sv.authority`) and token balance. -/
theorem failedTx_nonDebitingSpl {pool system token : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {t : Transaction21}
    (hFail : FailedTransactionRow43 system t)
    (hCom : t.committed = false)
    (hTokNeSys : token ≠ system) :
    NonDebitingSplTransition pool token system sv t.before t.after := by
  intro hShape
  have hAfter : t.after = t.rolledBack := by simp [Transaction21.after, hCom]
  rw [hAfter]
  have hNotSys : (t.before sv.vaultKey).copied_owner ≠ system := by
    rw [hShape.1]; exact hTokNeSys
  have hOwnAll : ∀ k, (t.rolledBack k).copied_owner = (t.before k).copied_owner := by
    obtain ⟨_, _, _, _, hO, _, _, _⟩ := hFail; exact hO
  have hData : (t.rolledBack sv.vaultKey).copied_data = (t.before sv.vaultKey).copied_data :=
    failed_vault_data43 system sv.vaultKey t hFail hNotSys
  have hAuthPres : SafeAuthorityOwner pool token system (t.before sv.authority) →
      SafeAuthorityOwner pool token system (t.rolledBack sv.authority) := by
    intro hSafe
    refine ⟨by rw [hOwnAll sv.authority]; exact hSafe.1, ?_⟩
    intro ⟨hO, hL⟩
    have hBefOwn : (t.before sv.authority).copied_owner = token := (hOwnAll sv.authority).symm.trans hO
    have hAuthNotSys : (t.before sv.authority).copied_owner ≠ system := by rw [hBefOwn]; exact hTokNeSys
    have hAuthData := failed_vault_data43 system sv.authority t hFail hAuthNotSys
    rw [hAuthData] at hL
    exact hSafe.2 ⟨hBefOwn, hL⟩
  exact nonDebitingSpl_of_same_owner_data (hOwnAll sv.vaultKey) hData hAuthPres hShape

/-- `preprocess13` (already adopted in `AdoptedTxRows`) preserves SPL vault shape
(including `SafeAuthorityOwner` on `sv.authority`) and token balance. -/
theorem preprocess13_nonDebitingSpl {pool system token : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {t : Transaction21}
    (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (hTokNeSys : token ≠ system) :
    NonDebitingSplTransition pool token system sv t.before t.entry := by
  intro hShape
  obtain ⟨hOwn, hData | hSys⟩ := hPre.2 sv.vaultKey
  · have hAuthPres : SafeAuthorityOwner pool token system (t.before sv.authority) →
        SafeAuthorityOwner pool token system (t.entry sv.authority) := by
      intro hSafe
      obtain ⟨hAOwn, hAData | hASys⟩ := hPre.2 sv.authority
      · refine ⟨by rw [hAOwn]; exact hSafe.1, ?_⟩
        intro ⟨hAO, hAL⟩
        have hBefOwn : (t.before sv.authority).copied_owner = token := hAOwn.symm.trans hAO
        rw [hAData] at hAL
        exact hSafe.2 ⟨hBefOwn, hAL⟩
      · refine ⟨by rw [hAOwn]; exact hSafe.1, ?_⟩
        intro ⟨hAO, _⟩
        exact hTokNeSys ((hAOwn.symm.trans hAO).symm.trans hASys)
    exact nonDebitingSpl_of_same_owner_data hOwn hData hAuthPres hShape
  · exact False.elim (hTokNeSys (hShape.1.symm.trans hSys))

/-- `transferLamportsPoolFnV2` (already adopted in `DoubleSpendRowsE2E`) preserves `copied_owner`
and `copied_data` for ALL accounts, hence never alters any SPL vault's shape (including
`SafeAuthorityOwner` on `sv.authority`) or token amount. -/
theorem transferLamports_preserves_spl {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {lp : TransferLamportsPostState}
    (hLamBnd : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lp)
    (fromAcc toAcc : solana_account_info.AccountInfo) (amount : U64)
    (st : PhysicalAccountState)
    (hNe : fromAcc.key ≠ toAcc.key)
    (hSub : amount.val ≤ (st fromAcc.key).copied_lamports.val)
    (hAdd : (st toAcc.key).copied_lamports.val + amount.val < 2 ^ 64)
    (hTr : account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())) :
    NonDebitingSplTransition pool token system sv st (lp fromAcc toAcc amount st) := by
  have hEff := hLamBnd fromAcc toAcc amount st hNe hSub hAdd hTr
  have hSameOD : ∀ k,
      (lp fromAcc toAcc amount st k).copied_owner = (st k).copied_owner ∧
      (lp fromAcc toAcc amount st k).copied_data = (st k).copied_data := by
    intro k
    by_cases hFrom : k = fromAcc.key
    · exact ⟨by rw [hFrom]; exact hEff.2.2.1, by rw [hFrom]; exact hEff.2.2.2.1⟩
    · by_cases hTo : k = toAcc.key
      · exact ⟨by rw [hTo]; exact hEff.2.2.2.2.1, by rw [hTo]; exact hEff.2.2.2.2.2.1⟩
      · have hSame := hEff.2.2.2.2.2.2 k hFrom hTo
        exact ⟨congrArg account_write.AccountCopyV1.copied_owner hSame,
               congrArg account_write.AccountCopyV1.copied_data hSame⟩
  have hV := hSameOD sv.vaultKey
  have hA := hSameOD sv.authority
  exact nonDebitingSpl_of_same_owner_data hV.1 hV.2
    (fun hSafe => safeAuthorityOwner_of_same_owner_len hA.1 (by rw [hA.2]) hSafe)

/-- `poolWriteData` (already adopted in `DoubleSpendRowsE2E.writeBoundary`) preserves
`copied_owner` and `copied_data.length` for EVERY key (including `sv.authority`), hence preserves
`SafeAuthorityOwner` for every key. -/
theorem writeData_preserves_safeAuthorityOwner {pool token system : solana_pubkey.Pubkey}
    {w : WriteDataPostState}
    (hWriteBnd : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (acc : solana_account_info.AccountInfo) (lo hi : Usize) (bytes : Slice U8)
    (st : PhysicalAccountState)
    (hLoHi : lo.val ≤ hi.val) (hLen : hi.val - lo.val = bytes.val.length)
    (hInB : hi.val ≤ (st acc.key).copied_data.deref.val.length)
    (hOk : account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()))
    (k : solana_pubkey.Pubkey)
    (hSafe : SafeAuthorityOwner pool token system (st k)) :
    SafeAuthorityOwner pool token system (w acc lo hi bytes st k) := by
  have hEff := hWriteBnd acc lo hi bytes st hLoHi hLen hInB hOk
  by_cases hEq : k = acc.key
  · subst hEq
    have hDataLen : (w acc lo hi bytes st acc.key).copied_data.deref.val.length =
        (st acc.key).copied_data.deref.val.length := by
      rw [hEff.2.2.1]
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    exact safeAuthorityOwner_of_same_owner_len hEff.1 hDataLen hSafe
  · rw [hEff.2.2.2 k hEq]
    exact hSafe

theorem writeData_preserves_notTokenMultisig {token : solana_pubkey.Pubkey}
    {w : WriteDataPostState}
    (hWriteBnd : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (acc : solana_account_info.AccountInfo) (lo hi : Usize) (bytes : Slice U8)
    (st : PhysicalAccountState)
    (hLoHi : lo.val ≤ hi.val) (hLen : hi.val - lo.val = bytes.val.length)
    (hInB : hi.val ≤ (st acc.key).copied_data.deref.val.length)
    (hOk : account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()))
    (k : solana_pubkey.Pubkey)
    (hNM : NotTokenMultisig token (st k)) :
    NotTokenMultisig token (w acc lo hi bytes st k) := by
  have hEff := hWriteBnd acc lo hi bytes st hLoHi hLen hInB hOk
  by_cases hEq : k = acc.key
  · subst hEq
    have hDataLen : (w acc lo hi bytes st acc.key).copied_data.deref.val.length =
        (st acc.key).copied_data.deref.val.length := by
      rw [hEff.2.2.1]
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    exact notTokenMultisig_of_same_owner_len hEff.1 hDataLen hNM
  · rw [hEff.2.2.2 k hEq]
    exact hNM

/-! ## 2. ADOPTED Row SPL-R1: `SignedCopyTwoCpiReadbackRow32` (owner, 20 Dec 2026) -/

/-- Parametric form of `SignedCopyTwoCpiReadbackRow32` over arbitrary interpretations `execute`
(of `account_write::invoke_signed_copy_two_v1`) and `execCopyOne` (of `account_write::invoke_copy_v1`),
used for satisfiability and refutability witnesses. -/
def SignedCopyTwoCpiReadbackRow32For {R : Type}
    (execute : SignedCopyTwoSemantics)
    (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
      Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .pool (.invoke_signed_copy_two_v1 _ _ ix infos seeds first second (.Ok (copy1, copy2))) =>
           execute ix infos seeds first second = .ok (.Ok (copy1, copy2)) →
           (∀ a1, Slice.index_usize infos first = .ok a1 →
             s ix infos seeds st a1.key = copy1) ∧
           (∀ a2, Slice.index_usize infos second = .ok a2 →
             s ix infos seeds st a2.key = copy2)
       | .pool (.invoke_copy_v1 _ _ ix infos index (.Ok copy)) =>
           execCopyOne ix infos index = .ok (.Ok copy) →
           ∀ a, Slice.index_usize infos index = .ok a →
             u ix infos st a.key = copy
       | _ => True) ∧
      SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp (effect32 u s v w lp st e) rest

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R1**: Agave CPI readback row for the two SPL Pool copy wrappers
`account_write::invoke_signed_copy_two_v1` (SPL withdrawals and relayer fees) and
`account_write::invoke_copy_v1` (SPL vault `InitializeAccount3` in `AS8I`), mirroring owner-adopted
`SignedCopyCpiReadbackRow32` (13 Dec 2026) and `SignedCopyOwnerAndAccountReadbackRow32` (19 Dec 2026).

Source citations:
- Agave `solana-program-runtime-4.2.1/src/cpi.rs` (`cpi_common`, `update_caller_account`):
  upon a successful CPI returning `Ok(())`, Agave copies each writable non-executable callee-mutated
  account's owner, lamports, and data back into the caller's `AccountInfo` slice before returning.
- Aspis Pool CPI read wrappers: `programs/aspis-pool/src/account_write.rs:92-110` (`invoke_copy_v1`)
  and `programs/aspis-pool/src/account_write.rs:194-225` (`invoke_signed_copy_two_v1`).

Covers: along a committed Pool root's combined log `log` starting from `st`, whenever an
`invoke_signed_copy_two_v1` record returns `Ok (copy1, copy2)` matching `execute` (or an
`invoke_copy_v1` record returns `Ok copy` matching `account_write.invoke_copy_v1`), the post-CPI
physical states at the indexed account addresses equal the returned `AccountCopyV1` values.
Does not cover: SPL Token transfer semantics, Aspis settlement delta checks
(`validate_exact_withdrawal_delta_v1`, proved from `AspisX2`), or non-writable frame preservation
(already adopted as `rows.signedFrame` and `rows.frame`). -/
def SignedCopyTwoCpiReadbackRow32 {R : Type}
    (execute : SignedCopyTwoSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop :=
  SignedCopyTwoCpiReadbackRow32For execute account_write.invoke_copy_v1 u s v w lp

theorem signedCopyTwoCpiReadbackRow32_append {R : Type}
    (execute : SignedCopyTwoSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (st : PhysicalAccountState) (l1 l2 : List (Entry32 R))
    (h : SignedCopyTwoCpiReadbackRow32 execute u s v w lp st (l1 ++ l2)) :
    SignedCopyTwoCpiReadbackRow32 execute u s v w lp st l1 ∧
    SignedCopyTwoCpiReadbackRow32 execute u s v w lp (fold32 u s v w lp st l1) l2 := by
  induction l1 generalizing st with
  | nil => exact ⟨trivial, h⟩
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := h
    obtain ⟨h1, h2⟩ := ih (effect32 u s v w lp st e) hrest
    exact ⟨⟨he, h1⟩, h2⟩

/-- Non-trivial satisfiability witness for **SPL-R1 (`SignedCopyTwoCpiReadbackRow32`)**. -/
theorem signedCopyTwoCpiReadbackRow32_sat {R : Type}
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (copyFn : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → solana_pubkey.Pubkey → account_write.AccountCopyV1)
    (copyFnU : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      solana_pubkey.Pubkey → account_write.AccountCopyV1) :
    ∃ (execute : SignedCopyTwoSemantics)
      (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
        Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
      (u : InvocationPostState) (s : SignedInvocationPostState),
      (∀ ix infos seeds i1 i2 a1 a2,
        Slice.index_usize infos i1 = .ok a1 →
        Slice.index_usize infos i2 = .ok a2 →
        execute ix infos seeds i1 i2 =
          .ok (.Ok (copyFn ix infos seeds a1.key, copyFn ix infos seeds a2.key))) ∧
      (∀ ix infos i a,
        Slice.index_usize infos i = .ok a →
        execCopyOne ix infos i = .ok (.Ok (copyFnU ix infos a.key))) ∧
      ∀ (st : PhysicalAccountState) (L : List (Entry32 R)),
        SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp st L := by
  let execute : SignedCopyTwoSemantics := fun ix infos seeds i1 i2 =>
    match (Slice.index_usize infos i1).match, (Slice.index_usize infos i2).match with
    | .ok a1, .ok a2 => .ok (.Ok (copyFn ix infos seeds a1.key, copyFn ix infos seeds a2.key))
    | _, _ => .ok (.Err .InvalidAccountData)
  let execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
      Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
    fun ix infos i =>
      match (Slice.index_usize infos i).match with
      | .ok a => .ok (.Ok (copyFnU ix infos a.key))
      | _ => .ok (.Err .InvalidAccountData)
  let u : InvocationPostState := fun ix infos _ k => copyFnU ix infos k
  let s : SignedInvocationPostState := fun ix infos seeds _ k => copyFn ix infos seeds k
  refine ⟨execute, execCopyOne, u, s, ?_, ?_, ?_⟩
  · intro ix infos seeds i1 i2 a1 a2 h1 h2
    simp only [execute, h1, h2, Result.match.ok]
  · intro ix infos i a h1
    simp only [execCopyOne, h1, Result.match.ok]
  · intro st L
    induction L generalizing st with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, ih (effect32 u s v w lp st e)⟩
      cases e with
      | pool c =>
        cases c with
        | invoke_signed_copy_two_v1 _ _ ix infos seeds i1 i2 res =>
          cases res with
          | Err _ => trivial
          | Ok pair =>
            rcases pair with ⟨c1, c2⟩
            intro hExec
            refine ⟨?_, ?_⟩
            · intro a1 h1
              dsimp only [execute] at hExec; rw [h1] at hExec
              cases hm2 : (Slice.index_usize infos i2).match with
              | ok a2 =>
                simp only [Result.match.ok, hm2] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).1
              | vis _ _ => simp only [Result.match.ok, hm2] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hm2] at hExec; cases Result.ok_injective hExec
            · intro a2 h2
              dsimp only [execute] at hExec; rw [h2] at hExec
              cases hm1 : (Slice.index_usize infos i1).match with
              | ok a1 =>
                simp only [Result.match.ok, hm1] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).2
              | vis _ _ => simp only [Result.match.ok, hm1] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hm1] at hExec; cases Result.ok_injective hExec
        | invoke_copy_v1 _ _ ix infos idx res =>
          cases res with
          | Err _ => trivial
          | Ok cp =>
            intro hExec a ha
            dsimp only [execCopyOne] at hExec; rw [ha] at hExec
            simp only [Result.match.ok] at hExec
            exact core.result.Result.Ok.inj (Result.ok_injective hExec)
        | _ => trivial
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial
      | TRANSFER_LAMPORTS _ _ _ _ => trivial

/-- Non-trivial refutation witness for **SPL-R1 (`SignedCopyTwoCpiReadbackRow32`)**. -/
theorem signedCopyTwoCpiReadbackRow32_refutable {R : Type} (r0 : R)
    (u v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (ix : solana_instruction.Instruction) (acc : solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (owner : solana_pubkey.Pubkey) :
    ∃ (execute : SignedCopyTwoSemantics)
      (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
        Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
      (s : SignedInvocationPostState)
      (st : PhysicalAccountState) (L : List (Entry32 R)),
      ¬ SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp st L := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let copy0 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 0#u64, copied_data := emptyVec }
  let copy1 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 1#u64, copied_data := emptyVec }
  let infos : Slice solana_account_info.AccountInfo := Slice.from [acc] (by scalar_tac)
  let execute : SignedCopyTwoSemantics := fun _ _ _ _ _ => .ok (.Ok (copy1, copy1))
  let execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
      Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError) :=
    fun _ _ _ => .ok (.Err .InvalidAccountData)
  let s : SignedInvocationPostState := fun _ _ _ _ _ => copy0
  let st : PhysicalAccountState := fun _ => copy0
  let L : List (Entry32 R) :=
    [.pool (.invoke_signed_copy_two_v1 r0 r0 ix infos seeds 0#usize 0#usize (.Ok (copy1, copy1)))]
  refine ⟨execute, execCopyOne, s, st, L, ?_⟩
  intro hRow
  have hIdx : Slice.index_usize infos 0#usize = .ok acc := by
    simp [infos, Slice.index_usize, Slice.from_val]
  have hEq := (hRow.1 rfl).1 acc hIdx
  have hLam := congrArg (fun c => c.copied_lamports.val) hEq
  simp [s, copy0, copy1] at hLam

/-! ## 3. ADOPTED Row SPL-R2: `TokenCpiOwnerWriteRow` (Narrowed — owner, 20 Dec 2026) -/

/-- System program instructions that preserve `SafeAuthorityOwner pool token system` in one step
on real Agave `4.2.1` (`solana-system-program-4.2.1/src/system_processor.rs`):
- `transfer`: modifies lamports only, never `copied_owner` or `copied_data`;
- `allocate`: resizes a System-owned account without changing `copied_owner`;
- `allocate_with_seed` (`system_processor.rs:498-519`, calling `allocate_and_assign` `:137-147`):
  sets BOTH `data_len = space` and `owner = owner`, so requires
  `owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355)` (closing `SPL2-F1`);
- `create_account` / `create_account_with_seed`: calls `allocate_and_assign`, so requires
  `owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355)`;
- `assign` / `assign_with_seed`: changes `copied_owner` without checking `data_len`, so requires
  `owner = system ∨ owner = pool`. -/
inductive SystemSafeOwnerIx (pool token system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) : Prop where
  | transfer (payer account : solana_pubkey.Pubkey) (lamports : U64)
      (h : solana_system_interface.instruction.transfer payer account lamports = .ok ix)
  | allocate (account : solana_pubkey.Pubkey) (space : U64)
      (h : solana_system_interface.instruction.allocate account space = .ok ix)
  | allocateSeed (account base : solana_pubkey.Pubkey) (seed : Str) (space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.allocate_with_seed account base seed space owner = .ok ix)
  | create (payer account : solana_pubkey.Pubkey) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix)
  | assign (account owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool)
      (h : solana_system_interface.instruction.assign account owner = .ok ix)
  | createSeed (payer account base : solana_pubkey.Pubkey) (seed : Str) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.create_account_with_seed payer account base seed lamports space owner = .ok ix)
  | assignSeed (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool)
      (h : solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ix)

theorem systemSafeOwnerIx_to_systemBuilt {pool token system : solana_pubkey.Pubkey}
    {ix : solana_instruction.Instruction} (h : SystemSafeOwnerIx pool token system ix) :
    SystemBuilt ix := by
  cases h with
  | transfer p a l hb => exact .transfer p a l hb
  | allocate a s hb => exact .allocate a s hb
  | allocateSeed a b sd s o _ hb => exact .allocateSeed a b sd s o hb
  | create p a l s o _ hb => exact .create p a l s o hb
  | assign a o _ hb => exact .assign a o hb
  | createSeed p a b sd l s o _ hb => exact .createSeed p a b sd l s o hb
  | assignSeed a b sd o _ hb => exact .assignSeed a b sd o hb

theorem system_built_program_id (builders : SystemBuilders12) {system : solana_pubkey.Pubkey}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    {ix : solana_instruction.Instruction} (built : SystemBuilt ix) :
    ix.program_id = system := by
  obtain ⟨c, tr, al, asg, cs, als, ass, _⟩ := builders
  cases built with
  | create p a l s o h =>
    obtain ⟨sys, hs, hi⟩ := c p a l s o ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | transfer p a l h =>
    obtain ⟨sys, hs, hi⟩ := tr p a l ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | allocate a s h =>
    obtain ⟨sys, hs, hi⟩ := al a s ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | assign a o h =>
    obtain ⟨sys, hs, hi⟩ := asg a o ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | createSeed p a b sd l s o h =>
    obtain ⟨sys, hs, hi⟩ := cs p a b sd l s o ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | allocateSeed a b sd s o h =>
    obtain ⟨sys, hs, hi⟩ := als a b sd s o ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]
  | assignSeed a b sd o h =>
    obtain ⟨sys, hs, hi⟩ := ass a b sd o ix h
    rw [hi, Result.ok_injective (hs.symm.trans hSysId)]

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R2 (Narrowed after AUDIT-SPL and AUDIT-SPL-2 SPL2-F1/F2/F3)**:
Agave `4.2.1` native System program (`ix.program_id = system`, `system ≠ token`, `pool ≠ token`)
CPI semantics for `token`-owned accounts and `SafeAuthorityOwner` preservation.

Source citations (`solana-system-program-4.2.1/src/system_processor.rs` and
`solana-transaction-context-4.2.1/src/instruction_accounts.rs`):
1. Clause (a): System program executes zero nested CPIs and modifies only System-owned accounts;
   for any `token`-owned account `key` (`system ≠ token`), both `u` and `s` preserve
   `copied_owner` and `copied_data`.
2. Clause (b): Every `SystemSafeOwnerIx pool token system` (`transfer`, `allocate`,
   `assign`/`assign_with_seed` to `system` or `pool`, or `allocate_with_seed`/`create_account`/
   `create_account_with_seed` to `system`, `pool`, or `(token, space ≠ 355)`) preserves
   `SafeAuthorityOwner pool token system` for every key (closing `SPL2-F1` and `SPL2-F2`).
3. Clause (c): Two-step `allocate(target, space); assign(target, token)` with `space ≠ 355` and
   empty pre-allocate data `(before target).copied_data.deref.val.length = 0` preserves
   `SafeAuthorityOwner pool token system` for every key (closing `SPL2-F3`): whether `allocate`
   succeeds (setting length to `space ≠ 355`) or fails as a no-op (keeping length `0 ≠ 355`),
   `assign(target, token)` can produce at most a `token`-owned account of length `∈ {0, space}`,
   never `355`, while leaving every key `≠ target` untouched.

Covers: only System program CPIs (`ix.program_id = system`, `system ≠ token`, `pool ≠ token`).
Does not cover: foreign proxy programs (`ix.program_id ≠ system`), `Tokenkeg` instructions, or
lamport balances. -/
def TokenCpiOwnerWriteRow (pool token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  system ≠ token → pool ≠ token →
  -- (a) Non-owner write exclusion on `token`-owned accounts for System CPIs:
  (∀ ix before key, (before key).copied_owner = token → ix.program_id = system →
    (∀ infos,
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (u ix infos before key).copied_data = (before key).copied_data) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (s ix infos seeds before key).copied_data = (before key).copied_data)) ∧
  -- (b) Safe-owner System CPIs preserve `SafeAuthorityOwner` for every key:
  (∀ ix before key, ix.program_id = system → SystemSafeOwnerIx pool token system ix →
    SafeAuthorityOwner pool token system (before key) →
    (∀ infos, SafeAuthorityOwner pool token system (u ix infos before key)) ∧
    (∀ infos seeds, SafeAuthorityOwner pool token system (s ix infos seeds before key))) ∧
  -- (c) Two-step `allocate(target, space); assign(target, token)` with `space ≠ 355` and
  --     empty pre-allocate data `(before target).copied_data.deref.val.length = 0`
  --     preserves `SafeAuthorityOwner` for every key:
  (∀ target space ixAlloc ixAssign before key infos1 seeds1 infos2 seeds2,
    solana_system_interface.instruction.allocate target space = .ok ixAlloc →
    solana_system_interface.instruction.assign target token = .ok ixAssign →
    space.val ≠ 355 →
    (before target).copied_data.deref.val.length = 0 →
    SafeAuthorityOwner pool token system (before key) →
    SafeAuthorityOwner pool token system
      (s ixAssign infos2 seeds2 (s ixAlloc infos1 seeds1 before) key))

/-- Non-trivial satisfiability witness for narrowed **SPL-R2 (`TokenCpiOwnerWriteRow`)**. -/
theorem tokenCpiOwnerWriteRow_sat (pool token system : solana_pubkey.Pubkey) :
    ∃ (u : InvocationPostState) (s : SignedInvocationPostState),
      TokenCpiOwnerWriteRow pool token system u s ∧
      ∀ ix infos st k, (st k).copied_owner = system →
        (u ix infos st k).copied_lamports = (st k).copied_lamports := by
  let idU : InvocationPostState := fun _ _ st => st
  let idS : SignedInvocationPostState := fun _ _ _ st => st
  refine ⟨idU, idS, ?_, fun _ _ _ _ _ => rfl⟩
  intro _ _
  refine ⟨fun _ _ _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩,
          fun _ _ _ _ _ hSafe => ⟨fun _ => hSafe, fun _ _ => hSafe⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSafe => hSafe⟩

/-- Non-trivial refutation witness for narrowed **SPL-R2 (`TokenCpiOwnerWriteRow`)**. -/
theorem tokenCpiOwnerWriteRow_refutable
    (pool token system key : solana_pubkey.Pubkey)
    (hSysNeTok : system ≠ token) (hPoolNeTok : pool ≠ token)
    (infos : Slice solana_account_info.AccountInfo) :
    ∃ (u : InvocationPostState) (s : SignedInvocationPostState),
      ¬ TokenCpiOwnerWriteRow pool token system u s := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let badAcc : account_write.AccountCopyV1 :=
    { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }
  let badU : InvocationPostState := fun _ _ _ _ => badAcc
  let idS : SignedInvocationPostState := fun _ _ _ st => st
  refine ⟨badU, idS, ?_⟩
  intro hRow
  let ix : solana_instruction.Instruction :=
    { program_id := system, accounts := alloc.vec.Vec.from [] (by simp), data := emptyVec }
  let st : PhysicalAccountState := fun _ =>
    { copied_owner := token, copied_lamports := 0#u64, copied_data := emptyVec }
  have hOwn := (((hRow hSysNeTok hPoolNeTok).1 ix st key rfl rfl).1 infos).1
  exact hSysNeTok hOwn

/-! ## 4. ADOPTED Row SPL-R3: `SplTokenProgramPoolCpiRow` (Narrowed — owner, 20 Dec 2026) -/

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R3 (Narrowed after AUDIT-SPL SPL-F2)**:
Legacy SPL Token program (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) semantics for the two
opcodes emitted by Aspis Pool (`InitializeAccount3` tag 18, and `TransferChecked` tag 12) when
invoked via `u` (`invoke`) or `s` (`invoke_signed`) on a live clean non-native token account
(`SplVaultSpecValid pool token system sv`, `SplVaultShape token sv st`).

Source citations (`solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`):
1. `program/src/processor.rs:83-142` (`_process_initialize_account`, tag 18): checks
   `account.is_initialized()` (`:105-107`) and returns `TokenError::AlreadyInUse` on any live
   (`Initialized` or `Frozen`) token account, and checks `data_len() == 165`; a successful tag-18
   CPI leaves every already-live token account's owner and data unchanged and preserves
   `NotTokenMultisig` on `sv.authority` (Tokenkeg never reassigns non-token accounts or creates
   355-byte Multisigs via tag 18).
2. `program/src/processor.rs:227-341` (`process_transfer`, tag 12 `TransferChecked`) and
   `program/src/processor.rs:998-1018` (`validate_owner`):
   - On any clean live non-native token account, `TransferChecked` modifies at most bytes `[64..72]`
     (`amount`), preserving `copied_owner`, `custodyConfigurationBytes`, `Live11`, and
     `NotTokenMultisig token (st sv.authority)`.
   - On an **unsigned** `invoke` (`u`), `pool` supplies no PDA signer seeds. Under the narrowed
     preconditions `NotTokenMultisig token (st sv.authority)` (inside `SplVaultShape`) and
     `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false` (no inherited signer flag in
     `infos`), `validate_owner` takes the single-signer branch and rejects any debit of
     `sv.vaultKey` because the account has no delegate (`has_delegate = false`,
     `delegated_amount = 0` from `Initial11`). Thus `splVaultAmount` cannot decrease.
   - On a **signed** `invoke_signed` (`s`), if `metaKey1 ix 0 ≠ some sv.vaultKey` (`sv.vaultKey`
     is NOT the transfer source at account index 0), `TransferChecked` cannot debit `sv.vaultKey`.

Covers: only `ix.program_id = token` with opcode tag `18` (`InitializeAccount3`) or `12`
(`TransferChecked`) on live clean non-native legacy `Tokenkeg` accounts controlled by an ordinary
canonical Pool PDA.
Does not cover: Token-2022 accounts/extensions, Aspis instruction dispatch, fee/withdrawal delta
checks, or non-Pool roots. -/
def SplTokenProgramPoolCpiRow (pool token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  -- (a) Tag 18 (`InitializeAccount3`) preserves owner & data of any already-live clean vault
  --     and preserves `SafeAuthorityOwner` for every key (since `_process_initialize_account`
  --     never changes any account's `copied_owner` or `data_len`):
  ((∀ sv, SplVaultSpecValid pool token system sv →
      ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 18#u8 →
        SplVaultShape pool token system sv st →
        ((u ix infos st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
         (u ix infos st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data) ∧
        ∀ seeds,
          (s ix infos seeds st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
          (s ix infos seeds st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data) ∧
   (∀ ix infos st k, ix.program_id = token → ix.data.slice.val.head? = some 18#u8 →
      SafeAuthorityOwner pool token system (st k) →
      SafeAuthorityOwner pool token system (u ix infos st k) ∧
      ∀ seeds, SafeAuthorityOwner pool token system (s ix infos seeds st k))) ∧
  -- (b) Unsigned tag 12 (`TransferChecked` via `invoke`) preserves shape and never debits a
  --     Pool-PDA vault when `sv.authority` satisfies `SafeAuthorityOwner` (`SplVaultShape`)
  --     and is not a signer in `infos`:
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      (∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false) →
      SplVaultShape pool token system sv st →
      SplVaultShape pool token system sv (u ix infos st) ∧
      splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (u ix infos st sv.vaultKey)) ∧
  -- (c) Signed tag 12 (`TransferChecked` via `invoke_signed`) preserves shape, and when
  --     `source ≠ vaultKey` never debits:
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos seeds st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      SplVaultShape pool token system sv st →
      SplVaultShape pool token system sv (s ix infos seeds st) ∧
      (metaKey1 ix 0 ≠ some sv.vaultKey →
        splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (s ix infos seeds st sv.vaultKey)))

/-- Non-trivial satisfiability witness for narrowed **SPL-R3 (`SplTokenProgramPoolCpiRow`)**. -/
theorem splTokenProgramPoolCpiRow_sat (pool token system : solana_pubkey.Pubkey) :
    ∃ (u : InvocationPostState) (s : SignedInvocationPostState),
      SplTokenProgramPoolCpiRow pool token system u s := by
  let idU : InvocationPostState := fun _ _ st => st
  let idS : SignedInvocationPostState := fun _ _ _ st => st
  exact ⟨idU, idS,
    ⟨fun _ _ _ _ _ _ _ _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩,
     fun _ _ _ _ _ _ hSafe => ⟨hSafe, fun _ => hSafe⟩⟩,
    fun _ _ _ _ _ _ _ _ hS => ⟨hS, le_refl _⟩,
    fun _ _ _ _ _ _ _ _ hS => ⟨hS, fun _ => le_refl _⟩⟩

/-- Non-trivial refutation witness for narrowed **SPL-R3 (`SplTokenProgramPoolCpiRow`)**:
given any valid SPL vault specification `sv`, `system ≠ token`, and `other ≠ token`, an unsigned
CPI post-state `u` that wipes `sv.vaultKey`'s owner to `other` violates `SplTokenProgramPoolCpiRow`. -/
theorem splTokenProgramPoolCpiRow_refutable
    (pool token system other : solana_pubkey.Pubkey)
    (hSysNeTok : system ≠ token) (hNe : other ≠ token)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (infos : Slice solana_account_info.AccountInfo) :
    ∃ (u : InvocationPostState) (s : SignedInvocationPostState),
      ¬ SplTokenProgramPoolCpiRow pool token system u s := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sysAcc : account_write.AccountCopyV1 :=
    { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }
  let badAcc : account_write.AccountCopyV1 :=
    { copied_owner := other, copied_lamports := 0#u64, copied_data := emptyVec }
  let badU : InvocationPostState := fun _ _ _ _ => badAcc
  let idS : SignedInvocationPostState := fun _ _ _ st => st
  refine ⟨badU, idS, ?_⟩
  rintro ⟨⟨h18, _⟩, _, _⟩
  let ix18 : solana_instruction.Instruction :=
    { program_id := token
      accounts := alloc.vec.Vec.from [] (by simp)
      data := alloc.vec.Vec.from [18#u8] (by scalar_tac) }
  let st : PhysicalAccountState := fun k =>
    if k = sv.vaultKey then sv.initial else sysAcc
  have hAuth : SafeAuthorityOwner pool token system (st sv.authority) := by
    by_cases hEq : sv.authority = sv.vaultKey
    · have hLen165 : sv.initial.copied_data.deref.val.length = 165 := by
        obtain ⟨_, _, vp, hP, _, _, _⟩ := hValid.1
        exact token_parse_length _ vp hP
      exact safeAuthorityOwner_of_token_len_ne (by simp [st, hEq, hValid.1.1]) (by simp [st, hEq, hLen165])
    · exact safeAuthorityOwner_of_system hSysNeTok (by simp [st, hEq, sysAcc])
  have hShape : SplVaultShape pool token system sv st :=
    splVaultShape_initial hValid (by simp [st]) hAuth
  have hHead : ix18.data.slice.val.head? = some 18#u8 := rfl
  have hOwn := ((h18 sv hValid ix18 infos st rfl hHead hShape).1).1
  exact hNe (hOwn.trans hShape.1)

/-! ## 5. ADOPTED Row SPL-R4: `NonPoolSplTokenCustodyRow` (Narrowed — owner, 20 Dec 2026) -/

/-- **ADOPTED (owner, 20 Dec 2026; scope SPL3-S1) — SPL-R4 (Narrowed after AUDIT-SPL SPL-F2 & AUDIT-SPL-2 SPL2-F2)**:
Combined Agave owner-write (`RUNTIME-CUSTODY21`) and legacy SPL Token authority/signer
(`SPL-LEGACY-EXEC21`) custody rule for committed non-Pool root calls (`NoPool44 pool root`, already
derived from adopted `NestedPoolGateS`).

Narrowed by:
- `SplVaultSpecValid pool token system sv` carrying `sv.authority ≠ system` and
  `∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc` (excluding the `process_burn`
  `processor.rs:620` and `process_close_account` `processor.rs:689` exemptions);
- `SplVaultShape pool token system sv root.pre` carrying
  `SafeAuthorityOwner pool token system (root.pre sv.authority)`, requiring
  `(root.pre sv.authority).copied_owner ∈ {system, pool, token}` AND
  `NotTokenMultisig token (root.pre sv.authority)`.
  This excludes BOTH a 355-byte `Tokenkeg` Multisig authority (`SPL-F2`) AND any third-program
  owner `thirdProg ∉ {system, pool, token}` (`SPL2-F2`). For real Aspis vaults initialized via
  pinned Pool `AS8I` from genesis, `E2ESplGenesisBridge.lean` proves `SplVaultShape` (and hence
  `SafeAuthorityOwner`) holds at genesis and is preserved across every committed transaction.

Source citations:
- Agave `4.2.1` `solana-transaction-context-4.2.1/src/instruction_accounts.rs` (`set_owner`,
  `set_data_length`, `can_data_be_changed`) and `solana-system-program-4.2.1/src/system_processor.rs`:
  only `token` may modify a `token`-owned account's owner or data; under `SafeAuthorityOwner`
  and `NoPool44`, `sv.authority` is owned by `system` (requiring a signature for the off-curve
  Pool PDA `sv.authority`, impossible up to SHA-256 cross-program PDA or `create_with_seed`
  collision), `pool` (never invoked under `NoPool44`), or `token` with `len ≠ 355` (legacy
  `Tokenkeg` never reallocates or reassigns accounts).
- `solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, `program/src/processor.rs`:
  `process_transfer` (227–341), `process_burn` (586–667), `process_close_account` (671–709),
  `process_approve` (344–391), `process_set_authority` (423–517), `validate_owner` (998–1018).

Covers: for any committed non-Pool root `root` with `NoPool44 pool root` and any valid legacy SPL
vault `sv`, `root` preserves `SplVaultShape pool token system sv` (including `SafeAuthorityOwner`
on `sv.authority`) and never decreases `splVaultAmount`.
Does not cover: Pool roots (`ix.program_id = pool`), Token-2022, Aspis verification, or lamports. -/
def NonPoolSplTokenCustodyRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  NoPool44 pool root →
    ∀ sv, SplVaultSpecValid pool token system sv →
      NonDebitingSplTransition pool token system sv root.pre root.post

/-- **Proved linkage to `1b85fbcc301` `AspisVaultTransactionAccounting16`**:
whenever a non-Pool root satisfies the existing Round-16 raw-trace + `SPL_LEGACY_EXEC21.amountEffect3`
+ `RawRules16` decomposition and preserves `SafeAuthorityOwner` on `sv.authority`, narrowed
`NonPoolSplTokenCustodyRow` holds directly by `nonPool_accounting16`. -/
theorem nonPoolSplTokenCustodyRow_of_rawRules16
    {pool token system : solana_pubkey.Pubkey} {root : Execution21}
    (hRaw : ∀ sv, SplVaultSpecValid pool token system sv → NoPool44 pool root →
      (SafeAuthorityOwner pool token system (root.pre sv.authority) →
        SafeAuthorityOwner pool token system (root.post sv.authority)) ∧
      ∃ (writes : Writes6) (exec : Exec6) (current : solana_pubkey.Pubkey),
        Raw6 writes exec root ∧
        AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token ∧
        AmountDomain6 token sv.vaultKey root ∧
        current ≠ token ∧
        RawRules16 pool token sv.authority sv.initial current [] root) :
    NonPoolSplTokenCustodyRow pool token system root := by
  intro hNoPool sv hValid hShape
  obtain ⟨hAuthPres, writes, exec, current, hValidRaw, hSpl, hDom, hCurNe, hRules⟩ :=
    hRaw sv hValid hNoPool
  have hRes := nonPool_accounting16 writes exec pool token sv.authority sv.vaultKey sv.initial
    hValid.1.1 ⟨sv.mint, hValid.1⟩ hValid.2.1 hSpl root hValidRaw hDom current [] hRules
    hCurNe (by simp) hShape.2.1 hShape.2.2.1
  have hPostOwn : (root.post sv.vaultKey).copied_owner = token :=
    (congrArg Prod.fst hRes.1).trans hValid.1.1
  refine ⟨⟨hPostOwn, hRes.1, hRes.2.1, hAuthPres hShape.2.2.2⟩, ?_⟩
  unfold splVaultAmount
  rw [hRes.2.2.1]
  exact Nat.le_add_right _ _

/-- Non-trivial satisfiability witness for narrowed **SPL-R4 (`NonPoolSplTokenCustodyRow`)**. -/
theorem nonPoolSplTokenCustodyRow_sat (pool token system : solana_pubkey.Pubkey)
    (st : PhysicalAccountState) :
    ∃ root : Execution21, NonPoolSplTokenCustodyRow pool token system root ∧ root.pre = st := by
  refine ⟨.atom st st, ?_, rfl⟩
  intro _ _ _ hS
  exact ⟨hS, le_refl _⟩

/-- Non-trivial refutation witness for narrowed **SPL-R4 (`NonPoolSplTokenCustodyRow`)**:
given any valid SPL vault `sv`, `system ≠ token`, and `other ≠ token`, an atom that overwrites
`sv.vaultKey`'s owner to `other` violates `NonPoolSplTokenCustodyRow`. -/
theorem nonPoolSplTokenCustodyRow_refutable
    (pool token system other : solana_pubkey.Pubkey)
    (hSysNeTok : system ≠ token) (hNe : other ≠ token)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv) :
    ∃ root : Execution21, ¬ NonPoolSplTokenCustodyRow pool token system root := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sysAcc : account_write.AccountCopyV1 :=
    { copied_owner := system, copied_lamports := 0#u64, copied_data := emptyVec }
  let badAcc : account_write.AccountCopyV1 :=
    { copied_owner := other, copied_lamports := 0#u64, copied_data := emptyVec }
  let stPre : PhysicalAccountState := fun k =>
    if k = sv.vaultKey then sv.initial else sysAcc
  let stPost : PhysicalAccountState := fun _ => badAcc
  have hAuth : SafeAuthorityOwner pool token system (stPre sv.authority) := by
    by_cases hEq : sv.authority = sv.vaultKey
    · have hLen165 : sv.initial.copied_data.deref.val.length = 165 := by
        obtain ⟨_, _, vp, hP, _, _, _⟩ := hValid.1
        exact token_parse_length _ vp hP
      exact safeAuthorityOwner_of_token_len_ne (by simp [stPre, hEq, hValid.1.1]) (by simp [stPre, hEq, hLen165])
    · exact safeAuthorityOwner_of_system hSysNeTok (by simp [stPre, hEq, sysAcc])
  refine ⟨.atom stPre stPost, ?_⟩
  intro hRow
  have hPost := (hRow trivial sv hValid (splVaultShape_initial hValid (by simp [Execution21.pre, stPre]) hAuth)).1
  exact hNe hPost.1

/-! ## 6. ADOPTED Row SPL-R5: `RootPdaNonSignerRow` (owner, 20 Dec 2026) -/

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R5 (Agave off-curve PDA root-signer exclusion, AUDIT-SPL SPL-F2)**:
In Agave (`solana-sdk/src/transaction/mod.rs` `Transaction::verify` with `ed25519_dalek` and
`solana-pubkey/src/lib.rs` `Pubkey::find_program_address`), a top-level transaction instruction
`root = .call ix infos ...` sets `a.is_signer = true` only for accounts whose Ed25519 signature
verified in the transaction header. Because every valid SPL vault authority `sv.authority` is a
canonical off-curve Pool PDA (`Canonical11 pool sv.authority`), no valid Ed25519 signature can
exist for `sv.authority`, so no `a ∈ infos.val` with `a.key = sv.authority` has `a.is_signer = true`.

Covers: top-level root instructions (`Execution21.call`). Discharges the non-signer precondition
of SPL-R3(b) on Pool `AS8D` deposit CPIs (whose `infos` slice consists solely of clones from the
root Pool instruction's `infos`).
Does not cover: CPI-generated PDA signer privileges inside `invoke_signed`. -/
def RootPdaNonSignerRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  match root with
  | .call _ infos _ _ _ _ _ =>
      ∀ sv, SplVaultSpecValid pool token system sv →
        ∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false
  | _ => True

/-- Non-trivial satisfiability witness for **SPL-R5 (`RootPdaNonSignerRow`)**. -/
theorem rootPdaNonSignerRow_sat (pool token system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (acc : solana_account_info.AccountInfo)
    (hNoSig : acc.is_signer = false) (st : PhysicalAccountState) :
    ∃ root : Execution21,
      root = .call ix (Slice.from [acc] (by scalar_tac)) [] st st true (.atom st st) ∧
      RootPdaNonSignerRow pool token system root := by
  refine ⟨.call ix (Slice.from [acc] (by scalar_tac)) [] st st true (.atom st st), rfl, ?_⟩
  intro sv _ a ha _
  simp only [Slice.from_val, List.mem_singleton] at ha
  subst ha
  exact hNoSig

/-- Non-trivial refutation witness for **SPL-R5 (`RootPdaNonSignerRow`)**. -/
theorem rootPdaNonSignerRow_refutable (pool token system : solana_pubkey.Pubkey)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (ix : solana_instruction.Instruction) (acc : solana_account_info.AccountInfo)
    (st : PhysicalAccountState) :
    ∃ root : Execution21, ¬ RootPdaNonSignerRow pool token system root := by
  let badAcc : solana_account_info.AccountInfo := { acc with key := sv.authority, is_signer := true }
  let root : Execution21 :=
    .call ix (Slice.from [badAcc] (by scalar_tac)) [] st st true (.atom st st)
  refine ⟨root, ?_⟩
  intro hRow
  have hFalse := hRow sv hValid badAcc (by simp [Slice.from_val]) rfl
  cases hFalse

#print axioms notTokenMultisig_of_owner_ne
#print axioms notTokenMultisig_of_len_ne
#print axioms safeAuthorityOwner_notTokenMultisig
#print axioms safeAuthorityOwner_of_system
#print axioms safeAuthorityOwner_of_pool
#print axioms safeAuthorityOwner_of_token_len_ne
#print axioms splVaultShape_initial
#print axioms splVaultShape_initial_of_auth_system
#print axioms splVaultAmount_some
#print axioms parse_legacy_token_account_facts
#print axioms failedTx_nonDebitingSpl
#print axioms preprocess13_nonDebitingSpl
#print axioms transferLamports_preserves_spl
#print axioms writeData_preserves_safeAuthorityOwner
#print axioms writeData_preserves_notTokenMultisig
#print axioms system_built_program_id
#print axioms signedCopyTwoCpiReadbackRow32_sat
#print axioms signedCopyTwoCpiReadbackRow32_refutable
#print axioms tokenCpiOwnerWriteRow_sat
#print axioms tokenCpiOwnerWriteRow_refutable
#print axioms splTokenProgramPoolCpiRow_sat
#print axioms splTokenProgramPoolCpiRow_refutable
#print axioms nonPoolSplTokenCustodyRow_of_rawRules16
#print axioms nonPoolSplTokenCustodyRow_sat
#print axioms nonPoolSplTokenCustodyRow_refutable
#print axioms rootPdaNonSignerRow_sat
#print axioms rootPdaNonSignerRow_refutable

end AspisE2E.Spl
