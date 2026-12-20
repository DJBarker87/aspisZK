import E2ESplRows
import E2EAdopted20261213
import E2EPortHL5Core
import E2EPortHRuntimeNPFrames
import AspisPoolLoggedCalls28
import AspisPoolAccountDisjoint
import AspisStateInitializePlan11
import AspisVaultTerminalToken8
import AspisVaultPoolSource16
import AspisVaultEveryWrite6
import AspisStateTokenLogs9

/-!
# E2ESplDispatchExhaustiveness — Exhaustive Pool Handler Classification for Legacy SPL Token Vaults

Extends `E2EPortHRuntimeNPNonterminal` and `E2EPortHRuntimeNPFrames` to legacy SPL Token vaults over
the frozen `AspisX2` translation (`processTraceAt7S` / `RuntimeFaithfulPool33S` /
`DoubleSpendRowsE2ES`), repaired after `docs/end-to-end/AUDIT-SPL.md` (**SPL-F1** and **SPL-F2**):

1. **Exact `AspisX2` CPI target provenance (SPL-F1 repair)**:
   - Proves directly from `AspisX2` (`create_or_allocate_pda*`, `initialize_vault_account`,
     `create_initialize_accounts_v1`, `create_checkpoint_account_if_needed_v1`,
     `prepare_deposit_writable_page_v1`, `prepare_terminal_marker_v1`,
     `plan_legacy_deposit_transfer_from_identity_v1`, `plan_native_deposit_transfer_from_identity_v1`)
     that EVERY Pool CPI outside `verifyTrace` is either:
     (i) a `SystemNonMultisigIx` (`ix.program_id = system`),
     (ii) a consecutive `[allocate(target, 165), assign(target, token)]` pair (`165 ≠ 355`),
     (iii) a tag-18 `InitializeAccount3` CPI with `ix.program_id = token`, or
     (iv) a tag-12 `TransferChecked` CPI with `ix.program_id = token` (unsigned on `AS8D` with
          `infos` cloned from root `accounts`, or signed on `ASQ8`).
   - Thus narrowed **SPL-R2 (`TokenCpiOwnerWriteRow`)** is applied strictly to `ix.program_id = system`
     (`system ≠ token`) and never to an arbitrary foreign program.
2. **Authority non-Multisig and non-signer preservation (SPL-F2 repair)**:
   - Every `.WRITE` across `AS8I`, `AS8C`, `AS8D` preserves `sv.vaultKey` (`Write6.every_write_ne_vault`
     + `rows.writeFrame`) and `NotTokenMultisig token` on `sv.authority` (`Write6.every_write_source`
     + adopted `WriteOwnAccountBoundsRow` + `rows.writeBoundary`).
   - On `AS8D` (`settle_deposit_transfer_v1`), `deposit_infos_order9` + `range_account_index` +
     `rows.clone` + ADOPTED (owner, 20 Dec 2026) **SPL-R5 (`RootPdaNonSignerRow`)** discharge SPL-R3(b)'s non-signer
     precondition `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false`.
3. **SPL terminal plan & single-step settlement extraction**:
   - `spl_identity_withdrawal_full_spec`, `spl_fee_plan_full_spec`, `spl_settle_single_step`
     (adapted to narrowed `SplVaultSpecValid pool token system sv`, `SplVaultShape token sv st`, and
     narrowed SPL-R3).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
noncomputable section

namespace AspisE2E.Spl

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisX2.PortS
open AspisRefine AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultConfig.Write6 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.NativeSol AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
open AspisE2E.Assembly.DS.PortS AspisE2E.OracleRow AspisE2E.PortH AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.RuntimeNP
open AspisE2E.ForeignPoolCpis AspisE2E.ForestBase AspisE2E.ForestBase.PortS
open AspisE2E.PoolDispatch32

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. Exact `AspisX2` CPI Classification (`SplSafeCallLog` & `SplInitVaultCallLog`) -/

/-- Exact classification of Pool CPI call records outside the two-step pre-funded vault
allocation branch:
1. `sysSingle`: a single `SystemSafeOwnerIx pool token system` (`program_id = system` via
   `system_built_program_id`, assigning/creating only for `system`, `pool`, or `(token, space ≠ 355)`);
2. `tokenInit18`: a single tag-18 `InitializeAccount3` CPI with `program_id = token`. -/
inductive SplSafeCallLog {R : Type} (pool token system : solana_pubkey.Pubkey) :
    List (CallRecord R) → Prop where
  | nil : SplSafeCallLog pool token system []
  | sysSingle (c : CallRecord R) (rest : List (CallRecord R))
      (hSys : SystemSafeOwnerIx pool token system (instruction c))
      (hRest : SplSafeCallLog pool token system rest) :
      SplSafeCallLog pool token system (c :: rest)
  | tokenInit18 (c : CallRecord R) (rest : List (CallRecord R))
      (hTok : (instruction c).program_id = token)
      (hTag : (instruction c).data.slice.val.head? = some 18#u8)
      (hRest : SplSafeCallLog pool token system rest) :
      SplSafeCallLog pool token system (c :: rest)

theorem splSafeCallLog_append {R : Type} {pool token system : solana_pubkey.Pubkey}
    {a b : List (CallRecord R)}
    (ha : SplSafeCallLog pool token system a) (hb : SplSafeCallLog pool token system b) :
    SplSafeCallLog pool token system (a ++ b) := by
  induction ha with
  | nil => exact hb
  | sysSingle c rest hSys _ ih => exact .sysSingle c (rest ++ b) hSys ih
  | tokenInit18 c rest hTok hTag _ ih => exact .tokenInit18 c (rest ++ b) hTok hTag ih

/-- Every CPI in a `SplSafeCallLog` preserves `SafeAuthorityOwner pool token system` for EVERY key
`k` (even before any vault is initialized — used by both `spl_nonterminal_preserves` and the
`AS8I` genesis bridge in `E2ESplGenesisBridge.lean`). -/
theorem fold_splSafeCallLog_preserves_safeAuthority {R : Type}
    {pool token system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (calls : List (CallRecord R)) (hSafe : SplSafeCallLog pool token system calls)
    (st : PhysicalAccountState) (k : solana_pubkey.Pubkey)
    (hAuth : SafeAuthorityOwner pool token system (st k)) :
    SafeAuthorityOwner pool token system (fold u s v w st (calls.map Entry.pool) k) := by
  have hSysNeTok : system ≠ token := hBuilders.2.2.2.2.2.2.2 system token hSysId hTokId
  have hR2 := hTokOwner hSysNeTok hPoolNeTok
  induction hSafe generalizing st with
  | nil => exact hAuth
  | sysSingle c rest hSys _ ih =>
    simp only [List.map_cons, fold, effect]
    have hProgSys : (instruction c).program_id = system :=
      system_built_program_id hBuilders hSysId (systemSafeOwnerIx_to_systemBuilt hSys)
    have hS := hR2.2.1 (instruction c) st k hProgSys hSys hAuth
    have hStep : SafeAuthorityOwner pool token system (poolEffect u s st c k) := by
      cases c <;> first | exact hS.1 _ | exact hS.2 _ _
    exact ih (poolEffect u s st c) hStep
  | tokenInit18 c rest hTok hTag _ ih =>
    simp only [List.map_cons, fold, effect]
    have hS := hSplCpi.1.2 (instruction c)
    have hStep : SafeAuthorityOwner pool token system (poolEffect u s st c k) := by
      cases c with
      | invoke _ _ ix infos _ => exact (hS infos st k hTok hTag hAuth).1
      | invoke_copy_v1 _ _ ix infos _ _ => exact (hS infos st k hTok hTag hAuth).1
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => exact (hS infos st k hTok hTag hAuth).1
      | invoke_signed _ _ ix infos seeds _ => exact (hS infos st k hTok hTag hAuth).2 seeds
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact (hS infos st k hTok hTag hAuth).2 seeds
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => exact (hS infos st k hTok hTag hAuth).2 seeds
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => exact (hS infos st k hTok hTag hAuth).2 seeds
    exact ih (poolEffect u s st c) hStep

/-- Every CPI in a `SplSafeCallLog` preserves `(st sv.vaultKey).copied_owner`,
`(st sv.vaultKey).copied_data`, and `SafeAuthorityOwner pool token system (st sv.authority)`,
using narrowed SPL-R2 (`ix.program_id = system`) and narrowed SPL-R3(a) (`ix.program_id = token`,
tag 18). -/
theorem fold_splSafeCallLog_preserves {R : Type}
    {pool token system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (calls : List (CallRecord R)) (hSafe : SplSafeCallLog pool token system calls)
    (st : PhysicalAccountState) (hShape : SplVaultShape pool token system sv st) :
    (fold u s v w st (calls.map Entry.pool) sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
    (fold u s v w st (calls.map Entry.pool) sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
    SafeAuthorityOwner pool token system (fold u s v w st (calls.map Entry.pool) sv.authority) := by
  have hSysNeTok : system ≠ token := hBuilders.2.2.2.2.2.2.2 system token hSysId hTokId
  have hR2 := hTokOwner hSysNeTok hPoolNeTok
  induction hSafe generalizing st with
  | nil => exact ⟨rfl, rfl, hShape.2.2.2⟩
  | sysSingle c rest hSys _ ih =>
    simp only [List.map_cons, fold, effect]
    have hProgSys : (instruction c).program_id = system :=
      system_built_program_id hBuilders hSysId (systemSafeOwnerIx_to_systemBuilt hSys)
    have hOw := hR2.1 (instruction c) st sv.vaultKey hShape.1 hProgSys
    have hAuth := hR2.2.1 (instruction c) st sv.authority hProgSys hSys hShape.2.2.2
    have hStep : (poolEffect u s st c sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
        (poolEffect u s st c sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
        SafeAuthorityOwner pool token system (poolEffect u s st c sv.authority) := by
      cases c <;> first | exact ⟨(hOw.1 _).1, (hOw.1 _).2, hAuth.1 _⟩ | exact ⟨(hOw.2 _ _).1, (hOw.2 _ _).2, hAuth.2 _ _⟩
    have hShape1 : SplVaultShape pool token system sv (poolEffect u s st c) :=
      (nonDebitingSpl_of_same_owner_data hStep.1 hStep.2.1 (fun _ => hStep.2.2) hShape).1
    have hTail := ih (poolEffect u s st c) hShape1
    exact ⟨hTail.1.trans hStep.1, hTail.2.1.trans hStep.2.1, hTail.2.2⟩
  | tokenInit18 c rest hTok hTag _ ih =>
    simp only [List.map_cons, fold, effect]
    have h18V := hSplCpi.1.1 sv hValid (instruction c)
    have h18A := hSplCpi.1.2 (instruction c)
    have hStep : (poolEffect u s st c sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
        (poolEffect u s st c sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
        SafeAuthorityOwner pool token system (poolEffect u s st c sv.authority) := by
      cases c with
      | invoke _ _ ix infos _ =>
        exact ⟨(h18V infos st hTok hTag hShape).1.1, (h18V infos st hTok hTag hShape).1.2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).1⟩
      | invoke_copy_v1 _ _ ix infos _ _ =>
        exact ⟨(h18V infos st hTok hTag hShape).1.1, (h18V infos st hTok hTag hShape).1.2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).1⟩
      | invoke_copy_two_v1 _ _ ix infos _ _ _ =>
        exact ⟨(h18V infos st hTok hTag hShape).1.1, (h18V infos st hTok hTag hShape).1.2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).1⟩
      | invoke_signed _ _ ix infos seeds _ =>
        exact ⟨((h18V infos st hTok hTag hShape).2 seeds).1, ((h18V infos st hTok hTag hShape).2 seeds).2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).2 seeds⟩
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ =>
        exact ⟨((h18V infos st hTok hTag hShape).2 seeds).1, ((h18V infos st hTok hTag hShape).2 seeds).2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).2 seeds⟩
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ =>
        exact ⟨((h18V infos st hTok hTag hShape).2 seeds).1, ((h18V infos st hTok hTag hShape).2 seeds).2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).2 seeds⟩
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ =>
        exact ⟨((h18V infos st hTok hTag hShape).2 seeds).1, ((h18V infos st hTok hTag hShape).2 seeds).2,
               (h18A infos st sv.authority hTok hTag hShape.2.2.2).2 seeds⟩
    have hShape1 : SplVaultShape pool token system sv (poolEffect u s st c) :=
      (nonDebitingSpl_of_same_owner_data hStep.1 hStep.2.1 (fun _ => hStep.2.2) hShape).1
    have hTail := ih (poolEffect u s st c) hShape1
    exact ⟨hTail.1.trans hStep.1, hTail.2.1.trans hStep.2.1, hTail.2.2⟩

theorem fold_splSafeCallLog_nonDebiting {R : Type}
    {pool token system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (calls : List (CallRecord R)) (hSafe : SplSafeCallLog pool token system calls)
    (st : PhysicalAccountState) :
    NonDebitingSplTransition pool token system sv st (fold u s v w st (calls.map Entry.pool)) := by
  intro hShape
  obtain ⟨hO, hD, hAuth⟩ := fold_splSafeCallLog_preserves hSysId hTokId hPoolNeTok hBuilders hTokOwner hSplCpi
    sv hValid calls hSafe st hShape
  exact nonDebitingSpl_of_same_owner_data hO hD (fun _ => hAuth) hShape

/-! ### 1a-init. Exact `AS8I` Slot-Creation Frame & `initialize_vault_account` Two-Step Empty-Data Bridge (`SPL2-F3`) -/

/-- A succeeding call record from `create_or_allocate_pda_copy_owner_and_account_v1` whose
writable accounts are a subset of `{payer, target}` with `payer ≠ k` and `target ≠ k`, so
adopted frame rows (`unsignedFrame`, `signedFrame`, `CopyOwnerAndAccountFrame`, `UnseededWritableRow`,
`transferWritable`) leave account `k` identically unchanged. -/
def SlotCreationExcludesKey (k : solana_pubkey.Pubkey)
    (c : CallRecord processor.SolanaPoolCpiRuntimeV1) : Prop :=
  (∃ r0 r1 ix infos p a l,
    c = .invoke r0 r1 ix infos (.Ok ()) ∧
    solana_system_interface.instruction.transfer p a l = .ok ix ∧
    solana_program.program.invoke ix infos = .ok (.Ok ()) ∧
    p ≠ k ∧ a ≠ k) ∨
  (∃ r0 r1 ix infos seeds a s,
    c = .invoke_signed r0 r1 ix infos seeds (.Ok ()) ∧
    solana_system_interface.instruction.allocate a s = .ok ix ∧
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) ∧
    a ≠ k) ∨
  (∃ r0 r1 ix infos seeds oi ai own cp p a l s o,
    c = .invoke_signed_copy_owner_and_account_v1 r0 r1 ix infos seeds oi ai (.Ok (own, cp)) ∧
    solana_system_interface.instruction.create_account p a l s o = .ok ix ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp)) ∧
    p ≠ k ∧ a ≠ k) ∨
  (∃ r0 r1 ix infos seeds oi ai own cp a o,
    c = .invoke_signed_copy_owner_and_account_v1 r0 r1 ix infos seeds oi ai (.Ok (own, cp)) ∧
    solana_system_interface.instruction.assign a o = .ok ix ∧
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp)) ∧
    a ≠ k)

theorem slotCreationExcludesKey_untouched
    {u : InvocationPostState} {s : SignedInvocationPostState}
    (hU : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (hS : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame s)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hTrW : AspisContracts.SdkInstructionBuilders.transferWritable)
    {k : solana_pubkey.Pubkey} {c : CallRecord processor.SolanaPoolCpiRuntimeV1}
    (hEx : SlotCreationExcludesKey k c) (st : PhysicalAccountState) :
    poolEffect u s st c k = st k := by
  rcases hEx with
    ⟨_, _, ix, infos, p, a, l, rfl, hIx, hOk, hp, ha⟩ |
    ⟨_, _, ix, infos, seeds, a, sp, rfl, hIx, hOk, ha⟩ |
    ⟨_, _, ix, infos, seeds, oi, ai, own, cp, p, a, l, sp, o, rfl, hIx, hOk, hp, ha⟩ |
    ⟨_, _, ix, infos, seeds, oi, ai, own, cp, a, o, rfl, hIx, hOk, ha⟩
  · exact hU ix infos st hOk k (fun hw => by
      rcases hTrW p a l ix hIx k hw with rfl | rfl <;> contradiction)
  · exact hS ix infos seeds st hOk k (fun hw => ha (hUnseeded.2.1 a sp ix hIx k hw).symm)
  · exact hCopyOA ix infos seeds oi ai own cp st hOk k (fun hw => by
      rcases hUnseeded.1 p a l sp o ix hIx k hw with rfl | rfl <;> contradiction)
  · exact hCopyOA ix infos seeds oi ai own cp st hOk k (fun hw => ha (hUnseeded.2.2 a o ix hIx k hw).symm)

theorem fold_slotCreationExcludesKey_untouched
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hU : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (hS : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame s)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hTrW : AspisContracts.SdkInstructionBuilders.transferWritable)
    {k : solana_pubkey.Pubkey} {calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1)}
    (hEx : ∀ c ∈ calls, SlotCreationExcludesKey k c) (st : PhysicalAccountState) :
    fold u s v w st (calls.map Entry.pool) k = st k := by
  induction calls generalizing st with
  | nil => rfl
  | cons c rest ih =>
    change fold u s v w (poolEffect u s st c) (rest.map Entry.pool) k = st k
    rw [ih (fun x hx => hEx x (List.mem_cons_of_mem _ hx))]
    exact slotCreationExcludesKey_untouched hU hS hCopyOA hUnseeded hTrW
      (hEx c List.mem_cons_self) st

/-- Exact three-branch call log emitted by a succeeding `processor.initialize_vault_account`:
1. `plain`: zero two-step allocate/assign (`InitializedEmpty` or `lamports == 0` `create_account` + `InitializeAccount3`);
2. `prefunded`: optional `transfer(payer, vaultKey, deficit)`, followed by succeeding
   `allocate(vaultKey, space)` (`space ≠ 355`), `assign(vaultKey, token)`, and `InitializeAccount3` (tag 18). -/
inductive SplInitVaultCallLog (pool token system vaultKey : solana_pubkey.Pubkey) :
    List (CallRecord processor.SolanaPoolCpiRuntimeV1) → Prop where
  | plain (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (hSafe : SplSafeCallLog pool token system calls) :
      SplInitVaultCallLog pool token system vaultKey calls
  | prefunded
      (optTr : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (hOptTr : optTr = [] ∨
        ∃ r0 r1 ixTr infosTr payer lam,
          optTr = [.invoke r0 r1 ixTr infosTr (.Ok ())] ∧
          solana_system_interface.instruction.transfer payer vaultKey lam = .ok ixTr)
      (r0 r1 r2 : processor.SolanaPoolCpiRuntimeV1)
      (space : U64) (ixAlloc ixAssign : solana_instruction.Instruction)
      (infos1 infos2 : Slice solana_account_info.AccountInfo)
      (seeds1 seeds2 : Slice (Slice (Slice U8)))
      (cInit18 : CallRecord processor.SolanaPoolCpiRuntimeV1)
      (hAlloc : solana_system_interface.instruction.allocate vaultKey space = .ok ixAlloc)
      (hAssign : solana_system_interface.instruction.assign vaultKey token = .ok ixAssign)
      (hNe355 : space.val ≠ 355)
      (hTok : (instruction cInit18).program_id = token)
      (hTag : (instruction cInit18).data.slice.val.head? = some 18#u8) :
      SplInitVaultCallLog pool token system vaultKey
        (optTr ++
          [.invoke_signed r0 r1 ixAlloc infos1 seeds1 (.Ok ()),
           .invoke_signed r1 r2 ixAssign infos2 seeds2 (.Ok ()),
           cInit18])

theorem fold_splInitVaultCallLog_preserves_safeAuthority
    {pool token system vaultKey : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (hInitCalls : SplInitVaultCallLog pool token system vaultKey calls)
    (st : PhysicalAccountState)
    (hEmpty : calls ≠ [] → (st vaultKey).copied_data.deref.val.length = 0)
    (hTrans : AspisE2E.PortH.L5.TransferPreservesRow system u s v w st (calls.map Entry.pool))
    (k : solana_pubkey.Pubkey)
    (hAuth : SafeAuthorityOwner pool token system (st k)) :
    SafeAuthorityOwner pool token system (fold u s v w st (calls.map Entry.pool) k) := by
  have hSysNeTok : system ≠ token := hBuilders.2.2.2.2.2.2.2 system token hSysId hTokId
  have hR2 := hTokOwner hSysNeTok hPoolNeTok
  cases hInitCalls with
  | plain calls hSafe =>
    exact fold_splSafeCallLog_preserves_safeAuthority hSysId hTokId hPoolNeTok hBuilders
      hTokOwner hSplCpi calls hSafe st k hAuth
  | prefunded optTr hOptTr r0 r1 r2 space ixAlloc ixAssign infos1 infos2 seeds1 seeds2 cInit18
      hAlloc hAssign hNe355 hTok hTag =>
    have hNonEmpty : optTr ++
        [.invoke_signed r0 r1 ixAlloc infos1 seeds1 (.Ok ()),
         .invoke_signed r1 r2 ixAssign infos2 seeds2 (.Ok ()), cInit18] ≠ [] := by
      intro h; exact List.append_ne_nil_of_right_ne_nil optTr (by simp) h
    have hLen0 : (st vaultKey).copied_data.deref.val.length = 0 := hEmpty hNonEmpty
    rw [List.map_append, fold_append]
    have hAfterTr :
        let st1 := fold u s v w st (optTr.map Entry.pool)
        (st1 vaultKey).copied_data.deref.val.length = 0 ∧
        SafeAuthorityOwner pool token system (st1 k) := by
      rcases hOptTr with rfl | ⟨ra, rb, ixTr, infosTr, payer, lam, rfl, hTr⟩
      · exact ⟨hLen0, hAuth⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
          AspisE2E.PortH.L5.TransferPreservesRow, AspisE2E.PortH.L5.SystemClauseLog,
          AspisE2E.PortH.L5.SystemClauseStep, AspisE2E.PortH.L5.TransferClause] at hTrans
        have hProgTr : ixTr.program_id = system :=
          system_built_program_id hBuilders hSysId (.transfer payer vaultKey lam hTr)
        have hTrData := (hTrans.1 trivial hProgTr payer vaultKey lam hTr vaultKey).2
        have hTrAuth := (hR2.2.1 ixTr st k hProgTr (.transfer payer vaultKey lam hTr) hAuth).1 infosTr
        exact ⟨by change (poolEffect u s st (.invoke ra rb ixTr infosTr (.Ok ())) vaultKey).copied_data.deref.val.length = 0; rw [hTrData]; exact hLen0,
               by change SafeAuthorityOwner pool token system (u ixTr infosTr st k); exact hTrAuth⟩
    let st1 := fold u s v w st (optTr.map Entry.pool)
    have hLen1 : (st1 vaultKey).copied_data.deref.val.length = 0 := hAfterTr.1
    have hAuth1 : SafeAuthorityOwner pool token system (st1 k) := hAfterTr.2
    simp only [List.map_cons, List.map_nil, fold, effect, poolEffect]
    have hAuth2 : SafeAuthorityOwner pool token system
        (s ixAssign infos2 seeds2 (s ixAlloc infos1 seeds1 st1) k) :=
      hR2.2.2 vaultKey space ixAlloc ixAssign st1 k infos1 seeds1 infos2 seeds2
        hAlloc hAssign hNe355 hLen1 hAuth1
    have h18A := hSplCpi.1.2 (instruction cInit18)
    cases cInit18 with
    | invoke _ _ ix infos _ => exact (h18A infos _ k hTok hTag hAuth2).1
    | invoke_copy_v1 _ _ ix infos _ _ => exact (h18A infos _ k hTok hTag hAuth2).1
    | invoke_copy_two_v1 _ _ ix infos _ _ _ => exact (h18A infos _ k hTok hTag hAuth2).1
    | invoke_signed _ _ ix infos seeds _ => exact (h18A infos _ k hTok hTag hAuth2).2 seeds
    | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact (h18A infos _ k hTok hTag hAuth2).2 seeds
    | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => exact (h18A infos _ k hTok hTag hAuth2).2 seeds
    | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => exact (h18A infos _ k hTok hTag hAuth2).2 seeds

theorem fold_splInitVaultCallLog_preserves
    {pool token system vaultKey : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (hInitCalls : SplInitVaultCallLog pool token system vaultKey calls)
    (st : PhysicalAccountState)
    (hEmpty : calls ≠ [] → (st vaultKey).copied_data.deref.val.length = 0)
    (hTrans : AspisE2E.PortH.L5.TransferPreservesRow system u s v w st (calls.map Entry.pool))
    (hShape : SplVaultShape pool token system sv st) :
    (fold u s v w st (calls.map Entry.pool) sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
    (fold u s v w st (calls.map Entry.pool) sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
    SafeAuthorityOwner pool token system (fold u s v w st (calls.map Entry.pool) sv.authority) := by
  have hSysNeTok : system ≠ token := hBuilders.2.2.2.2.2.2.2 system token hSysId hTokId
  have hR2 := hTokOwner hSysNeTok hPoolNeTok
  have hAuthOut : SafeAuthorityOwner pool token system
      (fold u s v w st (calls.map Entry.pool) sv.authority) :=
    fold_splInitVaultCallLog_preserves_safeAuthority hSysId hTokId hPoolNeTok hBuilders
      hTokOwner hSplCpi calls hInitCalls st hEmpty hTrans sv.authority hShape.2.2.2
  cases hInitCalls with
  | plain calls hSafe =>
    exact fold_splSafeCallLog_preserves hSysId hTokId hPoolNeTok hBuilders hTokOwner hSplCpi
      sv hValid calls hSafe st hShape
  | prefunded optTr hOptTr r0 r1 r2 space ixAlloc ixAssign infos1 infos2 seeds1 seeds2 cInit18
      hAlloc hAssign hNe355 hTok hTag =>
    have hNonEmpty : optTr ++
        [.invoke_signed r0 r1 ixAlloc infos1 seeds1 (.Ok ()),
         .invoke_signed r1 r2 ixAssign infos2 seeds2 (.Ok ()), cInit18] ≠ [] := by
      intro h; exact List.append_ne_nil_of_right_ne_nil optTr (by simp) h
    have hLen0 : (st vaultKey).copied_data.deref.val.length = 0 := hEmpty hNonEmpty
    have hOptSafe : SplSafeCallLog pool token system optTr := by
      rcases hOptTr with rfl | ⟨ra, rb, ixTr, infosTr, payer, lam, rfl, hTr⟩
      · exact .nil
      · exact .sysSingle _ [] (.transfer payer vaultKey lam hTr) .nil
    have hSt1 := fold_splSafeCallLog_preserves (v := v) (w := w) hSysId hTokId hPoolNeTok hBuilders hTokOwner hSplCpi
      sv hValid optTr hOptSafe st hShape
    let st1 := fold u s v w st (optTr.map Entry.pool)
    have hLen1 : (st1 vaultKey).copied_data.deref.val.length = 0 := by
      rcases hOptTr with rfl | ⟨ra, rb, ixTr, infosTr, payer, lam, rfl, hTr⟩
      · exact hLen0
      · simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
          AspisE2E.PortH.L5.TransferPreservesRow, AspisE2E.PortH.L5.SystemClauseLog,
          AspisE2E.PortH.L5.SystemClauseStep, AspisE2E.PortH.L5.TransferClause] at hTrans
        have hProgTr : ixTr.program_id = system :=
          system_built_program_id hBuilders hSysId (.transfer payer vaultKey lam hTr)
        have hTrData := (hTrans.1 trivial hProgTr payer vaultKey lam hTr vaultKey).2
        change (poolEffect u s st (.invoke ra rb ixTr infosTr (.Ok ())) vaultKey).copied_data.deref.val.length = 0
        rw [hTrData]; exact hLen0
    have hProgAlloc : ixAlloc.program_id = system :=
      system_built_program_id hBuilders hSysId (.allocate vaultKey space hAlloc)
    have hProgAssign : ixAssign.program_id = system :=
      system_built_program_id hBuilders hSysId (.assign vaultKey token hAssign)
    have hOw1 := (hR2.1 ixAlloc st1 sv.vaultKey (hSt1.1.trans hShape.1) hProgAlloc).2 infos1 seeds1
    let st2 := s ixAlloc infos1 seeds1 st1
    have hOw2 := (hR2.1 ixAssign st2 sv.vaultKey (hOw1.1.trans (hSt1.1.trans hShape.1)) hProgAssign).2 infos2 seeds2
    let st3 := s ixAssign infos2 seeds2 st2
    have hAuth3 : SafeAuthorityOwner pool token system (st3 sv.authority) :=
      hR2.2.2 vaultKey space ixAlloc ixAssign st1 sv.authority infos1 seeds1 infos2 seeds2
        hAlloc hAssign hNe355 hLen1 hSt1.2.2
    have hShape3 : SplVaultShape pool token system sv st3 :=
      (nonDebitingSpl_of_same_owner_data (hOw2.1.trans (hOw1.1.trans hSt1.1))
        (hOw2.2.trans (hOw1.2.trans hSt1.2.1)) (fun _ => hAuth3) hShape).1
    have h18V := hSplCpi.1.1 sv hValid (instruction cInit18)
    have hStep18 : (poolEffect u s st3 cInit18 sv.vaultKey).copied_owner = (st3 sv.vaultKey).copied_owner ∧
        (poolEffect u s st3 cInit18 sv.vaultKey).copied_data = (st3 sv.vaultKey).copied_data := by
      cases cInit18 with
      | invoke _ _ ix infos _ => exact (h18V infos st3 hTok hTag hShape3).1
      | invoke_copy_v1 _ _ ix infos _ _ => exact (h18V infos st3 hTok hTag hShape3).1
      | invoke_copy_two_v1 _ _ ix infos _ _ _ => exact (h18V infos st3 hTok hTag hShape3).1
      | invoke_signed _ _ ix infos seeds _ => exact (h18V infos st3 hTok hTag hShape3).2 seeds
      | invoke_signed_copy_v1 _ _ ix infos seeds _ _ => exact (h18V infos st3 hTok hTag hShape3).2 seeds
      | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => exact (h18V infos st3 hTok hTag hShape3).2 seeds
      | invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => exact (h18V infos st3 hTok hTag hShape3).2 seeds
    refine ⟨?_, ?_, hAuthOut⟩
    · rw [List.map_append, fold_append]
      exact hStep18.1.trans (hOw2.1.trans (hOw1.1.trans hSt1.1))
    · rw [List.map_append, fold_append]
      exact hStep18.2.trans (hOw2.2.trans (hOw1.2.trans hSt1.2.1))

/-! ### 1a. `SysSafeLog`: Every Pool Helper Assigning to `owner = pool` -/

/-- Single-step call-log invariant for helpers whose System CPIs all target `owner = pool`
(every Pool helper except `initialize_vault_account`). -/
def SysSafeLog {R : Type} (pool token system : solana_pubkey.Pubkey) (s : R × List (CallRecord R)) : Prop :=
  SplSafeCallLog pool token system s.2

private theorem append_sysSafe {R A : Type} {pool token system : solana_pubkey.Pubkey}
    (initial final : R × List (CallRecord R))
    (call : Result (A × R)) (record : R → R → A → CallRecord R) (answer : A)
    (good : ∀ before after answer, SystemSafeOwnerIx pool token system (instruction (record before after answer)))
    (hi : SysSafeLog pool token system initial)
    (h : appendCall initial.1 initial.2 call record = .ok (answer, final)) :
    SysSafeLog pool token system final := by
  unfold appendCall at h
  obtain ⟨⟨a, s⟩, hc, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact splSafeCallLog_append hi (.sysSingle _ [] (good _ _ _) .nil)

private theorem try_from_residual_ne_ok {α β ε : Type}
    {r : core.result.Result β ε} {res} {x : α}
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Break res))
    (hf : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame ε) res = .ok (.Ok x)) : False := by
  cases r with
  | Ok _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb
    cases Result.ok_injective hb
  | Err e =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at hb
    have hEq := core.ops.control_flow.ControlFlow.Break.inj (Result.ok_injective hb)
    subst hEq
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hf
    simp only [core.convert.FromSame, core.convert.IntoFrom.into, bind_tc_eq, bind_ok] at hf
    cases Result.ok_injective hf

private theorem invoke_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke initial ix infos = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed initial ix infos seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_copy_v1_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_copy_two_v1_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_two_v1 initial ix infos first second = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_v1_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_v1 initial ix infos seeds index = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_owner_and_account_v1_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (ownerIndex accountIndex : Usize)
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_owner_and_account_v1 initial ix infos seeds ownerIndex accountIndex = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem invoke_signed_copy_two_v1_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R)) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (h : (logged inst).invoke_signed_copy_two_v1 initial ix infos seeds first second = .ok (answer, final))
    (hi : SysSafeLog pool token system initial) (hx : SystemSafeOwnerIx pool token system ix) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  refine append_sysSafe initial final _ _ answer ?_ hi h
  intros; exact hx

private theorem append_tokenInit18_sysSafe {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (initial final : R × List (CallRecord R))
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (index : Usize)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (h : (logged inst).invoke_copy_v1 initial ix infos index = .ok (answer, final))
    (hi : SysSafeLog pool token system initial)
    (hTok : ix.program_id = token)
    (hTag : ix.data.slice.val.head? = some 18#u8) :
    SysSafeLog pool token system final := by
  dsimp only [logged] at h
  unfold appendCall at h
  obtain ⟨⟨a, s⟩, hc, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact splSafeCallLog_append hi (.tokenInit18 _ [] hTok hTag .nil)

/-- Tactic to discharge `SystemSafeOwnerIx pool token system ix` when `owner = pool` (closing
SPL2-F1 on `allocate_with_seed` as well as `create`/`assign`/`createSeed`/`assignSeed`). -/
macro "spl_sys_safe_good" : tactic => `(tactic|
  first
  | exact .transfer _ _ _ (by assumption)
  | exact .allocate _ _ (by assumption)
  | exact .allocateSeed _ _ _ _ _ (Or.inr (Or.inl rfl)) (by assumption)
  | exact .create _ _ _ _ _ (Or.inr (Or.inl rfl)) (by assumption)
  | exact .assign _ _ (Or.inr rfl) (by assumption)
  | exact .createSeed _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)) (by assumption)
  | exact .assignSeed _ _ _ _ (Or.inr rfl) (by assumption))

/-- Apply one logged primitive step for `SysSafeLog` when `owner = pool`. -/
macro "spl_sys_step" : tactic => `(tactic|
  first
  | assumption
  | (apply invoke_sysSafe _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_signed_sysSafe _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_copy_v1_sysSafe _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_copy_two_v1_sysSafe _ _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_signed_copy_v1_sysSafe _ _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_signed_copy_owner_and_account_v1_sysSafe _ _ _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good))
  | (apply invoke_signed_copy_two_v1_sysSafe _ _ _ _ _ _ _ _ _ (by assumption) _ (by spl_sys_safe_good)))

theorem splSafe_create_pda_pool {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
    (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_v1 (logged inst) runtime payer payer_owner account
      system_program_account exact_bytes pool signer_seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    repeat' spl_sys_step

private theorem usize_cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq, UScalar.size_def, UScalarTy.numBits]
  have hLt : x.val < 2 ^ 64 := by
    have hb := x.hBounds
    simp only [UScalar.size_def, UScalarTy.numBits] at hb
    rcases System.Platform.numBits_eq with hB | hB <;> rw [hB] at hb <;> omega
  exact Nat.mod_eq_of_lt hLt

private theorem branch_ok_continue_unit {ε : Type} {r : core.result.Result Unit ε}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue ())) : r = .Ok () := by
  cases r with
  | Ok u => cases u; rfl
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem from_residual_same_ne_ok {T E : Type}
    {e : core.result.Result Never E} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) e = .ok (.Ok v)) : False := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  cases e with
  | Ok inf => exact Never.rec (fun _ => False) inf
  | Err err =>
    dsimp only at h
    obtain ⟨w, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases Result.ok_injective h

/-- Exact log decomposition of `processor.create_or_allocate_pda_v1` with `owner = token` and
`exact_bytes ≠ 355` (used inside `initialize_vault_account`):
either a single `create_account(..., space, token)` (`space ≠ 355`), OR an optional `transfer`
followed by succeeding `[allocate(account.key, space), assign(account.key, token)]`. -/
theorem splSafe_create_pda_token_ok {pool token system : solana_pubkey.Pubkey}
    (r0 : processor.SolanaPoolCpiRuntimeV1) (l0 : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
    (signer_seeds : Slice (Slice U8))
    (rFin : processor.SolanaPoolCpiRuntimeV1) (lFin : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (hNe355 : exact_bytes.val ≠ 355)
    (h : processor.create_or_allocate_pda_v1 (logged solana) (r0, l0) payer payer_owner account
      system_program_account exact_bytes token signer_seeds = .ok (.Ok (), (rFin, lFin))) :
    ∃ seg, lFin = l0 ++ seg ∧
      (SplSafeCallLog pool token system seg ∨
        ∃ optTr rA rB rC space ixAlloc ixAssign infos1 infos2 seeds1 seeds2,
          (optTr = [] ∨
            ∃ ra rb ixTr infosTr lam,
              optTr = [.invoke ra rb ixTr infosTr (.Ok ())] ∧
              solana_system_interface.instruction.transfer payer.key account.key lam = .ok ixTr) ∧
          seg = optTr ++
            [.invoke_signed rA rB ixAlloc infos1 seeds1 (.Ok ()),
             .invoke_signed rB rC ixAssign infos2 seeds2 (.Ok ())] ∧
          solana_system_interface.instruction.allocate account.key space = .ok ixAlloc ∧
          solana_system_interface.instruction.assign account.key token = .ok ixAssign ∧
          space.val ≠ 355) := by
  have hNeCast : (UScalar.cast .U64 exact_bytes).val ≠ 355 := by
    rw [usize_cast_u64_val]; exact hNe355
  unfold processor.create_or_allocate_pda_v1 at h
  accepted_steps h
  all_goals
    have hPair := Prod.mk.inj (Result.ok_injective h)
    first
    | (have hErr := hPair.1; cases hErr; exact False.elim (from_residual_same_ne_ok (by assumption)))
    | (have hEqFin : _ = (rFin, lFin) := hPair.2
       have h1 : ∃ reqLam sp ixCr s s1,
           ∃ (res : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u,
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.create_account payer.key account.key reqLam sp token = .ok ixCr ∧
           (logged solana).invoke_signed (r0, l0) ixCr s s1 = .ok res ∧
           core.result.Result.Insts.CoreOpsTry.branch res.1 = .ok (.Continue u) ∧
           res.2 = (rFin, lFin) :=
         ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, hEqFin⟩
       obtain ⟨reqLam, sp, ixCr, s, s1, ⟨ans, rt1r, rt1l⟩, u, hSp, hCr, hInv, hBr, hEq⟩ := h1
       cases u
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       have hAns : ans = .Ok () := branch_ok_continue_unit hBr
       subst hAns
       obtain ⟨hR, hL⟩ := Prod.mk.inj hEq
       rw [hR, hL] at hInv
       dsimp only [logged] at hInv
       obtain ⟨_, hL1⟩ := appendCall_inv r0 rFin l0 lFin _ _ _ hInv
       exact ⟨[.invoke_signed r0 rFin ixCr s s1 (.Ok ())], hL1,
         Or.inl (.sysSingle _ [] (.create _ _ _ _ _ (Or.inr (Or.inr ⟨rfl, hNeCast⟩)) hCr) .nil)⟩)
    | (have hEqFin : _ = (rFin, lFin) := hPair.2
       have h3 : ∃ defLam ixTr s0,
           ∃ (res1 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u1 sp ixAl s1 s2,
           ∃ (res2 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u2 ixAs s3 s4,
           ∃ (res3 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u3,
           solana_system_interface.instruction.transfer payer.key account.key defLam = .ok ixTr ∧
           (logged solana).invoke (r0, l0) ixTr s0 = .ok res1 ∧
           core.result.Result.Insts.CoreOpsTry.branch res1.1 = .ok (.Continue u1) ∧
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.allocate account.key sp = .ok ixAl ∧
           (logged solana).invoke_signed res1.2 ixAl s1 s2 = .ok res2 ∧
           core.result.Result.Insts.CoreOpsTry.branch res2.1 = .ok (.Continue u2) ∧
           solana_system_interface.instruction.assign account.key token = .ok ixAs ∧
           (logged solana).invoke_signed res2.2 ixAs s3 s4 = .ok res3 ∧
           core.result.Result.Insts.CoreOpsTry.branch res3.1 = .ok (.Continue u3) ∧
           res3.2 = (rFin, lFin) :=
         ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           by assumption, by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, by assumption, hEqFin⟩
       obtain ⟨defLam, ixTr, s0, ⟨ans1, rt1r, rt1l⟩, u1, sp, ixAl, s1, s2, ⟨ans2, rt2r, rt2l⟩, u2,
         ixAs, s3, s4, ⟨ans3, rt3r, rt3l⟩, u3,
         hTr, hInv1, hBr1, hSp, hAl, hInv2, hBr2, hAs, hInv3, hBr3, hEq⟩ := h3
       cases u1; cases u2; cases u3
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       have hAns1 : ans1 = .Ok () := branch_ok_continue_unit hBr1
       have hAns2 : ans2 = .Ok () := branch_ok_continue_unit hBr2
       have hAns3 : ans3 = .Ok () := branch_ok_continue_unit hBr3
       subst hAns1; subst hAns2; subst hAns3
       obtain ⟨hR, hL⟩ := Prod.mk.inj hEq
       rw [hR, hL] at hInv3
       dsimp only [logged] at hInv1 hInv2 hInv3
       obtain ⟨_, hL1⟩ := appendCall_inv r0 rt1r l0 rt1l _ _ _ hInv1
       obtain ⟨_, hL2⟩ := appendCall_inv rt1r rt2r rt1l rt2l _ _ _ hInv2
       obtain ⟨_, hL3⟩ := appendCall_inv rt2r rFin rt2l lFin _ _ _ hInv3
       refine ⟨[.invoke r0 rt1r ixTr s0 (.Ok ()),
         .invoke_signed rt1r rt2r ixAl s1 s2 (.Ok ()),
         .invoke_signed rt2r rFin ixAs s3 s4 (.Ok ())], ?_, Or.inr ?_⟩
       · rw [hL3, hL2, hL1]; simp [List.append_assoc]
       · exact ⟨[.invoke r0 rt1r ixTr s0 (.Ok ())], rt1r, rt2r, rFin, UScalar.cast .U64 exact_bytes,
           ixAl, ixAs, s1, s3, s2, s4, Or.inr ⟨r0, rt1r, ixTr, s0, defLam, rfl, hTr⟩, rfl, hAl, hAs, hNeCast⟩)
    | (have hEqFin : _ = (rFin, lFin) := hPair.2
       have h2 : ∃ sp ixAl s1 s2,
           ∃ (res1 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u1 ixAs s3 s4,
           ∃ (res2 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u2,
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.allocate account.key sp = .ok ixAl ∧
           (logged solana).invoke_signed (r0, l0) ixAl s1 s2 = .ok res1 ∧
           core.result.Result.Insts.CoreOpsTry.branch res1.1 = .ok (.Continue u1) ∧
           solana_system_interface.instruction.assign account.key token = .ok ixAs ∧
           (logged solana).invoke_signed res1.2 ixAs s3 s4 = .ok res2 ∧
           core.result.Result.Insts.CoreOpsTry.branch res2.1 = .ok (.Continue u2) ∧
           res2.2 = (rFin, lFin) :=
         ⟨_, _, _, _, _, _, _, _, _, _, _,
           by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, hEqFin⟩
       obtain ⟨sp, ixAl, s1, s2, ⟨ans1, rt1r, rt1l⟩, u1, ixAs, s3, s4, ⟨ans2, rt2r, rt2l⟩, u2,
         hSp, hAl, hInv1, hBr1, hAs, hInv2, hBr2, hEq⟩ := h2
       cases u1; cases u2
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       have hAns1 : ans1 = .Ok () := branch_ok_continue_unit hBr1
       have hAns2 : ans2 = .Ok () := branch_ok_continue_unit hBr2
       subst hAns1; subst hAns2
       obtain ⟨hR, hL⟩ := Prod.mk.inj hEq
       rw [hR, hL] at hInv2
       dsimp only [logged] at hInv1 hInv2
       obtain ⟨_, hL1⟩ := appendCall_inv r0 rt1r l0 rt1l _ _ _ hInv1
       obtain ⟨_, hL2⟩ := appendCall_inv rt1r rFin rt1l lFin _ _ _ hInv2
       refine ⟨[.invoke_signed r0 rt1r ixAl s1 s2 (.Ok ()),
         .invoke_signed rt1r rFin ixAs s3 s4 (.Ok ())], ?_, Or.inr ?_⟩
       · rw [hL2, hL1]; simp [List.append_assoc]
       · exact ⟨[], r0, rt1r, rFin, UScalar.cast .U64 exact_bytes, ixAl, ixAs, s1, s3, s2, s4,
           Or.inl rfl, rfl, hAl, hAs, hNeCast⟩)

theorem splSafe_create_pda_copy_owner_and_account {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
    (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer
      payer_owner account system_program_account exact_bytes pool signer_seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; repeat' spl_sys_step)
    | (repeat' spl_sys_step)

private theorem solana_invoke_raw {r0 r1 : processor.SolanaPoolCpiRuntimeV1}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {ans : core.result.Result Unit solana_program_error.ProgramError}
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke r0 ix infos = .ok (ans, r1)) :
    solana_program.program.invoke ix infos = .ok ans := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke at h
  obtain ⟨r, hr, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have h1 := (Prod.mk.inj (Result.ok_injective heq)).1
  rwa [h1] at hr

private theorem solana_invoke_signed_raw {r0 r1 : processor.SolanaPoolCpiRuntimeV1}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))}
    {ans : core.result.Result Unit solana_program_error.ProgramError}
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed r0 ix infos seeds = .ok (ans, r1)) :
    solana_program.program.invoke_signed ix infos seeds = .ok ans := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed at h
  obtain ⟨r, hr, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have h1 := (Prod.mk.inj (Result.ok_injective heq)).1
  rwa [h1] at hr

private theorem solana_invoke_copy_oa_raw {r0 r1 : processor.SolanaPoolCpiRuntimeV1}
    {ix : solana_instruction.Instruction} {infos : Slice solana_account_info.AccountInfo}
    {seeds : Slice (Slice (Slice U8))} {oi ai : Usize}
    {ans : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError}
    (h : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 r0 ix infos seeds oi ai = .ok (ans, r1)) :
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok ans := by
  unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_owner_and_account_v1 at h
  obtain ⟨r, hr, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have h1 := (Prod.mk.inj (Result.ok_injective heq)).1
  rwa [h1] at hr

/-- Every CPI emitted by a succeeding `create_or_allocate_pda_copy_owner_and_account_v1` with
`payer.key ≠ k` and `account.key ≠ k` satisfies `SlotCreationExcludesKey k`. -/
theorem slotExcludes_create_pda_copy_oa_ok {k : solana_pubkey.Pubkey}
    (runtime final : processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
    (account system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (owner : solana_pubkey.Pubkey) (signer_seeds : Slice (Slice U8))
    (res : solana_pubkey.Pubkey × account_write.AccountCopyV1)
    (hPNe : payer.key ≠ k) (hANe : account.key ≠ k)
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) runtime payer
      payer_owner account system_program_account exact_bytes owner signer_seeds = .ok (.Ok res, final))
    (hi : ∀ c ∈ runtime.2, SlotCreationExcludesKey k c) :
    ∀ c ∈ final.2, SlotCreationExcludesKey k c := by
  have hApp : ∀ {s0 s1 : processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1)}
      {c : CallRecord processor.SolanaPoolCpiRuntimeV1},
      s1.2 = s0.2 ++ [c] → (∀ x ∈ s0.2, SlotCreationExcludesKey k x) →
      SlotCreationExcludesKey k c → ∀ x ∈ s1.2, SlotCreationExcludesKey k x := by
    intro s0 s1 c hEq h0 hc x hx
    rw [hEq] at hx
    rcases List.mem_append.mp hx with hL | hR
    · exact h0 x hL
    · simp only [List.mem_singleton] at hR; subst hR; exact hc
  rcases runtime with ⟨r0, l0⟩; rcases final with ⟨rF, lF⟩
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  accepted_steps h
  all_goals
    first
    | (have hPair := Prod.mk.inj (Result.ok_injective h); have hE := hPair.1; cases hE;
       exact False.elim (from_residual_same_ne_ok (by assumption)))
    | (have h1 : ∃ reqLam sp ixCr s s1,
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.create_account payer.key account.key reqLam sp owner = .ok ixCr ∧
           (logged solana).invoke_signed_copy_owner_and_account_v1 (r0, l0) ixCr s s1 0#usize 1#usize =
             .ok (.Ok res, (rF, lF)) :=
         ⟨_, _, _, _, _, by assumption, by assumption, h⟩
       obtain ⟨reqLam, sp, ixCr, s, s1, hSp, hCr, hInv⟩ := h1
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       dsimp only [logged] at hInv
       obtain ⟨hRaw, hL1⟩ := appendCall_inv r0 rF l0 lF _ _ _ hInv
       exact hApp (s0 := (r0, l0)) (s1 := (rF, lF)) hL1 hi
         (Or.inr (Or.inr (Or.inl ⟨r0, rF, ixCr, s, s1, 0#usize, 1#usize, res.1, res.2,
           payer.key, account.key, reqLam, UScalar.cast .U64 exact_bytes, owner,
           rfl, hCr, solana_invoke_copy_oa_raw hRaw, hPNe, hANe⟩))))
    | (have h3 : ∃ defLam ixTr s0,
           ∃ (res1 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u1 sp ixAl s1 s2,
           ∃ (res2 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u2 ixAs s3 s4,
           solana_system_interface.instruction.transfer payer.key account.key defLam = .ok ixTr ∧
           (logged solana).invoke (r0, l0) ixTr s0 = .ok res1 ∧
           core.result.Result.Insts.CoreOpsTry.branch res1.1 = .ok (.Continue u1) ∧
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.allocate account.key sp = .ok ixAl ∧
           (logged solana).invoke_signed res1.2 ixAl s1 s2 = .ok res2 ∧
           core.result.Result.Insts.CoreOpsTry.branch res2.1 = .ok (.Continue u2) ∧
           solana_system_interface.instruction.assign account.key owner = .ok ixAs ∧
           (logged solana).invoke_signed_copy_owner_and_account_v1 res2.2 ixAs s3 s4 0#usize 1#usize =
             .ok (.Ok res, (rF, lF)) :=
         ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
           by assumption, by assumption, by assumption, by assumption,
           by assumption, by assumption, by assumption, by assumption, h⟩
       obtain ⟨defLam, ixTr, s0, ⟨ans1, rt1r, rt1l⟩, u1, sp, ixAl, s1, s2, ⟨ans2, rt2r, rt2l⟩, u2,
         ixAs, s3, s4, hTr, hInv1, hBr1, hSp, hAl, hInv2, hBr2, hAs, hInv3⟩ := h3
       cases u1; cases u2
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       have hAns1 : ans1 = .Ok () := branch_ok_continue_unit hBr1
       have hAns2 : ans2 = .Ok () := branch_ok_continue_unit hBr2
       subst hAns1; subst hAns2
       dsimp only [logged] at hInv1 hInv2 hInv3
       obtain ⟨hRaw1, hL1⟩ := appendCall_inv r0 rt1r l0 rt1l _ _ _ hInv1
       obtain ⟨hRaw2, hL2⟩ := appendCall_inv rt1r rt2r rt1l rt2l _ _ _ hInv2
       obtain ⟨hRaw3, hL3⟩ := appendCall_inv rt2r rF rt2l lF _ _ _ hInv3
       have h1 := hApp (s0 := (r0, l0)) (s1 := (rt1r, rt1l)) hL1 hi
         (Or.inl ⟨r0, rt1r, ixTr, s0, payer.key, account.key, defLam, rfl, hTr, solana_invoke_raw hRaw1, hPNe, hANe⟩)
       have h2 := hApp (s0 := (rt1r, rt1l)) (s1 := (rt2r, rt2l)) hL2 h1
         (Or.inr (Or.inl ⟨rt1r, rt2r, ixAl, s1, s2, account.key, UScalar.cast .U64 exact_bytes, rfl, hAl, solana_invoke_signed_raw hRaw2, hANe⟩))
       exact hApp (s0 := (rt2r, rt2l)) (s1 := (rF, lF)) hL3 h2
         (Or.inr (Or.inr (Or.inr ⟨rt2r, rF, ixAs, s3, s4, 0#usize, 1#usize, res.1, res.2,
           account.key, owner, rfl, hAs, solana_invoke_copy_oa_raw hRaw3, hANe⟩))))
    | (have h2 : ∃ sp ixAl s1 s2,
           ∃ (res1 : core.result.Result Unit solana_program_error.ProgramError ×
             (processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))),
           ∃ u1 ixAs s3 s4,
           lift (UScalar.cast .U64 exact_bytes) = .ok sp ∧
           solana_system_interface.instruction.allocate account.key sp = .ok ixAl ∧
           (logged solana).invoke_signed (r0, l0) ixAl s1 s2 = .ok res1 ∧
           core.result.Result.Insts.CoreOpsTry.branch res1.1 = .ok (.Continue u1) ∧
           solana_system_interface.instruction.assign account.key owner = .ok ixAs ∧
           (logged solana).invoke_signed_copy_owner_and_account_v1 res1.2 ixAs s3 s4 0#usize 1#usize =
             .ok (.Ok res, (rF, lF)) :=
         ⟨_, _, _, _, _, _, _, _, _,
           by assumption, by assumption, by assumption, by assumption, by assumption, h⟩
       obtain ⟨sp, ixAl, s1, s2, ⟨ans1, rt1r, rt1l⟩, u1, ixAs, s3, s4,
         hSp, hAl, hInv1, hBr1, hAs, hInv2⟩ := h2
       cases u1
       have hSpEq : sp = UScalar.cast .U64 exact_bytes := (Result.ok_injective hSp).symm
       subst hSpEq
       have hAns1 : ans1 = .Ok () := branch_ok_continue_unit hBr1
       subst hAns1
       dsimp only [logged] at hInv1 hInv2
       obtain ⟨hRaw1, hL1⟩ := appendCall_inv r0 rt1r l0 rt1l _ _ _ hInv1
       obtain ⟨hRaw2, hL2⟩ := appendCall_inv rt1r rF rt1l lF _ _ _ hInv2
       have h1 := hApp (s0 := (r0, l0)) (s1 := (rt1r, rt1l)) hL1 hi
         (Or.inr (Or.inl ⟨r0, rt1r, ixAl, s1, s2, account.key, UScalar.cast .U64 exact_bytes, rfl, hAl, solana_invoke_signed_raw hRaw1, hANe⟩))
       exact hApp (s0 := (rt1r, rt1l)) (s1 := (rF, lF)) hL2 h1
         (Or.inr (Or.inr (Or.inr ⟨rt1r, rF, ixAs, s3, s4, 0#usize, 1#usize, res.1, res.2,
           account.key, owner, rfl, hAs, solana_invoke_copy_oa_raw hRaw2, hANe⟩))))

theorem splSafe_create_pda_copy {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_v1 (logged inst) runtime payer account
      system_program_account exact_bytes pool signer_seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; repeat' spl_sys_step)
    | (repeat' spl_sys_step)

theorem splSafe_create_pda_copy_two {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_two_v1 (logged inst) runtime payer account
      system_program_account exact_bytes pool signer_seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_or_allocate_pda_copy_two_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; repeat' spl_sys_step)
    | (repeat' spl_sys_step)

theorem splSafe_create_with_seed_copy_with_rent {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (base : solana_account_info.AccountInfo)
    (seed : Str) (system_program_account : solana_account_info.AccountInfo)
    (exact_bytes : Usize) (base_signer_seeds : Slice (Slice U8))
    (rent : solana_rent.Rent)
    (answer : core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 (logged inst) runtime payer account
      base seed system_program_account exact_bytes pool base_signer_seeds rent = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_or_allocate_with_seed_copy_with_rent_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; repeat' spl_sys_step)
    | (repeat' spl_sys_step)

/-- **SPL-F1 / SPL2-F1 / SPL2-F3 vault init classification**: every CPI emitted by a succeeding
`processor.initialize_vault_account` satisfies `SplInitVaultCallLog pool token system vault_account.key`,
and whenever `preparation = .InitializedEmpty` the emitted call list is empty (`[]`). -/
theorem splSafe_initialize_vault_account_ok {pool token system : solana_pubkey.Pubkey}
    (r0 : processor.SolanaPoolCpiRuntimeV1) (l0 : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program_id poolKey : solana_pubkey.Pubkey)
    (mint vault_account token_program payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (system_program_account : solana_account_info.AccountInfo)
    (preparation : processor.VaultPreparationV1)
    (rFin : processor.SolanaPoolCpiRuntimeV1) (lFin : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : processor.initialize_vault_account (logged solana) (r0, l0) program_id poolKey mint vault_account
      token_program payer payer_owner system_program_account preparation = .ok (.Ok (), (rFin, lFin))) :
    ∃ vcalls, lFin = l0 ++ vcalls ∧
      SplInitVaultCallLog pool token system vault_account.key vcalls ∧
      (vcalls ≠ [] → preparation = .CreateAndInitialize) := by
  unfold processor.initialize_vault_account at h
  obtain ⟨b, hbEq, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  split_ifs at h with hb
  · have hFin : (r0, l0) = (rFin, lFin) := (Prod.mk.inj (Result.ok_injective h)).2
    cases hFin
    exact ⟨[], by simp, .plain [] .nil, fun hne => False.elim (hne rfl)⟩
  · have hPrep : preparation = .CreateAndInitialize := by
      cases preparation with
      | CreateAndInitialize => rfl
      | InitializedEmpty =>
        unfold processor.VaultPreparationV1.Insts.CoreCmpPartialEqVaultPreparationV1.eq
          processor.VaultPreparationV1.read_discriminant at hbEq
        have ht : b = true := by
          have := Result.ok_injective hbEq
          simpa using this.symm
        exact False.elim (hb ht)
    obtain ⟨⟨_, bump⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨s, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨s1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨seeds, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨p, hpTok, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hpEq : p = token := Result.ok_injective (hpTok.symm.trans hTokId); subst p
    obtain ⟨⟨rCr, ⟨rt1r, rt1l⟩⟩, hCr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cf0, hBr0, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cf0 with
    | Break res0 =>
      obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hOk : rErr = .Ok () := (Prod.mk.inj (Result.ok_injective h)).1
      exact False.elim (try_from_residual_ne_ok hBr0 (hOk ▸ hFr))
    | Continue _ =>
      have hCrOk : rCr = .Ok () := branch_ok_continue_unit hBr0
      rw [hCrOk] at hCr
      obtain ⟨seg, hSegEq, hSegKind⟩ :=
        splSafe_create_pda_token_ok (pool := pool) (token := token) (system := system)
          r0 l0 payer payer_owner vault_account system_program_account
          vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES seeds rt1r rt1l
          (by unfold vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES; decide) hCr
      obtain ⟨⟨auth, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨data1, hPush, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨s2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨data2, hExt, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨am, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨am1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      simp only [Aeneas.Std.lift, bind_ok] at h
      obtain ⟨⟨ai, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨⟨ai1, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨⟨ai2, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨⟨r1, ⟨rt2r, rt2l⟩⟩, hInv, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨cf1, hBr1, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf1 with
      | Break res1 =>
        obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        have hOk : rErr = .Ok () := (Prod.mk.inj (Result.ok_injective h)).1
        exact False.elim (try_from_residual_ne_ok hBr1 (hOk ▸ hFr))
      | Continue copy =>
        obtain ⟨r2, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        dsimp only [logged] at hInv
        obtain ⟨_, hL2⟩ := appendCall_inv rt1r rt2r rt1l rt2l _ _ _ hInv
        have hFin : (rt2r, rt2l) = (rFin, lFin) := (Prod.mk.inj (Result.ok_injective h)).2
        rcases Prod.mk.inj hFin with ⟨rfl, rfl⟩
        obtain ⟨rest, hr⟩ := extend_head data1 data2 processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT []
          s2 (initial_push _ _ _ hPush) hExt
        have hHead18 : data2.slice.val.head? = some 18#u8 := by
          change data2.val.head? = some 18#u8
          rw [hr]; unfold processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT; rfl
        let c18 : CallRecord processor.SolanaPoolCpiRuntimeV1 :=
          .invoke_copy_v1 rt1r rt2r
            { program_id := token,
              accounts := alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [am, am1])),
              data := data2 }
            (Array.to_slice (Array.make 3#usize [ai, ai1, ai2])) 0#usize r1
        refine ⟨seg ++ [c18], by rw [hL2, hSegEq, List.append_assoc], ?_, fun _ => hPrep⟩
        rcases hSegKind with hSafe | ⟨optTr, rA, rB, rC, space, ixAl, ixAs, ins1, ins2, sds1, sds2,
            hOpt, hSegEq', hAl, hAs, hNe⟩
        · exact .plain _ (splSafeCallLog_append hSafe (.tokenInit18 c18 [] rfl hHead18 .nil))
        · rw [hSegEq', List.append_assoc]
          exact .prefunded optTr
            (hOpt.imp id (fun ⟨ra, rb, ixTr, infosTr, lam, h1, h2⟩ => ⟨ra, rb, ixTr, infosTr, payer.key, lam, h1, h2⟩))
            rA rB rC space ixAl ixAs ins1 ins2 sds1 sds2 c18 hAl hAs hNe rfl hHead18

theorem splSafe_initialize_native_vault_account {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (poolKey : solana_pubkey.Pubkey)
    (vault_account payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
    (system_program_account : solana_account_info.AccountInfo)
    (preparation : processor.VaultPreparationV1) (rent : solana_rent.Rent)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_native_vault_account (logged inst) runtime pool poolKey
      vault_account payer payer_owner system_program_account preparation rent = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.initialize_native_vault_account at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)

theorem splSafe_create_initialize_lane_if_needed {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner_after_creation : Option solana_pubkey.Pubkey)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged inst) pool accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)

/-- Joint `SysSafeLog` + `SlotCreationExcludesKey k` invariant for `create_initialize_lane_if_needed_v1`
when `accounts` has unique keys and `k = vaultAcc.key` (at index 10) while `lane < 8` (index `1 + lane < 9`)
and `payer` is at index 12. -/
private def InitSlotInv (pool token system k : solana_pubkey.Pubkey)
    (s : processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1)) : Prop :=
  SplSafeCallLog pool token system s.2 ∧ ∀ c ∈ s.2, SlotCreationExcludesKey k c

private theorem initSlotInv_create_lane_ok {pool token system k : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize) (hLaneLt : lane.val < 8)
    (payer_owner_after_creation : Option solana_pubkey.Pubkey)
    (runtime final : processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (res : (Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
    (hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ k)
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane
      payer_owner_after_creation runtime = .ok (.Ok res, final))
    (hi : InitSlotInv pool token system k runtime) :
    InitSlotInv pool token system k final := by
  refine ⟨splSafe_create_initialize_lane_if_needed solana accounts plan lane
      payer_owner_after_creation runtime (.Ok res) final h hi.1, ?_⟩
  unfold pair_forest.create_initialize_lane_if_needed_v1 at h
  obtain ⟨p, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  split_ifs at h with hb
  · simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨b1, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨s, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨aPayer, hPayer, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨pOwn, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨aLane, hLane, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨aSys, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨laneBytes, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨rCr, rt1⟩, hCr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cf, hBr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cf with
    | Break res0 =>
      obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hOk : rErr = .Ok res := (Prod.mk.inj (Result.ok_injective h)).1
      exact False.elim (try_from_residual_ne_ok hBr (hOk ▸ hFr))
    | Continue pair =>
      have hFin : rt1 = final := (Prod.mk.inj (Result.ok_injective h)).2
      subst hFin
      have hCrOk : rCr = .Ok pair := by
        cases rCr with
        | Ok v =>
          unfold core.result.Result.Insts.CoreOpsTry.branch at hBr
          cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBr); rfl
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBr
      rw [hCrOk] at hCr
      have hPNe : aPayer.key ≠ k :=
        hNeIdx pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX aPayer hPayer
          (by unfold pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX; decide)
      have hIdxNe10 : (Std.Usize.wrapping_add pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX lane).val ≠ 10 := by
        rw [Usize.wrapping_add_val_eq]
        have hSize : 2 ^ 32 ≤ UScalar.size .Usize := by
          simp only [UScalar.size_def, UScalarTy.numBits]
          rcases System.Platform.numBits_eq with hB | hB <;> simp [hB]
        have h1 : pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX.val = 1 := by
          unfold pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX; rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
        omega
      have hLNe : aLane.key ≠ k := hNeIdx _ aLane hLane hIdxNe10
      exact slotExcludes_create_pda_copy_oa_ok runtime rt1 aPayer pOwn aLane aSys laneBytes pool _ pair
        hPNe hLNe hCr hi.2
  · have hFin : runtime = final := (Prod.mk.inj (Result.ok_injective h)).2
    subst hFin; exact hi.2

theorem splSafe_create_native_initialize_lane_if_needed {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner_after_creation : Option solana_pubkey.Pubkey)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) pool accounts plan
      lane payer_owner_after_creation runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.create_native_initialize_lane_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_pda_copy_owner_and_account inst _ _ _ _ _ _ _ _ _ (by assumption) hi)

private theorem splSafe_step_native_lane {R : Type} (pool token system : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner_after_creation : Option solana_pubkey.Pubkey)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_lane_if_needed_v1 (logged inst) pool accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final :=
  splSafe_create_native_initialize_lane_if_needed inst accounts plan lane
    payer_owner_after_creation runtime answer final h hi

private theorem splSafe_step_create_owner_acc {R : Type} (pool token system : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (payer : solana_account_info.AccountInfo)
    (payer_owner : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (system_program_account : solana_account_info.AccountInfo) (exact_bytes : Usize)
    (signer_seeds : Slice (Slice U8))
    (answer : core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged inst) runtime payer
      payer_owner account system_program_account exact_bytes pool signer_seeds = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final :=
  splSafe_create_pda_copy_owner_and_account inst runtime payer payer_owner account
    system_program_account exact_bytes signer_seeds answer final h hi

private theorem splSafe_step_init_native_vault {R : Type} (pool token system : solana_pubkey.Pubkey)
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R)) (poolKey : solana_pubkey.Pubkey)
    (vault_account payer : solana_account_info.AccountInfo) (payer_owner : solana_pubkey.Pubkey)
    (system_program_account : solana_account_info.AccountInfo)
    (preparation : processor.VaultPreparationV1) (rent : solana_rent.Rent)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.initialize_native_vault_account (logged inst) runtime pool poolKey
      vault_account payer payer_owner system_program_account preparation rent = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final :=
  splSafe_initialize_native_vault_account inst runtime poolKey vault_account payer
    payer_owner system_program_account preparation rent answer final h hi

private theorem initSlot_step_lane {pool token system k : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (lane : Usize)
    (payer_owner_after_creation : Option solana_pubkey.Pubkey)
    (runtime final : processor.SolanaPoolCpiRuntimeV1 × List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (answer : core.result.Result ((Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
      solana_program_error.ProgramError)
    (res : (Option solana_pubkey.Pubkey) × (Option account_write.AccountCopyV1))
    (h : pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan lane
      payer_owner_after_creation runtime = .ok (answer, final))
    (hOk : answer = .Ok res)
    (hLaneLt : lane.val < 8)
    (hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ k)
    (hi : InitSlotInv pool token system k runtime) :
    InitSlotInv pool token system k final :=
  initSlotInv_create_lane_ok accounts plan lane hLaneLt payer_owner_after_creation runtime final res
    hNeIdx (hOk ▸ h) hi

open Lean Meta Elab Tactic in
/-- O(1)-per-step chain tactic for `SysSafeLog` (native init) and `InitSlotInv` (SPL init). -/
elab "spl_safe_chain" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOf ``SysSafeLog do throwError "not a SysSafeLog goal"
  let tArgs := target.getAppArgs
  let pool := tArgs[1]!
  let token := tArgs[2]!
  let system := tArgs[3]!
  let state := tArgs[4]!
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let ret := rhs.getAppArgs.back!
    let fn := lhs.getAppFn
    let some f := fn.constName? | continue
    let args := lhs.getAppArgs
    let helper? : Option Name :=
      if f == ``pair_forest.create_native_initialize_lane_if_needed_v1 then some ``splSafe_step_native_lane
      else if f == ``processor.create_or_allocate_pda_copy_owner_and_account_v1 then some ``splSafe_step_create_owner_acc
      else if f == ``processor.initialize_native_vault_account then some ``splSafe_step_init_native_vault
      else none
    let some helper := helper? | continue
    let saved ← saveState
    try
      let out ← mkAppM ``Prod.snd #[ret]
      unless ← isDefEq out state do saved.restore; continue
      let instArg := args[1]!
      unless instArg.isAppOf ``logged do saved.restore; continue
      let original := instArg.getAppArgs.back!
      let answer ← mkAppM ``Prod.fst #[ret]
      -- drop `pool` arg since it's already in `pool` parameter
      let proof ←
        if f == ``pair_forest.create_native_initialize_lane_if_needed_v1 then
          mkAppM helper (#[pool, token, system, original] ++ args.extract 3 args.size ++ #[answer, out, mkFVar d.fvarId])
        else if f == ``processor.create_or_allocate_pda_copy_owner_and_account_v1 then
          -- args: [R, inst, runtime, payer, payer_owner, account, sys, exact_bytes, owner(=pool), seeds]
          mkAppM helper (#[pool, token, system, original, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[9]!, answer, out, mkFVar d.fvarId])
        else
          -- initialize_native_vault_account: [R, inst, runtime, program_id(=pool), poolKey, vault, payer, payer_owner, sys, prep, rent]
          mkAppM helper (#[pool, token, system, original, args[2]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, answer, out, mkFVar d.fvarId])
      replaceMainGoal (← goal.apply proof)
      return
    catch _ => saved.restore
  throwError "no spl_safe_chain step"

/-- Exact SPL `AS8I` `create_initialize_accounts_v1` split into:
- `preCalls` (`master` + `lanes 0..7`): `SplSafeCallLog pool token system preCalls` AND every call
  satisfies `SlotCreationExcludesKey vaultAcc.key` (leaving `vaultAcc.key` untouched);
- `vcalls` (`initialize_vault_account`): `SplInitVaultCallLog pool token system vaultAcc.key vcalls`
  with `vcalls ≠ [] → plan.vault_preparation = .CreateAndInitialize`. -/
theorem splSafe_create_initialize_accounts_ok {pool token system : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1)
    (r0 : processor.SolanaPoolCpiRuntimeV1) (l0 : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : pair_forest.InitializeCreatedV1)
    (rFin : processor.SolanaPoolCpiRuntimeV1) (lFin : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (vaultAcc : solana_account_info.AccountInfo)
    (hVaultIdx : Slice.index_usize accounts pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX = .ok vaultAcc)
    (hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ vaultAcc.key)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (r0, l0) =
      .ok (.Ok created, (rFin, lFin)))
    (hi : InitSlotInv pool token system vaultAcc.key (r0, l0)) :
    ∃ pre vcalls,
      lFin = pre ++ vcalls ∧
      SplSafeCallLog pool token system pre ∧
      (∀ c ∈ pre, SlotCreationExcludesKey vaultAcc.key c) ∧
      SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
      (vcalls ≠ [] → plan.vault_preparation = .CreateAndInitialize) := by
  unfold pair_forest.create_initialize_accounts_v1 at h
  obtain ⟨aMaster, hMaster, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨aMint, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨aVault, hV, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hVEq : aVault = vaultAcc := Result.ok_injective (hV.symm.trans hVaultIdx); subst aVault
  obtain ⟨aTok, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨aPayer, hPayer, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨aSys, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨bM, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hStep0 : ∀ rt0 po0 (mc0 : Option account_write.AccountCopyV1),
      InitSlotInv pool token system vaultAcc.key rt0 →
      (do
        let (r1, rt1) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 0#usize po0 rt0
        match r1 with
        | core.result.Result.Ok c0 =>
          let (po1, lc0) := c0
          do
          let (r2, rt2) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 1#usize po1 rt1
          match r2 with
          | core.result.Result.Ok c1 =>
            let (po2, lc1) := c1
            do
            let (r3, rt3) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 2#usize po2 rt2
            match r3 with
            | core.result.Result.Ok c2 =>
              let (po3, lc2) := c2
              do
              let (r4, rt4) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 3#usize po3 rt3
              match r4 with
              | core.result.Result.Ok c3 =>
                let (po4, lc3) := c3
                do
                let (r5, rt5) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 4#usize po4 rt4
                match r5 with
                | core.result.Result.Ok c4 =>
                  let (po5, lc4) := c4
                  do
                  let (r6, rt6) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 5#usize po5 rt5
                  match r6 with
                  | core.result.Result.Ok c5 =>
                    let (po6, lc5) := c5
                    do
                    let (r7, rt7) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 6#usize po6 rt6
                    match r7 with
                    | core.result.Result.Ok c6 =>
                      let (po7, lc6) := c6
                      do
                      let (r8, rt8) ← pair_forest.create_initialize_lane_if_needed_v1 (logged solana) pool accounts plan 7#usize po7 rt7
                      match r8 with
                      | core.result.Result.Ok c7 =>
                        let (po8, lc7) := c7
                        do
                        let poV ← pair_forest.initialize_payer_owner_v1 aPayer po8
                        let (r9, rt9) ← processor.initialize_vault_account (logged solana) rt8 pool plan.expected_master
                          aMint vaultAcc aTok aPayer poV aSys plan.vault_preparation
                        match r9 with
                        | core.result.Result.Ok _ =>
                          ok ((core.result.Result.Ok
                            ({ created := Array.make 9#usize [mc0, lc0, lc1, lc2, lc3, lc4, lc5, lc6, lc7] } :
                              pair_forest.InitializeCreatedV1) :
                              core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError), rt9)
                        | core.result.Result.Err err =>
                          ok (core.result.Result.Err err, rt9)
                      | core.result.Result.Err err => ok (core.result.Result.Err err, rt8)
                    | core.result.Result.Err err => ok (core.result.Result.Err err, rt7)
                  | core.result.Result.Err err => ok (core.result.Result.Err err, rt6)
                | core.result.Result.Err err => ok (core.result.Result.Err err, rt5)
              | core.result.Result.Err err => ok (core.result.Result.Err err, rt4)
            | core.result.Result.Err err => ok (core.result.Result.Err err, rt3)
          | core.result.Result.Err err => ok (core.result.Result.Err err, rt2)
        | core.result.Result.Err err => ok (core.result.Result.Err err, rt1)) = .ok (.Ok created, (rFin, lFin)) →
      ∃ pre vcalls,
        lFin = pre ++ vcalls ∧
        SplSafeCallLog pool token system pre ∧
        (∀ c ∈ pre, SlotCreationExcludesKey vaultAcc.key c) ∧
        SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
        (vcalls ≠ [] → plan.vault_preparation = .CreateAndInitialize) := by
    intro rt0 po0 mc0 hInv0 hLanes
    obtain ⟨⟨r1, rt1⟩, hC1, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r1 with | Err _ => simp at hLanes | Ok p1 =>
    rcases p1 with ⟨po1, lc0⟩
    have hInv1 := initSlotInv_create_lane_ok accounts plan 0#usize (by decide) po0 rt0 rt1 (po1, lc0) hNeIdx hC1 hInv0
    obtain ⟨⟨r2, rt2⟩, hC2, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r2 with | Err _ => simp at hLanes | Ok p2 =>
    rcases p2 with ⟨po2, lc1⟩
    have hInv2 := initSlotInv_create_lane_ok accounts plan 1#usize (by decide) po1 rt1 rt2 (po2, lc1) hNeIdx hC2 hInv1
    obtain ⟨⟨r3, rt3⟩, hC3, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r3 with | Err _ => simp at hLanes | Ok p3 =>
    rcases p3 with ⟨po3, lc2⟩
    have hInv3 := initSlotInv_create_lane_ok accounts plan 2#usize (by decide) po2 rt2 rt3 (po3, lc2) hNeIdx hC3 hInv2
    obtain ⟨⟨r4, rt4⟩, hC4, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r4 with | Err _ => simp at hLanes | Ok p4 =>
    rcases p4 with ⟨po4, lc3⟩
    have hInv4 := initSlotInv_create_lane_ok accounts plan 3#usize (by decide) po3 rt3 rt4 (po4, lc3) hNeIdx hC4 hInv3
    obtain ⟨⟨r5, rt5⟩, hC5, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r5 with | Err _ => simp at hLanes | Ok p5 =>
    rcases p5 with ⟨po5, lc4⟩
    have hInv5 := initSlotInv_create_lane_ok accounts plan 4#usize (by decide) po4 rt4 rt5 (po5, lc4) hNeIdx hC5 hInv4
    obtain ⟨⟨r6, rt6⟩, hC6, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r6 with | Err _ => simp at hLanes | Ok p6 =>
    rcases p6 with ⟨po6, lc5⟩
    have hInv6 := initSlotInv_create_lane_ok accounts plan 5#usize (by decide) po5 rt5 rt6 (po6, lc5) hNeIdx hC6 hInv5
    obtain ⟨⟨r7, rt7⟩, hC7, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r7 with | Err _ => simp at hLanes | Ok p7 =>
    rcases p7 with ⟨po7, lc6⟩
    have hInv7 := initSlotInv_create_lane_ok accounts plan 6#usize (by decide) po6 rt6 rt7 (po7, lc6) hNeIdx hC7 hInv6
    obtain ⟨⟨r8, rt8⟩, hC8, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r8 with | Err _ => simp at hLanes | Ok p8 =>
    rcases p8 with ⟨po8, lc7⟩
    have hInv8 := initSlotInv_create_lane_ok accounts plan 7#usize (by decide) po7 rt7 rt8 (po8, lc7) hNeIdx hC8 hInv7
    obtain ⟨poV, _, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    obtain ⟨⟨r9, rt9⟩, hC9, hLanes⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hLanes
    cases r9 with | Err _ => simp at hLanes | Ok u9 =>
    cases u9
    have hRt9 : rt9 = (rFin, lFin) := (Prod.mk.inj (Result.ok_injective hLanes)).2
    subst hRt9
    rcases rt8 with ⟨rt8r, rt8l⟩
    obtain ⟨vcalls, hSplit, hVLog, hPrep⟩ :=
      splSafe_initialize_vault_account_ok (pool := pool) (token := token) (system := system)
        rt8r rt8l pool plan.expected_master aMint vaultAcc aTok aPayer poV aSys
        plan.vault_preparation rFin lFin hTokId hC9
    exact ⟨rt8l, vcalls, hSplit, hInv8.1, hInv8.2, hVLog, hPrep⟩
  split_ifs at h with hMasterCreate
  · simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨s, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨pOwn, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨rM, rtM⟩, hCrM, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨cfM, hBrM, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases cfM with
    | Break res0 =>
      obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      have hOk : rErr = .Ok created := (Prod.mk.inj (Result.ok_injective h)).1
      exact False.elim (try_from_residual_ne_ok hBrM (hOk ▸ hFr))
    | Continue pairM =>
      have hCrMOk : rM = .Ok pairM := by
        cases rM with
        | Ok v =>
          unfold core.result.Result.Insts.CoreOpsTry.branch at hBrM
          cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hBrM); rfl
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hBrM
      rw [hCrMOk] at hCrM
      have hPNe : aPayer.key ≠ vaultAcc.key :=
        hNeIdx pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX aPayer hPayer
          (by unfold pair_forest.FOREST_INIT_PAYER_ACCOUNT_INDEX; decide)
      have hMNe : aMaster.key ≠ vaultAcc.key :=
        hNeIdx pair_forest.FOREST_MASTER_ACCOUNT_INDEX aMaster hMaster
          (by unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX; decide)
      have hInvM : InitSlotInv pool token system vaultAcc.key rtM :=
        ⟨splSafe_create_pda_copy_owner_and_account solana (r0, l0) aPayer pOwn aMaster aSys _ _
           (.Ok pairM) rtM hCrM hi.1,
         slotExcludes_create_pda_copy_oa_ok (r0, l0) rtM aPayer pOwn aMaster aSys _ pool _ pairM
           hPNe hMNe hCrM hi.2⟩
      rcases pairM with ⟨poM, cpM⟩
      dsimp at h
      exact hStep0 rtM (some poM) (some cpM) hInvM h
  · exact hStep0 (r0, l0) none none hi h

theorem splSafe_create_native_initialize_accounts {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.InitializePlanV1) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result pair_forest.InitializeCreatedV1 solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_native_initialize_accounts_v1 (logged inst) pool accounts plan rent
      runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.create_native_initialize_accounts_v1 at h
  accepted_steps h
  all_goals
    try (have he := Result.ok_injective h; cases he)
    repeat' (first | exact hi | spl_safe_chain)

theorem splSafe_create_checkpoint_account_if_needed {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (planned : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (preparation : processor.FreshPdaPreparationV1)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Option account_write.AccountCopyV1) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.create_checkpoint_account_if_needed_v1 (logged inst) pool accounts planned
      preparation runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.create_checkpoint_account_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_pda_copy inst _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_pda_copy inst _ _ _ _ _ _ _ _ (by assumption) hi)

theorem splSafe_prepare_fresh_deposit_page {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (payer page system_program : solana_account_info.AccountInfo)
    (lane_key : solana_pubkey.Pubkey) (page_number : U64) (bump : U8)
    (preparation : processor.FreshPdaPreparationV1) (is_native : Bool) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result ((Option Usize) × (Option U64)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_fresh_deposit_page_v1 (logged inst) pool payer page system_program
      lane_key page_number bump preparation is_native rent runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.prepare_fresh_deposit_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       first
       | exact splSafe_create_pda_copy inst _ _ _ _ _ _ _ _ (by assumption) hi
       | exact splSafe_create_pda_copy_two inst _ _ _ _ _ _ _ _ (by assumption) hi)
    | exact splSafe_create_pda_copy inst _ _ _ _ _ _ _ _ (by assumption) hi
    | exact splSafe_create_pda_copy_two inst _ _ _ _ _ _ _ _ (by assumption) hi

theorem splSafe_prepare_deposit_writable_page {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (lane_account current_page : solana_account_info.AccountInfo)
    (mode : pair_forest.PairForestDepositPageModeV1) (is_native : Bool) (token_start : Usize)
    (rent : solana_rent.Rent) (runtime : R × List (CallRecord R))
    (answer : core.result.Result (Usize × (Option Usize) × (Option U64)) solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_deposit_writable_page_v1 (logged inst) pool accounts lane_account
      current_page mode is_native token_start rent runtime = .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.prepare_deposit_writable_page_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_prepare_fresh_deposit_page inst _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_prepare_fresh_deposit_page inst _ _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi)

theorem splSafe_create_nullifier_marker_if_needed {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (runtime : R × List (CallRecord R))
    (master_account : solana_account_info.AccountInfo) (master_signer_seeds : Slice (Slice U8))
    (marker_account payer system_program_account : solana_account_info.AccountInfo)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1) (rent : solana_rent.Rent)
    (answer : core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × (Option Usize))
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged inst) runtime pool
      master_account master_signer_seeds marker_account payer system_program_account planned rent =
      .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_with_seed_copy_with_rent inst _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_with_seed_copy_with_rent inst _ _ _ _ _ _ _ _ _ _ _ (by assumption) hi)

/-- Exported for `E2ESplVaultCustody`: every CPI emitted by `prepare_terminal_marker_v1` satisfies
`SplSafeCallLog pool token system` (all System CPIs assigning to `owner = pool`). -/
theorem splSafe_prepare_terminal_marker {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime : R × List (CallRecord R))
    (answer : core.result.Result (pair_forest.PairForestSpendLayoutV1 ×
      nullifier.PlannedPairForestNullifierMarkerV1 ×
      (Option pair_forest.TerminalWithdrawalPlanV1) ×
      (Option pair_forest.TerminalWithdrawalPlanV1) × (Option Usize))
      solana_program_error.ProgramError)
    (final : R × List (CallRecord R))
    (h : pair_forest.prepare_terminal_marker_v1 (logged inst) pool accounts inputs rent runtime =
      .ok (answer, final))
    (hi : SysSafeLog pool token system runtime) : SysSafeLog pool token system final := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := Result.ok_injective h; cases he; exact hi)
    | (have he := Result.ok_injective h; cases he;
       exact splSafe_create_nullifier_marker_if_needed inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi)
    | (exact splSafe_create_nullifier_marker_if_needed inst _ _ _ _ _ _ _ _ _ _ (by assumption) hi)

/-! ### 1b. Exact `AS8D` Deposit Plan Target Provenance (SPL-F1) & Root-Account Info Provenance (SPL-F2) -/

/-- **SPL-F1 deposit tag-12 provenance**: `vault.plan_legacy_deposit_transfer_from_identity_v1`
builds a tag-12 `TransferChecked` instruction whose `program_id = LEGACY_SPL_TOKEN_PROGRAM_ID`. -/
theorem deposit_identity_token_tag12 (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount =
      .ok (.Ok p)) :
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok p.instruction.program_id ∧
    p.instruction.data.slice.val.head? = some 12#u8 := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    refine ⟨by assumption, ?_⟩
    have hP : ∃ first middle out bytes last,
        alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize)
          vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT = .ok first ∧
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first bytes = .ok middle ∧
        alloc.vec.Vec.push middle last = .ok out ∧
        out = _ :=
      ⟨_, _, _, _, _, by assumption, by assumption, by assumption, rfl⟩
    obtain ⟨first, middle, out, bytes, last, hp1, hp2, hp3, hOutEq⟩ := hP
    obtain ⟨rest1, hr1⟩ := extend_head first middle vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT [] bytes
      (initial_push _ _ _ hp1) hp2
    have hPushVal : (middle.val ++ [last]).head? = some 12#u8 := by
      rw [hr1]; unfold vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT; rfl
    simp only [alloc.vec.Vec.push] at hp3
    split at hp3
    · have hEq := Result.ok_injective hp3
      rw [← hOutEq]
      change out.val.head? = some 12#u8
      rw [← hEq]; simpa [alloc.vec.Vec.from_val] using hPushVal
    · exact False.elim (by have hm := congrArg Result.match hp3; simp at hm)

/-- Native deposit transfer instructions are System `transfer` calls (`SystemSafeOwnerIx.transfer`). -/
theorem native_deposit_identity_sys {pool token system : solana_pubkey.Pubkey}
    (program poolKey : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (rent : solana_rent.Rent) (p : vault.NativeDepositTransferPlanV1)
    (h : vault.plan_native_deposit_transfer_from_identity_v1 program poolKey identity accounts amount rent =
      .ok (.Ok p)) :
    SystemSafeOwnerIx pool token system p.instruction := by
  unfold vault.plan_native_deposit_transfer_from_identity_v1 at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he
    exact .transfer _ _ _ (by assumption)

def SplExactDepositPlan (pool token system : solana_pubkey.Pubkey) (plan : pair_forest.DepositTransferPlanV1) : Prop :=
  match plan with
  | .Spl p => p.instruction.program_id = token ∧ p.instruction.data.slice.val.head? = some 12#u8
  | .Native p => SystemSafeOwnerIx pool token system p.instruction

private theorem branch_ok_continue_any {α ε : Type} {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rfl
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

theorem deposit_plan_exact {pool token system : solana_pubkey.Pubkey}
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (is_native : Bool)
    (rent : solana_rent.Rent) (p : pair_forest.DepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count is_native rent =
      .ok (.Ok p)) :
    SplExactDepositPlan pool token system p := by
  unfold pair_forest.plan_deposit_transfer_v1 at h
  cases is_native
  · simp only [Bool.false_eq_true, ite_false] at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      have hCall : ∃ r0,
          vault.plan_legacy_deposit_transfer_from_identity_v1 program _ inputs.master.identity _ _ = .ok r0 ∧
          core.result.Result.Insts.CoreOpsTry.branch r0 = .ok (.Continue _) :=
        ⟨_, by assumption, by assumption⟩
      obtain ⟨r0, hC, hBr⟩ := hCall
      rw [branch_ok_continue_any hBr] at hC
      obtain ⟨hT, hTag⟩ := deposit_identity_token_tag12 _ _ _ _ _ _ hC
      exact ⟨Result.ok_injective (hT.symm.trans hTokId), hTag⟩
  · simp only [ite_true] at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      have hCall : ∃ r0,
          vault.plan_native_deposit_transfer_from_identity_v1 program _ inputs.master.identity _ _ rent = .ok r0 ∧
          core.result.Result.Insts.CoreOpsTry.branch r0 = .ok (.Continue _) :=
        ⟨_, by assumption, by assumption⟩
      obtain ⟨r0, hC, hBr⟩ := hCall
      rw [branch_ok_continue_any hBr] at hC
      exact native_deposit_identity_sys (pool := pool) (token := token) (system := system) _ _ _ _ _ _ _ hC

theorem adjust_deposit_plan_exact {pool token system : solana_pubkey.Pubkey}
    (plan plan1 : pair_forest.DepositTransferPlanV1) (upd : Option U64)
    (hs : SplExactDepositPlan pool token system plan)
    (h : pair_forest.adjust_deposit_transfer_plan_v1 plan upd = .ok (.Ok plan1)) :
    SplExactDepositPlan pool token system plan1 := by
  cases plan with
  | Spl p =>
    unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
    have he := core.result.Result.Ok.inj (Result.ok_injective h)
    cases he; exact hs
  | Native p =>
    unfold pair_forest.adjust_deposit_transfer_plan_v1 at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he; exact hs

private theorem slice_index_mem {α : Type} {s : Slice α} {i : Usize} {a : α}
    (h : Slice.index_usize s i = .ok a) : a ∈ s.val := by
  simp only [Slice.index_usize] at h
  have hGet : s[i]? = s.val[i.val]? := rfl
  rw [hGet] at h
  cases hL : s.val[i.val]? with
  | none => rw [hL] at h; exact False.elim (by have := congrArg Result.match h; simp at this)
  | some x =>
    rw [hL] at h
    have hx := Result.ok_injective h
    subst hx
    exact List.mem_of_getElem? hL

/-- `AS8D` settlement (`settle_deposit_transfer_v1`) preserves `SplVaultShape` and never debits
`splVaultAmount`, using:
- on `.Spl p`: `deposit_calls_exact9` + `deposit_infos_order9` + `range_account_index` + `clone` +
  `hRootNonSig` (`RootPdaNonSignerRow`) to discharge narrowed SPL-R3(b);
- on `.Native p`: `SystemSafeOwnerIx.transfer` + repaired SPL-R2 (`ix.program_id = system`). -/
private theorem deposit_settlement_preserves_spl
    {pool token system : solana_pubkey.Pubkey}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeTok : pool ≠ token)
    (hBuilders : SystemBuilders12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system u s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (program : solana_pubkey.Pubkey)
    (r a : processor.SolanaPoolCpiRuntimeV1) (accounts : Slice solana_account_info.AccountInfo)
    (start : Usize) (plan : pair_forest.DepositTransferPlanV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_deposit_transfer_v1 (logged solana) program (r, []) accounts start plan =
      .ok (.Ok (), (a, calls)))
    (hExact : SplExactDepositPlan pool token system plan)
    (hRootNonSig : ∀ acc ∈ accounts.val, acc.key = sv.authority → acc.is_signer = false)
    (st : PhysicalAccountState) :
    NonDebitingSplTransition pool token system sv st (fold u s v w st (calls.map Entry.pool)) := by
  cases plan with
  | Spl p =>
    obtain ⟨hProgTok, hTag12⟩ := hExact
    obtain ⟨tokens, infos, back, sourceAfter, vaultAfter, hRange, hInfos, hCallLogged⟩ :=
      deposit_calls_exact9 (logged solana) program (r, []) (a, calls) accounts start p h
    obtain ⟨m, src, auth, tgt, prog, hm, hsrc, hauth, htgt, hprog, hInfosEq⟩ :=
      deposit_infos_order9 clone tokens infos back hInfos
    subst infos
    dsimp only [logged] at hCallLogged
    obtain ⟨_, hLog⟩ := appendCall_inv r a [] calls _ _ _ hCallLogged
    rw [hLog]
    simp only [List.nil_append, List.map_cons, List.map_nil, fold, effect, poolEffect]
    have hAllInRoot : ∀ acc ∈ (Array.to_slice (Array.make 5#usize [src, m, tgt, auth, prog])).val,
        acc ∈ accounts.val := by
      intro acc hMem
      have hMemL : acc ∈ [src, m, tgt, auth, prog] := by
        simpa [Array.to_slice, Array.make_val, Slice.from_val] using hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemL
      rcases hMemL with hEq | hEq | hEq | hEq | hEq <;> rw [hEq]
      · exact slice_index_mem (range_account_index accounts tokens start _ 1#usize src hRange hsrc).2
      · exact slice_index_mem (range_account_index accounts tokens start _ 0#usize m hRange hm).2
      · exact slice_index_mem (range_account_index accounts tokens start _ 3#usize tgt hRange htgt).2
      · exact slice_index_mem (range_account_index accounts tokens start _ 2#usize auth hRange hauth).2
      · exact slice_index_mem (range_account_index accounts tokens start _ 4#usize prog hRange hprog).2
    have hCpiNonSig : ∀ acc ∈ (Array.to_slice (Array.make 5#usize [src, m, tgt, auth, prog])).val,
        acc.key = sv.authority → acc.is_signer = false :=
      fun acc hM hK => hRootNonSig acc (hAllInRoot acc hM) hK
    intro hShape
    exact hSplCpi.2.1 sv hValid p.instruction
      (Array.to_slice (Array.make 5#usize [src, m, tgt, auth, prog])) st
      hProgTok hTag12 hCpiNonSig hShape
  | Native p =>
    dsimp only [SplExactDepositPlan] at hExact
    unfold pair_forest.settle_deposit_transfer_v1 at h
    simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨nativeAccs, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    obtain ⟨⟨resInfo, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases resInfo with
    | Err _ => simp at h
    | Ok infos =>
      obtain ⟨⟨resCall, rt1⟩, hCall, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨cf, hBr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf with
      | Break res =>
        obtain ⟨rErr, hFr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        have hOk : rErr = .Ok () := (Prod.mk.inj (Result.ok_injective h)).1
        exact False.elim (try_from_residual_ne_ok hBr (hOk ▸ hFr))
      | Continue copies =>
        obtain ⟨rVal, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        have hRtEq : rt1 = (a, calls) := (Prod.mk.inj (Result.ok_injective h)).2
        subst hRtEq
        dsimp only [logged] at hCall
        obtain ⟨_, hLog⟩ := appendCall_inv r a [] calls _ _ _ hCall
        rw [hLog, List.nil_append]
        refine fold_splSafeCallLog_nonDebiting hSysId hTokId hPoolNeTok hBuilders hTokOwner hSplCpi
          sv hValid _ (.sysSingle _ [] ?_ .nil) st
        exact hExact

/-! ### 1c. `.WRITE`-Only Suffix Preservation (Owner/Data at `sv.vaultKey` + `NotTokenMultisig` at `sv.authority`) -/

def WritesOnly {R : Type} (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .WRITE _ _ _ _ _ => True
    | _ => False

private theorem writesOnly_append {R : Type} {a b : List (Entry R)}
    (ha : WritesOnly a) (hb : WritesOnly b) : WritesOnly (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · exact ha e h1
  · exact hb e h2

private def SuffixWritesOnly {R : Type} (l0 out : List (Entry R)) : Prop :=
  ∃ ws, out = l0 ++ ws ∧ WritesOnly ws

private theorem suffixWritesOnly_refl {R : Type} (l0 : List (Entry R)) :
    SuffixWritesOnly l0 l0 :=
  ⟨[], by simp, by simp [WritesOnly]⟩

private theorem suffixWritesOnly_write {R : Type} {l0 l1 : List (Entry R)}
    (a : solana_account_info.AccountInfo) (lo hi : Usize) (bs : Slice U8)
    (ans : core.result.Result Unit solana_program_error.ProgramError)
    (h : SuffixWritesOnly l0 l1) :
    SuffixWritesOnly l0 (l1 ++ [.WRITE a lo hi bs ans]) := by
  obtain ⟨ws, rfl, hWO⟩ := h
  refine ⟨ws ++ [.WRITE a lo hi bs ans], by rw [List.append_assoc], ?_⟩
  exact writesOnly_append hWO (by simp [WritesOnly])

private theorem suffixWritesOnly_trans {R : Type} {l0 l1 l2 : List (Entry R)}
    (h1 : SuffixWritesOnly l0 l1) (h2 : SuffixWritesOnly l1 l2) :
    SuffixWritesOnly l0 l2 := by
  obtain ⟨ws1, rfl, hWO1⟩ := h1
  obtain ⟨ws2, rfl, hWO2⟩ := h2
  exact ⟨ws1 ++ ws2, by rw [List.append_assoc], writesOnly_append hWO1 hWO2⟩

private theorem rootWrites_split {R : Type} (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (l0 out : List (Entry R))
    (h : rootWrites a pw l0 = .ok (.Ok (), out)) :
    SuffixWritesOnly l0 out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      try casesm* Unit
      subst_vars
      repeat' (apply suffixWritesOnly_write)
      exact suffixWritesOnly_refl _

private theorem initializeWrites_split {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (l0 out : List (Entry R))
    (h : initializeWrites accounts created master lanes l0 = .ok (.Ok (), out)) :
    SuffixWritesOnly l0 out := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    repeat' (apply suffixWritesOnly_write)
    exact suffixWritesOnly_refl _

private theorem checkpointWrites_split {R : Type} (ca ma : solana_account_info.AccountInfo)
    (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (l0 out : List (Entry R))
    (h : checkpointWrites ca ma len ci mi l0 = .ok (.Ok (), out)) :
    SuffixWritesOnly l0 out := by
  unfold checkpointWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    repeat' (apply suffixWritesOnly_write)
    exact suffixWritesOnly_refl _

private theorem depositWrites_split {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (l0 out : List (Entry R))
    (h : depositWrites accounts index created mode inputs l0 = .ok (.Ok (), out)) :
    SuffixWritesOnly l0 out := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    exact suffixWritesOnly_trans (suffixWritesOnly_write _ _ _ _ _ (suffixWritesOnly_refl _))
      (rootWrites_split _ _ _ _ h)

/-- Any `.WRITE`-only suffix whose writes exclude `sv.vaultKey`, satisfy `Checked` and
`write_account_data_v1 = .ok (.Ok ())`, and satisfy `WriteLogInBounds32` preserves both
`sv.vaultKey`'s owner/data (via `rows.writeFrame`) and `SafeAuthorityOwner` at `sv.authority`
(via `writeData_preserves_safeAuthorityOwner rows.writeBoundary`). -/
theorem fold_writesOnly_preserves_spl {R : Type}
    {pool token system : solana_pubkey.Pubkey} {sv : SplVaultSpec}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (hWriteFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (hWriteBnd : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (ws : List (Entry R))
    (hWO : WritesOnly ws)
    (hExcl : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws → a.key ≠ sv.vaultKey)
    (hSrc : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ ws →
      lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
      ans = .Ok () ∧ account_write.write_account_data_v1 a lo hi bytes = .ok (.Ok ()))
    (st : PhysicalAccountState)
    (hInB : WriteLogInBounds32 u s v w lp st (ws.map liftEntry30)) :
    NonDebitingSplTransition pool token system sv st (fold u s v w st ws) := by
  induction ws generalizing st with
  | nil => intro hS; exact ⟨hS, le_refl _⟩
  | cons e rest ih =>
    have heWO := hWO e List.mem_cons_self
    cases e with
    | pool _ => exact False.elim heWO
    | verifier _ => exact False.elim heWO
    | WRITE a lo hi bytes ans =>
      simp only [List.map_cons, liftEntry30, WriteLogInBounds32, effect32] at hInB
      obtain ⟨hBoundStep, hBoundRest⟩ := hInB
      obtain ⟨hLoHi, hDiff, hAns, hOk⟩ := hSrc a lo hi bytes ans List.mem_cons_self
      subst hAns
      have hNe : a.key ≠ sv.vaultKey := hExcl a lo hi bytes (.Ok ()) List.mem_cons_self
      have hEqV := hWriteFrame a lo hi bytes st sv.vaultKey hNe
      have hOne : NonDebitingSplTransition pool token system sv st (effect (R := R) u s v w st (.WRITE a lo hi bytes (.Ok ()))) := by
        dsimp only [effect]
        exact nonDebitingSpl_of_same_owner_data
          (congrArg account_write.AccountCopyV1.copied_owner hEqV)
          (congrArg account_write.AccountCopyV1.copied_data hEqV)
          (writeData_preserves_safeAuthorityOwner hWriteBnd a lo hi bytes st hLoHi hDiff hBoundStep hOk sv.authority)
      exact nonDebitingSpl_trans hOne
        (ih (fun x hx => hWO x (List.mem_cons_of_mem _ hx))
            (fun a' lo' hi' b' ans' hx => hExcl a' lo' hi' b' ans' (List.mem_cons_of_mem _ hx))
            (fun a' lo' hi' b' ans' hx => hSrc a' lo' hi' b' ans' (List.mem_cons_of_mem _ hx))
            (effect (R := R) u s v w st (.WRITE a lo hi bytes (.Ok ()))) hBoundRest)

/-! ### 1d. Split Decompositions for `initializeTrace`, `checkpointTrace`, `depositTrace` -/

/-- When `processor.plan_vault_initialization` selects `.CreateAndInitialize`, the vault account
passed both `vault_account.owner = system` and `AccountInfo.data_is_empty vault_account = .ok true`. -/
theorem plan_vault_initialization_create_empty
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {system : solana_pubkey.Pubkey}
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (program poolKey mint : solana_pubkey.Pubkey)
    (vault_account : solana_account_info.AccountInfo)
    (h : processor.plan_vault_initialization program poolKey mint vault_account =
      .ok (.Ok .CreateAndInitialize)) :
    vault_account.owner = system ∧
    solana_account_info.AccountInfo.data_is_empty vault_account = .ok true := by
  unfold processor.plan_vault_initialization at h
  obtain ⟨⟨p, _⟩, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨b, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  split_ifs at h with hb hExec hSig hWr
  · obtain ⟨pe, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
  · obtain ⟨pe, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
  · obtain ⟨pe, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h
  · obtain ⟨p1, hp1, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    have hp1Eq : p1 = system := Result.ok_injective (hp1.symm.trans hSysId); subst p1
    obtain ⟨b1, hb1, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    split_ifs at h with hOwnSys
    · obtain ⟨b2, hb2, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      split_ifs at h with hEmpty
      · refine ⟨?_, by rwa [hEmpty] at hb2⟩
        unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
        rw [eqRow, hOwnSys] at hb1
        exact of_decide_eq_true (Result.ok_injective hb1)
      · obtain ⟨r, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        obtain ⟨cf, hBr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
        cases cf with
        | Continue _ => cases Result.ok_injective h
        | Break res => exact False.elim (try_from_residual_ne_ok hBr h)
    · obtain ⟨r, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      obtain ⟨cf, hBr, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
      cases cf with
      | Continue _ => cases Result.ok_injective h
      | Break res => exact False.elim (try_from_residual_ne_ok hBr h)
  · obtain ⟨pe, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h; cases Result.ok_injective h

private theorem initializeTrace_spl_split {pool token system : solana_pubkey.Pubkey}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hSysId : solana_sdk_ids.system_program.id = .ok system)
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (r s : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : initializeTrace solana pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    ∃ preCalls vcalls ws,
      out = preCalls.map Entry.pool ++ vcalls.map Entry.pool ++ ws ∧
      SplSafeCallLog pool token system preCalls ∧
      WritesOnly ws ∧
      (vcalls = [] ∨
        ∃ vaultAcc,
          Slice.index_usize accounts 10#usize = .ok vaultAcc ∧
          (∀ c ∈ preCalls, SlotCreationExcludesKey vaultAcc.key c) ∧
          SplInitVaultCallLog pool token system vaultAcc.key vcalls ∧
          solana_account_info.AccountInfo.data_is_empty vaultAcc = .ok true) := by
  unfold initializeTrace nativeInitializeTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift, Result.ok.injEq]
    subst_vars
    try unfold create_initialize_accounts_v1Trace at *
    try unfold create_native_initialize_accounts_v1Trace at *
    obtain ⟨calls, source, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    obtain ⟨ws, hWsEq, hWO⟩ := initializeWrites_split _ _ _ _ _ _ (by assumption)
    first
    | (refine ⟨calls, [], ws, by simp [hWsEq, logEq], ?_, hWO, Or.inl rfl⟩
       exact splSafe_create_native_initialize_accounts solana _ _ _ _ _ _ source .nil)
    | (have hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()) := by
         first
         | assumption
         | (have hEx : ∃ rU, processor.require_unique_accounts accounts = .ok rU ∧
               core.result.Result.Insts.CoreOpsTry.branch rU = .ok (.Continue ()) :=
              ⟨_, by assumption, by assumption⟩
            obtain ⟨rU, hU, hBrU⟩ := hEx
            rw [branch_ok_continue_unit hBrU] at hU
            exact hU)
       have hPlan : ∃ plan, pair_forest.plan_initialize_accounts_v1 pool accounts = .ok (.Ok plan) ∧
           pair_forest.create_initialize_accounts_v1 (logged solana) pool accounts plan (r, []) =
             .ok (.Ok _, (_, calls)) :=
         ⟨_, by assumption, source⟩
       obtain ⟨plan, hPlanOk, hCreateOk⟩ := hPlan
       obtain ⟨mintAcc, vaultAcc, _, hV10, hPlanVault⟩ :=
         AspisRefine.State.Initialize11.initialize_plan_vault11 pool accounts plan hPlanOk
       have hNeIdx : ∀ i a, Slice.index_usize accounts i = .ok a → i.val ≠ 10 → a.key ≠ vaultAcc.key := by
         intro i a hi hNe10
         exact unique_accounts_disjoint eqRow accounts hUniq i 10#usize a vaultAcc
           (fun hEq => hNe10 (by subst hEq; rfl)) hi hV10
       obtain ⟨pre, vcalls, hCallsEq, hPreSafe, hPreExcl, hVLog, hVPrep⟩ :=
         splSafe_create_initialize_accounts_ok (pool := pool) (token := token) (system := system)
           accounts plan r [] _ _ calls vaultAcc
           (by simpa only [pair_forest.FOREST_INIT_VAULT_ACCOUNT_INDEX] using hV10)
           hNeIdx hTokId hCreateOk ⟨.nil, fun _ hm => by cases hm⟩
       refine ⟨pre, vcalls, ws, ?_, hPreSafe, hWO, ?_⟩
       · rw [hWsEq, logEq, hCallsEq, List.map_append]
       · by_cases hVEmpty : vcalls = []
         · exact Or.inl hVEmpty
         · have hPrepCr : plan.vault_preparation = .CreateAndInitialize := hVPrep hVEmpty
           rw [hPrepCr] at hPlanVault
           have hEmpty := (plan_vault_initialization_create_empty eqRow hSysId pool
             plan.expected_master mintAcc.key vaultAcc hPlanVault).2
           exact Or.inr ⟨vaultAcc, hV10, hPreExcl, hVLog, hEmpty⟩)

private theorem checkpointTrace_spl_split {R : Type} {pool token system : solana_pubkey.Pubkey}
    (inst : processor.PoolCpiRuntimeV1 R)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : checkpointTrace inst pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    ∃ calls ws, out = calls.map Entry.pool ++ ws ∧ SplSafeCallLog pool token system calls ∧ WritesOnly ws := by
  unfold checkpointTrace at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift, Result.ok.injEq]
    subst_vars
    unfold create_checkpoint_account_if_needed_v1Trace at *
    obtain ⟨calls, source, logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    simp only [List.nil_append] at logEq
    obtain ⟨ws, hWsEq, hWO⟩ := checkpointWrites_split _ _ _ _ _ _ _ (by assumption)
    exact ⟨calls, ws, by rw [hWsEq, logEq],
      splSafe_create_checkpoint_account_if_needed inst _ _ _ _ _ _ source .nil, hWO⟩

private theorem depositTrace_spl_split {pool token system : solana_pubkey.Pubkey}
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (r s : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (hTokId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : depositTrace solana pool accounts data rent r [] = .ok ((.Ok (), s), out)) :
    ∃ (pre post : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
      (ws : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (r1 r2 : processor.SolanaPoolCpiRuntimeV1)
      (start : Usize) (plan : pair_forest.DepositTransferPlanV1),
      out = pre.map Entry.pool ++ post.map Entry.pool ++ ws ∧
      SplSafeCallLog pool token system pre ∧
      pair_forest.settle_deposit_transfer_v1 (logged solana) pool (r1, []) accounts start plan =
        .ok (.Ok (), (r2, post)) ∧
      SplExactDepositPlan pool token system plan ∧
      WritesOnly ws := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp_all only [Aeneas.Std.lift, Result.ok.injEq]
    subst_vars
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre, prepare, preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post, settle, postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
    have hPreSafe : SplSafeCallLog pool token system pre :=
      splSafe_prepare_deposit_writable_page solana _ _ _ _ _ _ _ _ _ _ prepare .nil
    simp only [Prod.mk.injEq] at *
    repeat' casesm _ ∧ _
    subst_vars
    obtain ⟨ws, hWsEq, hWO⟩ := depositWrites_split _ _ _ _ _ _ _ (by assumption)
    have hPlanPair : ∃ (r1 r2 : processor.SolanaPoolCpiRuntimeV1) (st0 : Usize)
        (p1 p0 : pair_forest.DepositTransferPlanV1) (upd : Option U64)
        (inp : pair_forest.DepositInputsV1) (cnt0 : Usize) (isN : Bool),
        pair_forest.settle_deposit_transfer_v1 (logged solana) pool (r1, []) accounts st0 p1 = .ok (.Ok (), (r2, post)) ∧
        pair_forest.adjust_deposit_transfer_plan_v1 p0 upd = .ok (.Ok p1) ∧
        pair_forest.plan_deposit_transfer_v1 pool accounts inp st0 cnt0 isN rent = .ok (.Ok p0) :=
      ⟨_, _, _, _, _, _, _, _, _, settle, by assumption, by assumption⟩
    obtain ⟨r1, r2, st0, p1, p0, upd, inp, cnt0, isN, hSetP1, hAdj, hP0⟩ := hPlanPair
    have hPlanExact := adjust_deposit_plan_exact (pool := pool) (token := token) (system := system) p0 p1 upd
      (deposit_plan_exact (pool := pool) (token := token) (system := system) hTokId pool accounts inp st0 cnt0 isN rent p0 hP0) hAdj
    refine ⟨pre, post, ws, r1, r2, st0, p1, ?_, hPreSafe, hSetP1, hPlanExact, hWO⟩
    simpa only [List.nil_append] using hWsEq

/-- **Non-terminal SPL vault preservation (repaired after AUDIT-SPL and AUDIT-SPL-2)**:
every committed root outside `ASQ8` terminal dispatch (non-Pool roots, `AS8I`, `AS8C`, `AS8D`)
preserves `SplVaultShape pool token system sv` (including `SafeAuthorityOwner` on `sv.authority`)
and never decreases `splVaultAmount`, discharging SPL-R2(c)'s empty-data precondition from
`AS8I`'s `plan_vault_initialization` check and adopted 11/13 Dec rows (`UnseededWritableRow`,
`CopyOwnerAndAccountFrame`, `DataIsEmptyLink`, `TransferPreservesRow`). -/
theorem spl_nonterminal_preserves
    {sp : TerminalSpec} {pool token system : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cells ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    {e : Execution21}
    (hNonPool : NonPoolSplTokenCustodyRow pool token system e)
    (hNonSig : RootPdaNonSignerRow pool token system e)
    (hRoot : RootClassE2ENoG3 sp pool cells lamports rows.createExecute rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (hn : ¬ terminalRoot pool e)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv) :
    NonDebitingSplTransition pool token system sv e.pre e.post := by
  have hSysNeTok : system ≠ token := rows.builders.2.2.2.2.2.2.2 system token rows.systemId rows.tokenId
  cases hRoot with
  | nonPoolRoot ix infos sg b a ok body hNe hAll _ _ _ hGate =>
    have hNo : NoPool44 pool (.call ix infos sg b a ok body) :=
      ⟨hNe, nested_pool_call_aborts pool body hAll.2 (nestedPoolGateS_orig pool body hGate)⟩
    exact hNonPool hNo sv hValid
  | poolRoot env _ hSucc hEp _ =>
    cases hEp with
    | mk ix infos sg b a ok body hEq hProg hProc hFaith hRow hOwner hEntryData _ =>
      intro hShape
      obtain ⟨log, hLog⟩ := processAt7_success_loggedS (sp := sp) env pool infos ix.data.slice hProc
      have hEnd : e.post = fold32 rows.unsigned rows.signed rows.verifier rows.writePost
          rows.lamportPost e.pre log := hFaith hSucc log hLog
      have hInBAll : WriteLogInBounds32 rows.unsigned rows.signed rows.verifier rows.writePost
          rows.lamportPost e.pre log :=
        writeLogInBounds32_of_own_rowS (sp := sp) env pool infos ix.data.slice
          rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost e.pre log hLog
          (hRow log hLog)
      have hEntryOwner : Primitive3.EntryOwner infos e := by
        intro i acc hi; exact (hOwner i acc hi).symm
      have hRootNS : ∀ acc ∈ infos.val, acc.key = sv.authority → acc.is_signer = false := by
        rw [hEq] at hNonSig
        exact hNonSig sv hValid
      cases processTraceAt7_casesS (sp := sp) env pool infos ix.data.slice log hLog with
      | init rent log30 _ hInit hMap _ =>
        obtain ⟨preCalls, vcalls, ws, hSplit, hPreSafe, hWO, hVaultBranch⟩ :=
          initializeTrace_spl_split rows.eqRow rows.systemId rows.tokenId infos ix.data.slice rent () () log30 hInit
        rw [hMap, hSplit, List.map_append] at hInBAll
        have hInBWs := (writeLogInBounds32_append _ _ _ _ _ _ _ _).mp hInBAll |>.2
        rw [fold32_map_liftEntry30] at hInBWs
        have hExcl : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws → acc.key ≠ sv.vaultKey :=
          fun acc lo hi bytes ans hM =>
            Write6.every_write_ne_vault rows.eqRow solana pool system token sv.vaultKey infos
              .initialize log30 rows.systemId (.initialize ix.data.slice rent () () log30 hInit) e
              hEntryOwner hShape.1 rows.hPoolNeTok hSysNeTok acc lo hi bytes ans
              (hSplit ▸ List.mem_append_right _ hM)
        have hSrc : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws →
            lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
            ans = .Ok () ∧ account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()) := by
          intro acc lo hi bytes ans hM
          obtain ⟨_, _, _, _, _, _, hChk, hAns, hOk⟩ :=
            Write6.every_write_source rows.eqRow solana pool system infos .initialize log30
              rows.systemId (.initialize ix.data.slice rent () () log30 hInit)
              acc lo hi bytes ans (hSplit ▸ List.mem_append_right _ hM)
          exact ⟨hChk.1, hChk.2.1, hAns, hOk⟩
        rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
        have hCallsStep : NonDebitingSplTransition pool token system sv e.pre
            (fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre
              (preCalls.map Entry.pool ++ vcalls.map Entry.pool)) := by
          rw [fold_append]
          have hPreStep := fold_splSafeCallLog_nonDebiting (v := rows.verifier) (w := rows.writePost)
            rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
            sv hValid preCalls hPreSafe e.pre
          rcases hVaultBranch with rfl | ⟨vaultAcc, hV10, hPreExcl, hVLog, hVEmpty⟩
          · simpa only [List.map_nil, fold, List.foldl] using hPreStep
          · have hEmptyBytes : (cells vaultAcc.data).val = [] :=
              hDataEmpty infos 10#usize vaultAcc hV10 hVEmpty
            have hPreVaultData : (e.pre vaultAcc.key).copied_data.deref = cells vaultAcc.data :=
              (hEntryData 10#usize vaultAcc hV10).symm
            have hPreLen0 : (e.pre vaultAcc.key).copied_data.deref.val.length = 0 := by
              rw [hPreVaultData, hEmptyBytes]; rfl
            have hUntouched :
                fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre (preCalls.map Entry.pool) vaultAcc.key =
                e.pre vaultAcc.key :=
              fold_slotCreationExcludesKey_untouched rows.unsignedFrame rows.signedFrame hCopyOA
                hUnseeded rows.transferMeta hPreExcl e.pre
            have hMidLen0 :
                ((fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre (preCalls.map Entry.pool)) vaultAcc.key).copied_data.deref.val.length = 0 := by
              rw [hUntouched]; exact hPreLen0
            have hVStep : NonDebitingSplTransition pool token system sv
                (fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre (preCalls.map Entry.pool))
                (fold rows.unsigned rows.signed rows.verifier rows.writePost
                  (fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre (preCalls.map Entry.pool))
                  (vcalls.map Entry.pool)) := by
              intro hMidShape
              have hPres := fold_splInitVaultCallLog_preserves rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
                sv hValid vcalls hVLog _ (fun _ => hMidLen0) (hTransferPres _ (vcalls.map Entry.pool)) hMidShape
              exact nonDebitingSpl_of_same_owner_data hPres.1 hPres.2.1 (fun _ => hPres.2.2) hMidShape
            exact nonDebitingSpl_trans hPreStep hVStep
        exact nonDebitingSpl_trans hCallsStep
          (fold_writesOnly_preserves_spl rows.writeFrame rows.writeBoundary ws hWO hExcl hSrc _ hInBWs)
          hShape
      | checkpoint rent log30 _ hChk hMap _ =>
        obtain ⟨calls, ws, hSplit, hSafe, hWO⟩ :=
          checkpointTrace_spl_split (pool := pool) (token := token) (system := system)
            solana infos ix.data.slice rent () () log30 hChk
        rw [hMap, hSplit, List.map_append] at hInBAll
        have hInBWs := (writeLogInBounds32_append _ _ _ _ _ _ _ _).mp hInBAll |>.2
        rw [fold32_map_liftEntry30] at hInBWs
        have hExcl : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws → acc.key ≠ sv.vaultKey :=
          fun acc lo hi bytes ans hM =>
            Write6.every_write_ne_vault rows.eqRow solana pool system token sv.vaultKey infos
              .checkpoint log30 rows.systemId (.checkpoint ix.data.slice rent () () log30 hChk) e
              hEntryOwner hShape.1 rows.hPoolNeTok hSysNeTok acc lo hi bytes ans
              (hSplit ▸ List.mem_append_right _ hM)
        have hSrc : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws →
            lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
            ans = .Ok () ∧ account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()) := by
          intro acc lo hi bytes ans hM
          obtain ⟨_, _, _, _, _, _, hC, hAns, hOk⟩ :=
            Write6.every_write_source rows.eqRow solana pool system infos .checkpoint log30
              rows.systemId (.checkpoint ix.data.slice rent () () log30 hChk)
              acc lo hi bytes ans (hSplit ▸ List.mem_append_right _ hM)
          exact ⟨hC.1, hC.2.1, hAns, hOk⟩
        rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
        exact nonDebitingSpl_trans
          (fold_splSafeCallLog_nonDebiting rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
            sv hValid calls hSafe e.pre)
          (fold_writesOnly_preserves_spl rows.writeFrame rows.writeBoundary ws hWO hExcl hSrc _ hInBWs)
          hShape
      | deposit rent log30 _ hDep hMap _ =>
        obtain ⟨pre, post, ws, r1, r2, start, plan, hSplit, hPreSafe, hSettle, hExact, hWO⟩ :=
          depositTrace_spl_split (pool := pool) (token := token) (system := system)
            infos ix.data.slice rent () () log30 rows.tokenId hDep
        rw [hMap, hSplit, List.map_append] at hInBAll
        have hInBWs := (writeLogInBounds32_append _ _ _ _ _ _ _ _).mp hInBAll |>.2
        rw [fold32_map_liftEntry30] at hInBWs
        have hExcl : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws → acc.key ≠ sv.vaultKey :=
          fun acc lo hi bytes ans hM =>
            Write6.every_write_ne_vault rows.eqRow solana pool system token sv.vaultKey infos
              .deposit log30 rows.systemId (.deposit ix.data.slice rent () () log30 hDep) e
              hEntryOwner hShape.1 rows.hPoolNeTok hSysNeTok acc lo hi bytes ans
              (hSplit ▸ List.mem_append_right _ hM)
        have hSrc : ∀ acc lo hi bytes ans, Entry.WRITE acc lo hi bytes ans ∈ ws →
            lo.val ≤ hi.val ∧ hi.val - lo.val = bytes.val.length ∧
            ans = .Ok () ∧ account_write.write_account_data_v1 acc lo hi bytes = .ok (.Ok ()) := by
          intro acc lo hi bytes ans hM
          obtain ⟨_, _, _, _, _, _, hC, hAns, hOk⟩ :=
            Write6.every_write_source rows.eqRow solana pool system infos .deposit log30
              rows.systemId (.deposit ix.data.slice rent () () log30 hDep)
              acc lo hi bytes ans (hSplit ▸ List.mem_append_right _ hM)
          exact ⟨hC.1, hC.2.1, hAns, hOk⟩
        rw [hEnd, hMap, fold32_map_liftEntry30, hSplit, fold_append]
        have hPreAndPost : NonDebitingSplTransition pool token system sv e.pre
            (fold rows.unsigned rows.signed rows.verifier rows.writePost e.pre
              (pre.map Entry.pool ++ post.map Entry.pool)) := by
          rw [fold_append]
          exact nonDebitingSpl_trans
            (fold_splSafeCallLog_nonDebiting rows.systemId rows.tokenId rows.hPoolNeTok rows.builders hTokOwner hSplCpi
              sv hValid pre hPreSafe e.pre)
            (deposit_settlement_preserves_spl rows.systemId rows.tokenId rows.hPoolNeTok rows.builders rows.clone
              hTokOwner hSplCpi sv hValid pool r1 r2 infos start plan post hSettle hExact hRootNS _)
        exact nonDebitingSpl_trans hPreAndPost
          (fold_writesOnly_preserves_spl rows.writeFrame rows.writeBoundary ws hWO hExcl hSrc _ hInBWs)
          hShape
      | terminal clock rent _ _ _ hTerm =>
        unfold processTerminalV at hTerm
        obtain ⟨⟨ans, rt, host⟩, hW, hTerm⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hTerm
        have hr : ans = .Ok () := congrArg Prod.fst (Result.ok_injective hTerm)
        subst hr; cases rt; cases host
        exact False.elim (hn (by rw [hEq]; exact ⟨hProg, magic_of_terminal hW⟩))

/-- Any strict SPL token debit on an initially well-shaped SPL vault forces terminal (`ASQ8`) dispatch. -/
theorem spl_debit_forces_terminal
    {sp : TerminalSpec} {pool token system : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lamports : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token system cells lamports)
    (hUnseeded : AspisE2E.PortH.L5.UnseededWritableRow)
    (hCopyOA : AspisE2E.Adopted20261213.CopyOwnerAndAccountFrame rows.signed)
    (hDataEmpty : ∀ ac, AspisE2E.Adopted20261213.DataIsEmptyLink cells ac)
    (hTransferPres : ∀ st (log : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      AspisE2E.PortH.L5.TransferPreservesRow system rows.unsigned rows.signed rows.verifier rows.writePost st log)
    (hTokOwner : TokenCpiOwnerWriteRow pool token system rows.unsigned rows.signed)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system rows.unsigned rows.signed)
    {e : Execution21}
    (hNonPool : NonPoolSplTokenCustodyRow pool token system e)
    (hNonSig : RootPdaNonSignerRow pool token system e)
    (hRoot : RootClassE2ENoG3 sp pool cells lamports rows.createExecute rows.unsigned rows.signed
      rows.verifier rows.writePost rows.lamportPost e)
    (sv : SplVaultSpec) (hValid : SplVaultSpecValid pool token system sv)
    (hShape : SplVaultShape pool token system sv e.pre)
    (hDebit : splVaultAmount (e.post sv.vaultKey) < splVaultAmount (e.pre sv.vaultKey)) :
    terminalRoot pool e := by
  by_contra hn
  exact Nat.not_lt_of_le
    (spl_nonterminal_preserves rows hUnseeded hCopyOA hDataEmpty hTransferPres hTokOwner hSplCpi
      hNonPool hNonSig hRoot hn sv hValid hShape).2 hDebit

/-! ## 2. SPL Plan Extraction & Single-Step Settlement Lemmas -/

private theorem try_branch_ok_eq_spl {α ε : Type} {r : core.result.Result α ε} {v : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    r = .Ok v := by
  cases r with
  | Ok a =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective h)
    rfl
  | Err _ =>
    unfold core.result.Result.Insts.CoreOpsTry.branch at h
    cases Result.ok_injective h

private theorem metaKey1_of_index_usize {ix : solana_instruction.Instruction} {n : Usize}
    {m : solana_instruction.account_meta.AccountMeta}
    (h : Slice.index_usize ix.accounts.slice n = .ok m) :
    metaKey1 ix n.val = some m.pubkey := by
  unfold metaKey1
  unfold Slice.index_usize at h
  have hGet : ix.accounts.slice[n]? = ix.accounts.slice.val[n.val]? := rfl
  rw [hGet] at h
  cases hL : ix.accounts.slice.val[n.val]? with
  | none => simp [hL] at h
  | some m' =>
    simp only [hL] at h
    have hm := Result.ok_injective h
    subst hm
    simp

private theorem exact_withdrawal_infos_keys
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (tokens : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back : _)
    (v d : solana_account_info.AccountInfo)
    (hInfos : vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos, back))
    (hv : Slice.index_usize tokens 1#usize = .ok v)
    (hd : Slice.index_usize tokens 2#usize = .ok d) :
    ∃ a0 a2,
      Slice.index_usize (Array.to_slice infos) 0#usize = .ok a0 ∧ a0.key = v.key ∧
      Slice.index_usize (Array.to_slice infos) 2#usize = .ok a2 ∧ a2.key = d.key := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at hInfos
  obtain ⟨⟨resI, backI⟩, hfI, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hInfos
  dsimp only [Aeneas.Std.uncurry] at hI
  cases resI with
  | Err _ => simp at hI
  | Ok fiveI =>
    obtain ⟨mI, vI, dI, aI, tI, hmI, hvI, hdI, haI, htI, _, _⟩ :=
      withdrawal_five_values eqRow tokens fiveI backI hfI
    subst fiveI
    have hvSame : vI = v := Result.ok_injective (hvI.symm.trans hv); subst vI
    have hdSame : dI = d := Result.ok_injective (hdI.symm.trans hd); subst dI
    obtain ⟨iV, hiV, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    have hiVEq : iV = v := Result.ok_injective (hiV.symm.trans hv); subst iV
    obtain ⟨⟨cV, bV⟩, hcV, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨iM, hiM, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨⟨cM, bM⟩, hcM, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨iD, hiD, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    have hiDEq : iD = d := Result.ok_injective (hiD.symm.trans hd); subst iD
    obtain ⟨⟨cD, bD⟩, hcD, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨iA, hiA, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨⟨cA, bA⟩, hcA, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨iT, hiT, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    obtain ⟨⟨cT, bT⟩, hcT, hI⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hI
    have hEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective hI))
    subst hEq
    have hvC : cV = v := clone v cV bV hcV
    have hdC : cD = d := clone d cD bD hcD
    refine ⟨cV, cD, ?_, by rw [hvC], ?_, by rw [hdC]⟩
    · simp [Array.to_slice, Array.from_val, Slice.index_usize, Slice.from_val]
    · simp [Array.to_slice, Array.from_val, Slice.index_usize, Slice.from_val]

/-- Exact instruction metadata for a checked SPL `TransferChecked` instruction built by
`vault.withdrawal_plan_from_checked_values_v1`: only `p.vault` and `p.destination` are
writable in `p.instruction`, `p.instruction.program_id = token`, `head? = some 12#u8`, and
`metaKey1 p.instruction 0 = some p.vault`. -/
theorem checked_plan_instruction_meta
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (vaultBefore destBefore : U64) (decimals authorityBump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount vaultBefore destBefore decimals authorityBump = .ok (.Ok p)) :
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok p.instruction.program_id ∧
    p.instruction.data.slice.val.head? = some 12#u8 ∧
    metaKey1 p.instruction 0 = some p.vault ∧
    (∀ k, instructionWritable p.instruction k → k = p.vault ∨ k = p.destination) := by
  have hTC := checked_instruction8 metas mint vaultKey destination authority amount vaultBefore
    destBefore decimals authorityBump p h
  have hFields : p.vault = vaultKey ∧ p.destination = destination := by
    obtain ⟨_, _, _, hv, hd, _, _, _, _, _, _, _⟩ :=
      checked_plan_values mint vaultKey destination authority amount vaultBefore destBefore decimals authorityBump p h
    exact ⟨hv, hd⟩
  have hMeta0 : metaKey1 p.instruction 0 = some p.vault := by
    obtain ⟨_, _, _, sm, _, hsm, _, hsmk, _⟩ := hTC
    have hM := metaKey1_of_index_usize hsm
    simpa [hsmk, hFields.1] using hM
  have hWr : ∀ k, instructionWritable p.instruction k → k = p.vault ∨ k = p.destination := by
    intro k hk
    unfold vault.withdrawal_plan_from_checked_values_v1 at h
    obtain ⟨r, _, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok base =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, metas.1, metas.2, Aeneas.Std.lift, bind_ok] at h
      split at h <;> accepted_steps h
      all_goals try (split at h <;> accepted_steps h)
      all_goals
        have he := core.result.Result.Ok.inj (Result.ok_injective h)
        cases he
        obtain ⟨m, hmMem, hmKey, hmWr⟩ := hk
        have hMemList : m ∈ [
            { pubkey := vaultKey, is_signer := false, is_writable := true : solana_instruction.account_meta.AccountMeta },
            { pubkey := mint, is_signer := false, is_writable := false },
            { pubkey := destination, is_signer := false, is_writable := true },
            { pubkey := authority, is_signer := true, is_writable := false }] := by
          simpa [alloc.slice.Slice.into_vec, Array.to_slice, Array.make, Slice.val,
            alloc.vec.Vec.slice, Slice.from, Data.ListN.ListN.from_to_inverse] using hmMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMemList
        rcases hMemList with rfl | rfl | rfl | rfl
        · left; exact hmKey.symm
        · cases hmWr
        · right; exact hmKey.symm
        · cases hmWr
  exact ⟨hTC.1, hTC.2.1, hMeta0, hWr⟩

private theorem array5_index_usize {α : Type} (a0 a1 a2 a3 a4 : α) :
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 0#usize = .ok a0 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 1#usize = .ok a1 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 2#usize = .ok a2 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 3#usize = .ok a3 ∧
    (Array.make 5#usize [a0, a1, a2, a3, a4]).index_usize 4#usize = .ok a4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Array.index_usize, Array.make]

/-- Full specification of `vault.plan_legacy_withdrawal_transfer_from_identity_v1`. -/
theorem spl_identity_withdrawal_full_spec
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    {cells : PoolCellBytes}
    (hBorrow : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (program masterKey destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (tokens : Slice solana_account_info.AccountInfo) (units : U32)
    (hints : Option vault.VaultBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterKey identity
      tokens destination units hints = .ok (.Ok p)) :
    ∃ (va da : solana_account_info.AccountInfo) (unit : U64)
      (vp dp : vault.LegacyTokenAccountV1),
      Slice.index_usize tokens 1#usize = .ok va ∧
      Slice.index_usize tokens 2#usize = .ok da ∧
      p.vault = va.key ∧ p.destination = da.key ∧
      p.destination = destination ∧
      va.key ≠ da.key ∧
      0 < units.val ∧
      vault.value_unit_from_decimals p.decimals = .ok (.Ok unit) ∧
      p.amount.val = units.val * unit.val ∧
      p.vault_after.val + p.amount.val = p.vault_before.val ∧
      p.destination_after.val = p.destination_before.val + p.amount.val ∧
      vault.parse_legacy_token_account_v1 (cells va.data) = .ok (.Ok vp) ∧
      vp.amount = p.vault_before ∧
      vault.parse_legacy_token_account_v1 (cells da.data) = .ok (.Ok dp) ∧
      dp.amount = p.destination_before ∧
      dp.mint = p.mint ∧ dp.is_native = false ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok p.instruction.program_id ∧
      p.instruction.data.slice.val.head? = some 12#u8 ∧
      metaKey1 p.instruction 0 = some p.vault ∧
      (∀ k, instructionWritable p.instruction k → k = p.vault ∨ k = p.destination) := by
  obtain ⟨hNe0, hDestEq, mk, vk, ak, em, ea, bump, dec, vState, dState, vb, db,
    hEmArr, hMkEm, hVmEm, hDmEm, _, _, hVParseB, hDParseB, hChk, unit0, hUnit0, hAmt0⟩ :=
    identity_plan_calls eqRow program masterKey destination identity tokens units hints p h
  obtain ⟨va, da, hVIdx, hDIdx, hNe, hVDom, hDDom, hTC⟩ :=
    identity_domain8 eqRow metas program masterKey destination identity tokens units hints p h
  obtain ⟨unit, hUnit, hPM, hPV, hPD, hPA, hAmt, hVB, hDB, hSub, hAdd, hDec⟩ :=
    checked_plan_values mk vk destination ak units vState.amount dState.amount dec bump p hChk
  have hMeta := checked_plan_instruction_meta metas mk vk destination ak units vState.amount dState.amount dec bump p hChk
  have hVKeyEq : p.vault = va.key := by
    obtain ⟨_, _, _, sm, _, hsm, _, hsmk, _⟩ := hTC
    have hM0 : metaKey1 p.instruction 0 = some va.key := by
      simpa [hsmk] using metaKey1_of_index_usize hsm
    exact Option.some.inj (hMeta.2.2.1.symm.trans hM0)
  have hDKeyEq : p.destination = da.key := by
    obtain ⟨_, _, _, _, dm, _, hdm, _, hdmk⟩ := hTC
    have hTC2 := checked_instruction8 metas mk vk destination ak units vState.amount dState.amount dec bump p hChk
    obtain ⟨_, _, _, _, dm2, _, hdm2, _, hdmk2⟩ := hTC2
    have hSame : dm = dm2 := Result.ok_injective (hdm.symm.trans hdm2)
    rw [hDestEq, ← hdmk2, ← hSame, hdmk]
  obtain ⟨gv, rv, bv, vp, hBv, hDv, hPv, _, _⟩ := hVDom
  obtain ⟨gd, rd, bd, dp, hBd, hDd, hPd, hDNat, _⟩ := hDDom
  have hVCell : bv = cells va.data := hBorrow va gv rv bv hBv hDv
  have hDCell : bd = cells da.data := hBorrow da gd rd bd hBd hDd
  have hAmounts : vp.amount = p.vault_before ∧ dp.amount = p.destination_before ∧ dp.mint = p.mint := by
    unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
    obtain ⟨⟨res, back⟩, hf, h⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases res with
    | Err _ => simp at h
    | Ok five =>
      obtain ⟨m0, v0, d0, a0, t0, hm0, hv0, hd0, ha0, ht0, _, _⟩ := withdrawal_five_values eqRow tokens five back hf
      subst five
      have hv0Eq : v0 = va := Result.ok_injective (hv0.symm.trans hVIdx); subst v0
      have hd0Eq : d0 = da := Result.ok_injective (hd0.symm.trans hDIdx); subst d0
      obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := array5_index_usize m0 va da a0 t0
      dsimp only at h
      rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hi4, bind_ok] at h
      accepted_steps h
      all_goals
        have hB1 : ∃ (g1 : _) (r1 : _) (s1 : _)
            (rv1 : core.result.Result vault.LegacyTokenAccountV1 solana_program_error.ProgramError)
            (vp1 : vault.LegacyTokenAccountV1),
            solana_account_info.AccountInfo.try_borrow_data va = .ok (.Ok g1, r1) ∧
            core.cell.Ref.Insts.CoreOpsDerefDeref.deref g1 = .ok s1 ∧
            vault.parse_legacy_token_account_v1 s1 = .ok rv1 ∧
            core.result.Result.Insts.CoreOpsTry.branch rv1 = .ok (.Continue vp1) ∧
            ∃ (g2 : _) (r2 : _) (s2 : _)
            (rv2 : core.result.Result vault.LegacyTokenAccountV1 solana_program_error.ProgramError)
            (dp1 : vault.LegacyTokenAccountV1),
            solana_account_info.AccountInfo.try_borrow_data da = .ok (.Ok g2, r2) ∧
            core.cell.Ref.Insts.CoreOpsDerefDeref.deref g2 = .ok s2 ∧
            vault.parse_legacy_token_account_v1 s2 = .ok rv2 ∧
            core.result.Result.Insts.CoreOpsTry.branch rv2 = .ok (.Continue dp1) ∧
            ∃ (dec1 : _) (bump1 : _) (em1 : solana_pubkey.Pubkey) (bDm : Bool),
              vault.withdrawal_plan_from_checked_values_v1 m0.key va.key da.key a0.key units vp1.amount dp1.amount dec1 bump1 = .ok (.Ok p) ∧
              solana_pubkey.Pubkey.new_from_array identity.asset_mint = .ok em1 ∧
              core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey dp1.mint em1 = .ok bDm ∧
              ¬ bDm = true :=
          ⟨_, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
            _, _, _, _, _, by assumption, by assumption, by assumption, by assumption,
            _, _, _, _, by assumption, by assumption, by assumption, by assumption⟩
        obtain ⟨g1, r1, s1, rv1, vp1, hBg1, hDg1, hPg1, hBr1, g2, r2, s2, rv2, dp1, hBg2, hDg2, hPg2, hBr2, dec1, bump1, em1, bDm, hChk1, hEm1, hDmNe, hDmNotT⟩ := hB1
        have hVSlice : s1 = cells va.data := hBorrow va g1 r1 s1 hBg1 hDg1
        have hDSlice : s2 = cells da.data := hBorrow da g2 r2 s2 hBg2 hDg2
        rw [try_branch_ok_eq_spl hBr1, hVSlice, ← hVCell] at hPg1
        rw [try_branch_ok_eq_spl hBr2, hDSlice, ← hDCell] at hPg2
        have hVpEq : vp1 = vp := core.result.Result.Ok.inj (Result.ok_injective (hPg1.symm.trans hPv))
        have hDpEq : dp1 = dp := core.result.Result.Ok.inj (Result.ok_injective (hPg2.symm.trans hPd))
        subst vp1; subst dp1
        obtain ⟨_, _, _, _, _, _, _, hVB', hDB', _, _, _⟩ :=
          checked_plan_values m0.key va.key da.key a0.key units vp.amount dp.amount dec1 bump1 p hChk1
        have hEmEq : em1 = em := Result.ok_injective (hEm1.symm.trans hEmArr)
        have hDmNeF : core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey dp.mint em = .ok false := by
          rw [← hEmEq, ← Bool.eq_false_iff.mpr hDmNotT]; exact hDmNe
        have hDM' : dp.mint = em := key_eq_of_ne_false eqRow dp.mint em hDmNeF
        exact ⟨hVB'.symm, hDB'.symm, by rw [hPM, hMkEm]; exact hDM'⟩
  have hPos : 0 < units.val := by
    by_contra hz
    exact hNe0 (UScalar.eq_of_val_eq (show units.val = (0#u32).val by change units.val = 0; omega))
  refine ⟨va, da, unit, vp, dp, hVIdx, hDIdx, hVKeyEq, hDKeyEq, hDestEq, hNe, hPos,
    by rw [hDec]; exact hUnit, hAmt, by rw [hVB]; exact hSub, by rw [hDB]; exact hAdd,
    by rw [← hVCell]; exact hPv, hAmounts.1, by rw [← hDCell]; exact hPd, hAmounts.2.1,
    hAmounts.2.2, hDNat, hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2⟩

/-- Unpack `pair_forest.plan_terminal_fee_v1` on the SPL branch (`is_native = false`),
using `spl_identity_withdrawal_full_spec`. -/
theorem spl_fee_plan_full_spec
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    {cells : PoolCellBytes}
    (hBorrow : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal : Bool) (rent : solana_rent.Rent)
    (fp : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 program accounts masterAcc master request start hints
      withdrawal false rent = .ok (.Ok (.Spl fp))) :
    ∃ (feeAmt : U32) (payoutBytes : Array U8 32#usize) (payoutKey : solana_pubkey.Pubkey)
      (idxs : Array Usize 5#usize) (i1 i2 : Usize)
      (va pa : solana_account_info.AccountInfo) (unit : U64)
      (vp dp : vault.LegacyTokenAccountV1),
      pair_forest.terminal_fee_v1 request = .ok (feeAmt, payoutBytes) ∧
      pair_forest.terminal_fee_account_indices_v1 start withdrawal = .ok idxs ∧
      Aeneas.Std.Array.index_usize idxs 1#usize = .ok i1 ∧
      Aeneas.Std.Array.index_usize idxs 2#usize = .ok i2 ∧
      Slice.index_usize accounts i1 = .ok va ∧
      Slice.index_usize accounts i2 = .ok pa ∧
      fp.vault = va.key ∧ fp.destination = pa.key ∧
      solana_pubkey.Pubkey.new_from_array payoutBytes = .ok fp.destination ∧
      va.key ≠ pa.key ∧
      0 < feeAmt.val ∧
      vault.value_unit_from_decimals fp.decimals = .ok (.Ok unit) ∧
      fp.amount.val = feeAmt.val * unit.val ∧
      fp.vault_after.val + fp.amount.val = fp.vault_before.val ∧
      fp.destination_after.val = fp.destination_before.val + fp.amount.val ∧
      vault.parse_legacy_token_account_v1 (cells va.data) = .ok (.Ok vp) ∧
      vp.amount = fp.vault_before ∧
      vault.parse_legacy_token_account_v1 (cells pa.data) = .ok (.Ok dp) ∧
      dp.amount = fp.destination_before ∧
      dp.mint = fp.mint ∧ dp.is_native = false ∧
      vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok fp.instruction.program_id ∧
      fp.instruction.data.slice.val.head? = some 12#u8 ∧
      metaKey1 fp.instruction 0 = some fp.vault ∧
      (∀ k, instructionWritable fp.instruction k → k = fp.vault ∨ k = fp.destination) := by
  unfold pair_forest.plan_terminal_fee_v1 at h
  simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.lift, bind_ok] at h
  accepted_steps h
  all_goals
    have hEq := pair_forest.TerminalWithdrawalPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective h))
    have hId : ∃ (p' : _)
        (rId : core.result.Result vault.LegacyWithdrawalTransferPlanV1 solana_program_error.ProgramError)
        (c0 c1 c2 c3 c4 pk fa vh b1 b2 a1 a2 i1 i2 idxs pb : _),
        p' = fp ∧
        pair_forest.terminal_fee_v1 request = .ok (fa, pb) ∧
        pair_forest.terminal_fee_account_indices_v1 start withdrawal = .ok idxs ∧
        Aeneas.Std.Array.index_usize idxs 1#usize = .ok i1 ∧
        Aeneas.Std.Array.index_usize idxs 2#usize = .ok i2 ∧
        Slice.index_usize accounts i1 = .ok a1 ∧
        Slice.index_usize accounts i2 = .ok a2 ∧
        solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a1 = .ok (c1, b1) ∧
        solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a2 = .ok (c2, b2) ∧
        solana_pubkey.Pubkey.new_from_array pb = .ok pk ∧
        vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterAcc.key master.identity
          (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) pk fa (some vh) = .ok rId ∧
        core.result.Result.Insts.CoreOpsTry.branch rId = .ok (.Continue p') :=
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq,
        by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption, by assumption⟩
    obtain ⟨p', rId, c0, c1, c2, c3, c4, pk, fa, vh, b1, b2, a1, a2, i1, i2, idxs, pb,
      rfl, hTf, hIdxs, hAi1, hAi2, hSa1, hSa2, hCl1, hCl2, hPk, hId, hBrId⟩ := hId
    rw [try_branch_ok_eq_spl hBrId] at hId
    obtain ⟨vc, pc, unit, vp, dp, hVcIdx, hPcIdx, hFpV, hFpD, hDestEq, hNe, hPos,
      hUnit, hAmt, hSub, hAdd, hVParse, hVAmt, hDParse, hDAmt, hDMint, hDNat, hTok, hTag, hM0, hWr⟩ :=
      spl_identity_withdrawal_full_spec eqRow metas hBorrow program masterAcc.key pk master.identity _ fa (some vh) p' hId
    have hSlice1 : Slice.index_usize (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) 1#usize = .ok c1 := by
      simp [Array.to_slice, Array.make_val, Slice.index_usize, Slice.from_val]
    have hSlice2 : Slice.index_usize (Array.to_slice (Array.make 5#usize [c0, c1, c2, c3, c4])) 2#usize = .ok c2 := by
      simp [Array.to_slice, Array.make_val, Slice.index_usize, Slice.from_val]
    have hVcEq : vc = c1 := Result.ok_injective (hVcIdx.symm.trans hSlice1); subst vc
    have hPcEq : pc = c2 := Result.ok_injective (hPcIdx.symm.trans hSlice2); subst pc
    have hClV : c1 = a1 := clone a1 c1 b1 hCl1
    have hClP : c2 = a2 := clone a2 c2 b2 hCl2
    rw [hClV] at hFpV hNe hVParse
    rw [hClP] at hFpD hNe hDParse
    exact ⟨fa, pb, pk, idxs, i1, i2, a1, a2, unit, vp, dp,
      hTf, hIdxs, hAi1, hAi2, hSa1, hSa2,
      hFpV, hFpD, by rw [hDestEq]; exact hPk, hNe, hPos, hUnit, hAmt, hSub, hAdd,
      hVParse, hVAmt, hDParse, hDAmt, hDMint, hDNat, hTok, hTag, hM0, hWr⟩

/-- Single SPL settlement step (`settle_terminal_withdrawal_v1 ... (some (.Spl p))`) lifted through
`SignedCopyTwoCpiReadbackRow32` (SPL-R1), narrowed `SplTokenProgramPoolCpiRow` (SPL-R3), and adopted
`rows.frame`. -/
theorem spl_settle_single_step
    {pool token system : solana_pubkey.Pubkey}
    {execute : SignedCopyTwoSemantics}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (copyTwoFrame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (hSplCpi : SplTokenProgramPoolCpiRow pool token system u s)
    (accounts : Slice solana_account_info.AccountInfo)
    (masterAcc : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (hTokProg : p.instruction.program_id = token)
    (hTag12 : p.instruction.data.slice.val.head? = some 12#u8)
    (hMeta0 : metaKey1 p.instruction 0 = some p.vault)
    (hOnlyWr : ∀ k, instructionWritable p.instruction k → k = p.vault ∨ k = p.destination)
    (st : PhysicalAccountState)
    (rIn rOut : processor.SolanaPoolCpiRuntimeV1)
    (lIn lOut : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hSet : settleTrace32 solana rIn accounts masterAcc start (some (.Spl p)) lIn =
      .ok ((.Ok (), rOut), lOut))
    (hReadback : SignedCopyTwoCpiReadbackRow32 execute u s v w lp st lOut)
    (hExecMatch : ∀ ix infos seeds i1 i2 res,
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
        rIn ix infos seeds i1 i2 = .ok (res, rOut) →
      execute ix infos seeds i1 i2 = .ok res) :
    let stIn := fold32 u s v w lp st lIn
    let stOut := fold32 u s v w lp st lOut
    (∀ sv, SplVaultSpecValid pool token system sv → SplVaultShape pool token system sv stIn →
      SplVaultShape pool token system sv stOut ∧
      (sv.vaultKey ≠ p.vault → splVaultAmount (stIn sv.vaultKey) ≤ splVaultAmount (stOut sv.vaultKey))) ∧
    splVaultAmount (stOut p.vault) = p.vault_after.val ∧
    splVaultAmount (stOut p.destination) = p.destination_after.val ∧
    (∃ dp, vault.parse_legacy_token_account_v1 (stOut p.destination).copied_data.deref = .ok (.Ok dp) ∧
      dp.mint = p.mint) ∧
    (∀ k, k ≠ p.vault → k ≠ p.destination → stOut k = stIn k) := by
  intro stIn stOut
  unfold settleTrace32 at hSet
  obtain ⟨log30, hSet30, hOutEq⟩ := liftTrace30_inv _ lIn lOut _ hSet
  unfold settleTrace at hSet30
  obtain ⟨calls, hSetLogged, hLog30Eq⟩ := collect_inv _ Entry.pool [] log30 _ rOut hSet30
  simp only [List.nil_append] at hLog30Eq
  obtain ⟨_, tokens, infos, back, poolBytes, vaCopy, daCopy, _, hInfos, _, hCallLogged, hDelta⟩ :=
    settle_withdrawal_calls_exact (logged solana) (rIn, []) (rOut, calls) accounts masterAcc start p hSetLogged
  dsimp only [logged] at hCallLogged
  obtain ⟨hCallRaw, hCallsEq⟩ := appendCall_inv rIn rOut [] calls _ _ _ hCallLogged
  simp only [List.nil_append] at hCallsEq
  let stepE : Entry32 processor.SolanaPoolCpiRuntimeV1 :=
    .pool (.invoke_signed_copy_two_v1 rIn rOut p.instruction
      (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize (.Ok (vaCopy, daCopy)))
  have hStepEntry : lOut = lIn ++ [stepE] := by
    rw [hOutEq, hLog30Eq, hCallsEq]; rfl
  have hStOutEq : stOut = s p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) stIn := by
    dsimp only [stOut, stIn]
    rw [hStepEntry, fold32_append]; rfl
  have hExecOk : execute p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p) 0#usize 2#usize =
      .ok (.Ok (vaCopy, daCopy)) := hExecMatch _ _ _ _ _ _ hCallRaw
  have hTailRB : SignedCopyTwoCpiReadbackRow32 execute u s v w lp stIn [stepE] :=
    (signedCopyTwoCpiReadbackRow32_append execute u s v w lp st lIn [stepE] (hStepEntry ▸ hReadback)).2
  have hAt := hTailRB.1 hExecOk
  obtain ⟨vs, ds, hVsP, hDsP, _, hDM, _, hVSAmt, hDSAmt⟩ :=
    exact_delta_values eqRow tokens p vaCopy.copied_data.deref daCopy.copied_data.deref hDelta
  have hDeltaVD : ∃ vD dD,
      Slice.index_usize tokens 1#usize = .ok vD ∧ vD.key = p.vault ∧
      Slice.index_usize tokens 2#usize = .ok dD ∧ dD.key = p.destination := by
    unfold vault.validate_exact_withdrawal_delta_v1 at hDelta
    obtain ⟨⟨resD, backD⟩, hfD, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hDelta
    dsimp only [Aeneas.Std.uncurry] at hD
    cases resD with
    | Err _ => simp at hD
    | Ok fiveD =>
      obtain ⟨mD, vD, dD, aD, tD, hmD, hvD, hdD, haD, htD, _, _⟩ :=
        withdrawal_five_values eqRow tokens fiveD backD hfD
      subst fiveD
      obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := array5_index_usize mD vD dD aD tD
      dsimp only at hD
      rw [hi0, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hi4, bind_ok] at hD
      obtain ⟨b0, _, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
      cases b0 with
      | true =>
        simp only [↓reduceIte] at hD
        obtain ⟨_, _, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
        cases Result.ok_injective hD
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hD
        obtain ⟨b1, hb1, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hD
          obtain ⟨_, _, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
          cases Result.ok_injective hD
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hD
          obtain ⟨b2, hb2, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
          cases b2 with
          | true =>
            simp only [↓reduceIte] at hD
            obtain ⟨_, _, hD⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hD
            cases Result.ok_injective hD
          | false =>
            exact ⟨vD, dD, hvD, key_eq_of_ne_false eqRow vD.key p.vault hb1,
              hdD, key_eq_of_ne_false eqRow dD.key p.destination hb2⟩
  obtain ⟨vD, dD, hvD, hVK, hdD, hDK⟩ := hDeltaVD
  obtain ⟨a0, a2, hI0, hK0, hI2, hK2⟩ :=
    exact_withdrawal_infos_keys eqRow clone tokens infos back vD dD hInfos hvD hdD
  have hPostV : stOut p.vault = vaCopy := by rw [hStOutEq, ← hVK, ← hK0]; exact hAt.1 a0 hI0
  have hPostD : stOut p.destination = daCopy := by rw [hStOutEq, ← hDK, ← hK2]; exact hAt.2 a2 hI2
  have hVFacts := parse_legacy_token_account_facts vaCopy vs hVsP
  have hDFacts := parse_legacy_token_account_facts daCopy ds hDsP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sv hValid hShape
    have hC := hSplCpi.2.2 sv hValid p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
      stIn hTokProg hTag12 hShape
    rw [hStOutEq]
    exact ⟨hC.1, fun hNe => hC.2 (by rw [hMeta0]; intro hEq; exact hNe (Option.some.inj hEq).symm)⟩
  · rw [hPostV, hVFacts.2.2.1, hVSAmt]
  · rw [hPostD, hDFacts.2.2.1, hDSAmt]
  · exact ⟨ds, by rw [hPostD]; exact hDsP, hDM⟩
  · intro k hNeV hNeD
    rw [hStOutEq]
    exact copyTwoFrame p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
      0#usize 2#usize vaCopy daCopy stIn hExecOk k
      (fun hWr => by rcases hOnlyWr k hWr with rfl | rfl <;> contradiction)

#print axioms fold_splSafeCallLog_preserves
#print axioms splSafe_initialize_vault_account_ok
#print axioms splSafe_prepare_terminal_marker
#print axioms deposit_identity_token_tag12
#print axioms spl_nonterminal_preserves
#print axioms spl_debit_forces_terminal
#print axioms checked_plan_instruction_meta
#print axioms spl_identity_withdrawal_full_spec
#print axioms spl_fee_plan_full_spec
#print axioms spl_settle_single_step

end AspisE2E.Spl
