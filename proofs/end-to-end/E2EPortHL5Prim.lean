import E2EPortHL5Seg

/-!
# E2EPortHL5Prim: `prim_shape`, the log shape of one slot creation

`processor.create_or_allocate_pda_copy_owner_and_account_v1` run with the logged Solana runtime extends the log by a segment
`PrimSeg` (`create_account`; `transfer`, `allocate`, `assign`; or `allocate`, `assign`) on the account's key, and the account was
System-owned with `data_is_empty` before (from `fresh_account_creation_amounts_v1`).  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected AspisRefine.Pool.VaultConfig.Handlers12
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

attribute [local instance] Classical.propDecidable

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

syntax "scall" : tactic
syntax "sleaf" : tactic

set_option hygiene false in
macro_rules | `(tactic| scall) => `(tactic| (have hP := shT hB hSys hm (by assumption) hcur; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| scall) => `(tactic| (have hP := shA0 hB hSys hm (by assumption) (by assumption) hcur; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| scall) => `(tactic| (have hP := shA1 hB hSys hm (by assumption) (by assumption) hcur; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| sleaf) => `(tactic|
  (have hh := Result.ok_injective h
   simp only [Prod.mk.injEq] at hh
   obtain ⟨rfl, rfl⟩ := hh
   first | exact (hr : False).elim | exact absurd hr (by assumption)))
set_option hygiene false in
macro_rules | `(tactic| sleaf) => `(tactic| exact ⟨leafCreate hB hSys h (by assumption) (by assumption) hcur hr, hFr _ rfl⟩)
set_option hygiene false in
macro_rules | `(tactic| sleaf) => `(tactic| exact ⟨leafAssign0 hB hSys h (by assumption) hcur hr, hFr _ rfl⟩)
set_option hygiene false in
macro_rules | `(tactic| sleaf) => `(tactic| exact ⟨leafAssign1 hB hSys h (by assumption) hcur hr, hFr _ rfl⟩)

set_option hygiene false in
macro "sstep" : tactic => `(tactic|
  first
  | sleaf
  | (replace h := bindInv h
     obtain ⟨_a, hm, h⟩ := h
     try (have hFr := fresh_facts eqRow hSys hm)
     try scall
     try (rcases branchInv _ _ hm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars)
     try (have hcur := hP trivial; clear hP))
  | (split at h; subst_vars; try (have hcur := hP trivial; clear hP))
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option maxHeartbeats 2000000 in
theorem prim_shape (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (hB : SystemBuilders12)
    {system : solana_pubkey.Pubkey} (hSys : solana_sdk_ids.system_program.id = .ok system)
    {L0 : List (CallRecord RS)} {rt : RS} {payer : solana_account_info.AccountInfo} {po : solana_pubkey.Pubkey}
    {account sysacct : solana_account_info.AccountInfo} {nb : Usize} {owner : solana_pubkey.Pubkey}
    {seeds : Slice (Slice U8)} {r} {st' : LS}
    (h : processor.create_or_allocate_pda_copy_owner_and_account_v1 (logged solana) (rt, L0) payer po account sysacct nb owner seeds
      = .ok (r, st')) :
    resOk r → ED system payer.key account.key (UScalar.cast UScalarTy.U64 nb) owner L0 st' ∧
      (account.owner = system ∧ solana_account_info.AccountInfo.data_is_empty account = .ok true) := by
  intro hr
  have hcur : E0 L0 (rt, L0) := rfl
  unfold processor.create_or_allocate_pda_copy_owner_and_account_v1 at h
  repeat' sstep

end AspisE2E.PortH.L5
