import AspisTxClass51
import AspisThreading43

/-! Round 51, part 3e. The failed and foreign classes of `TxClass51`, instantiated.

`failed_class51`: a failed transaction that pays a fee and advances no nonce (`FeeRollback43`), for any before-state in which the
payer is System-owned, in class `failed` of `TxClass51` (the `failed` class of `TxClass50`, unchanged).
`foreign_class51`: a committed one-root transaction whose root is a call to a program that is neither the Pool nor the Token
program, with a trivial body, in class `foreign` of `TxClass51`; the trace `Raw6` is for the execution relation that admits exactly
that call, and the `ForeignRules44` atom rules hold because the atom changes nothing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

theorem failed_class51 (pool token system key fp : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (s : PhysicalAccountState) (bal : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (payerSystem : (s fp).copied_owner = system) (le : bal.val ≤ (s fp).copied_lamports.val) :
    TxClass51 pool token key initial (FailedTx43 s fp bal none) [] :=
  TxClass51.failed system rfl rfl
    (fee_rollback_row43 system [] s s s fp bal none payerSystem le (by intro nk d h; simp at h))
    ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent

def foreignExec51 (foreign : solana_pubkey.Pubkey) (s : PhysicalAccountState) : Exec6 :=
  fun ix st => if ix = plainIx6 foreign ∧ st = s then some s else none

theorem foreign_class51 (pool token system foreign key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : foreign ≠ pool) (notToken : foreign ≠ token) :
    TxClass51 pool token key initial (ForeignTx43 foreign s)
      [scopedReceipts16 token [] (call6 foreign s s (.atom s s))] := by
  refine TxClass51.foreign system rfl rfl ?_ rfl ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
    ?_ ?_ ?_ (fun _ _ => True) (foreignExec51 foreign s) ?_ ?_
  · exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  · intro e he
    simp [ForeignTx43] at he
    subst he
    exact ⟨rfl, trivial⟩
  · intro r hr
    simp [ForeignTx43] at hr
    subst hr
    exact ⟨plainIx6 foreign, emptyInfos6, [], s, s, true, .atom s s, rfl⟩
  · intro r hr
    simp [ForeignTx43] at hr
    subst hr
    exact ⟨notPool, notToken, trivial⟩
  · intro r hr
    simp [ForeignTx43] at hr
    subst hr
    refine ⟨?_, trivial, rfl, rfl⟩
    simp [Invoke6, foreignExec51, call6]
  · intro r hr ix infos sg b a s' body h
    simp [ForeignTx43] at hr
    subst hr
    simp only [call6] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7
    exact ⟨fun k _ _ => rfl, fun k hk => absurd rfl hk⟩

#print axioms failed_class51
#print axioms foreign_class51
end AspisRefine.BorrowFix51
end
