import AspisClassWitnesses51

/-! Round 55, part 1b. A third-party transaction that changes only lamports, in the class `foreign` of `TxClass51`.

`foreign_class51` (AspisClassWitnesses51.lean) is the class witness for a committed one-root transaction whose root is a call to a program other than the Pool and the Token
program, with an atom that changes nothing. `lamp_class55` is the same witness with the atom `.atom s s'`, where `s'` has, at every key, the owner and the data of `s` and any
lamports: a foreign program (for instance the System program) that credits or debits lamports and nothing else. The two atom rules of `ForeignRules44`
(`rawForeignWrite16`: data of a Token-owned account unchanged by a non-Token program; `OwnerRow44`: no owner change) are then true because the atom changes no owner and no data;
they are not assumed. The execution relation `lampExec55` admits exactly that call from `s` to `s'`. The receipts of the transaction are empty (`lamp_receipts55`):
the foreign call has no Token call below it. No emitted code is mentioned. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix55
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix2 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

/-- `s'` differs from `s` at most in lamports. -/
def LampOnly55 (s s' : PhysicalAccountState) : Prop :=
  ∀ k, (s' k).copied_owner = (s k).copied_owner ∧ (s' k).copied_data = (s k).copied_data

def lampExec55 (foreign : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : Exec6 :=
  fun ix st => if ix = plainIx6 foreign ∧ st = s then some s' else none

def LampTx55 (foreign : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[call6 foreign s s' (.atom s s')], s, s, s', s, true⟩, [(call6 foreign s s' (.atom s s'), [])])

theorem lamp_receipts55 (token foreign : solana_pubkey.Pubkey) (s s' : PhysicalAccountState) (notToken : foreign ≠ token) :
    scopedReceipts16 token [] (call6 foreign s s' (.atom s s')) = [] := by
  simp [scopedReceipts16,call6,plainIx6,notToken]

theorem lamp_class55 (pool token system foreign key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (s s' : PhysicalAccountState)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : foreign ≠ pool) (notToken : foreign ≠ token) (lampOnly : LampOnly55 s s') :
    TxClass51 pool token key initial (LampTx55 foreign s s')
      [scopedReceipts16 token [] (call6 foreign s s' (.atom s s'))] := by
  refine TxClass51.foreign system rfl rfl ?_ rfl ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
    ?_ ?_ ?_ (fun _ _ => True) (lampExec55 foreign s s') ?_ ?_
  · exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  · intro e he
    simp [LampTx55] at he
    subst he
    exact ⟨rfl, trivial⟩
  · intro r hr
    simp [LampTx55] at hr
    subst hr
    exact ⟨plainIx6 foreign, emptyInfos6, [], s, s', true, .atom s s', rfl⟩
  · intro r hr
    simp [LampTx55] at hr
    subst hr
    exact ⟨notPool, notToken, trivial⟩
  · intro r hr
    simp [LampTx55] at hr
    subst hr
    refine ⟨?_, trivial, rfl, rfl⟩
    simp [Invoke6, lampExec55, call6]
  · intro r hr ix infos sg b a s'' body h
    simp [LampTx55] at hr
    subst hr
    simp only [call6] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7
    refine ⟨fun k own _ => (lampOnly k).2, fun k hk => absurd (lampOnly k).1 hk⟩

#print axioms lamp_receipts55
#print axioms lamp_class55
end AspisRefine.BorrowFix55
end
