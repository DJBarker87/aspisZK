import AspisTxClass43
import AspisTxPreimage42
import AspisVaultPhysicalWitnessTools6

/-! Round 43, part 4. Satisfiability of the new classes and the threading obligation.

1. `failed_class_witness43`: a failed transaction that pays a fee and advances an optional System-owned
   durable-nonce account is in class `failed`, for any Token-owned vault. `fee_differs43`: when the
   fee lowers the payer's balance, its `rolledBack` state differs from its `before` state.
2. `foreign_class_witness43`: a committed one-root transaction whose root is a call to a program that
   is neither the Pool nor the Token program, with a Token-owned vault, is in class `foreign`.
3. `thread_obligation43`: the necessary condition for threading a committed transaction
   `TxOf42 root1 (Preimage42 root1.pre ..)`, then a failed transaction, then a committed transaction
   `TxOf42 root3 (Preimage42 root3.pre ..)` through `Transactions13`. `Transactions13` equates the
   first transaction's `after` with the failed one's `before` and the failed one's `after`
   (= `rolledBack`) with the third's `before`; under the failed-transaction row, the first root's
   `post` state and the third root's `pre` state therefore agree at every owner, at every balance
   other than the two fee payers', and at every data field other than the two nonce accounts'. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix43
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

def FailedTx43 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)) : ObservedTransaction13 :=
  (⟨[], s, s, s, FeeRollback43 s fp bal nonce, false⟩, [])

theorem failed_class_witness43 (pool token system key fp : solana_pubkey.Pubkey)
    (s : PhysicalAccountState) (bal : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (payerSystem : (s fp).copied_owner = system) (le : bal.val ≤ (s fp).copied_lamports.val)
    (nonceSystem : ∀ nk d, nonce = some (nk, d) → (s nk).copied_owner = system)
    (vaultOwner : (s key).copied_owner = token) :
    TxClass43 pool token key (FailedTx43 s fp bal nonce) [] :=
  TxClass43.failed system rfl rfl (fee_rollback_row43 system [] s s s fp bal nonce payerSystem le nonceSystem)
    ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent vaultOwner

theorem fee_differs43 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (lower : bal.val < (s fp).copied_lamports.val) :
    (FailedTx43 s fp bal nonce).1.rolledBack ≠ (FailedTx43 s fp bal nonce).1.before := by
  intro h
  have := congrArg (fun st => (st fp).copied_lamports.val) h
  simp [FailedTx43, FeeRollback43] at this
  omega

def ForeignTx43 (foreign : solana_pubkey.Pubkey) (s : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[call6 foreign s s (.atom s s)], s, s, s, s, true⟩, [(call6 foreign s s (.atom s s), [])])

theorem foreign_class_witness43 (pool token system foreign key : solana_pubkey.Pubkey)
    (s : PhysicalAccountState) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemDifferent : system ≠ token) (notPool : foreign ≠ pool) (notToken : foreign ≠ token)
    (vaultOwner : (s key).copied_owner = token) :
    TxClass43 pool token key (ForeignTx43 foreign s)
      [scopedReceipts16 token [] (call6 foreign s s (.atom s s))] := by
  refine TxClass43.foreign system rfl rfl ?_ rfl ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
    vaultOwner ?_ ?_ ?_ ?_ ?_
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
    exact fun _ _ _ => ⟨rfl, rfl, trivial⟩
  · intro r hr ix infos sg b a s' body h
    simp [ForeignTx43] at hr
    subst hr
    simp only [call6] at h
    injection h with h1 h2 h3 h4 h5 h6 h7
    subst h1 h7
    exact ⟨fun k _ _ => rfl, vaultOwner⟩

theorem thread_three43 (t1 f t3 : ObservedTransaction13) (b a : PhysicalAccountState)
    (thread : Transactions13 [t1, f, t3] b a) :
    t1.1.before = b ∧ f.1.before = t1.1.after ∧ t3.1.before = f.1.after ∧ t3.1.after = a := by
  obtain ⟨h1, h2, h3, h4⟩ := thread
  exact ⟨h1, h2, h3, h4⟩

/-- The agreement of the first root's post state with the third root's pre state that threading
`Transactions13 [TxOf42 root1 .., f, TxOf42 root3 ..]` forces when `f` is a failed transaction under
the corrected row. -/
theorem thread_obligation43 (system : solana_pubkey.Pubkey) (root1 root3 : Execution21)
    (fp1 fp3 : solana_pubkey.Pubkey) (prior1 prior3 : U64)
    (nonce1 nonce3 : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (f : ObservedTransaction13) (b a : PhysicalAccountState)
    (thread : Transactions13
      [AspisRefine.BorrowFix42.TxOf42 root1 (AspisRefine.BorrowFix42.Preimage42 root1.pre fp1 prior1 nonce1), f,
       AspisRefine.BorrowFix42.TxOf42 root3 (AspisRefine.BorrowFix42.Preimage42 root3.pre fp3 prior3 nonce3)] b a)
    (failed : f.1.committed = false) (row : FailedTransactionRow43 system f.1) :
    ∃ (fpf : solana_pubkey.Pubkey) (nf : Option solana_pubkey.Pubkey),
      (∀ k, (root1.post k).copied_owner = (root3.pre k).copied_owner) ∧
      (∀ k, k ≠ fpf → k ≠ fp3 → (root1.post k).copied_lamports = (root3.pre k).copied_lamports) ∧
      (∀ k, nf ≠ some k → (∀ nk d, nonce3 = some (nk, d) → k ≠ nk) →
        (root1.post k).copied_data = (root3.pre k).copied_data) := by
  obtain ⟨-, h2, h3, -⟩ := thread_three43 _ _ _ _ _ thread
  obtain ⟨fpf, nf, -, -, owners, -, lam, dat⟩ := row
  have after1 : (AspisRefine.BorrowFix42.TxOf42 root1
      (AspisRefine.BorrowFix42.Preimage42 root1.pre fp1 prior1 nonce1)).1.after = root1.post := rfl
  have afterF : f.1.after = f.1.rolledBack := by simp [Transaction21.after, failed]
  rw [after1] at h2
  rw [afterF] at h3
  have h3' : AspisRefine.BorrowFix42.Preimage42 root3.pre fp3 prior3 nonce3 = f.1.rolledBack := h3
  refine ⟨fpf, nf, ?_, ?_, ?_⟩
  · intro k
    have e1 := owners k
    have e2 := congrArg (fun st => (st k).copied_owner) h3'
    have e3 := congrArg (fun st => (st k).copied_owner) h2
    simp only [AspisRefine.BorrowFix42.Preimage42] at e2
    rw [← e3, ← e1]
    exact e2.symm
  · intro k hk1 hk3
    have e1 := lam k hk1
    have e2 := congrArg (fun st => (st k).copied_lamports) h3'
    have e3 := congrArg (fun st => (st k).copied_lamports) h2
    simp only [AspisRefine.BorrowFix42.Preimage42, hk3, ite_false] at e2
    rw [← e3, ← e1]
    exact e2.symm
  · intro k hk1 hk3
    have e1 := dat k hk1
    have e2 := congrArg (fun st => (st k).copied_data) h3'
    have e3 := congrArg (fun st => (st k).copied_data) h2
    simp only [AspisRefine.BorrowFix42.Preimage42] at e2
    have e2' : (root3.pre k).copied_data = (f.1.rolledBack k).copied_data := by
      rcases hn : nonce3 with _ | ⟨nk, d⟩
      · simpa [hn] using e2
      · have : k ≠ nk := hk3 nk d hn
        simpa [hn, this] using e2
    rw [← e3, ← e1]
    exact e2'.symm

#print axioms failed_class_witness43
#print axioms fee_differs43
#print axioms foreign_class_witness43
#print axioms thread_obligation43
end AspisRefine.BorrowFix43
end
