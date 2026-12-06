import AspisVaultCommittedRoots13

/-! Round 13. Conditional composition over actual transaction endpoints.
EntryOwner (inside Root13) and RuntimeAtomic6 remain named and pending.
Conservation and the deployment observation are out of scope. -/
noncomputable section
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

/-- Raw fee/nonce preprocessing projection of RUNTIME-CUSTODY21's complete
validator trace paragraph (quoted in AspisVaultFreezeGap10). Fees affect
lamports; nonce advance may change System-owned data. This is a runtime
CONTRACT hypothesis, not derived from the successful-root endpoint rows.
It mentions neither custodyConfigurationBytes nor the vault state byte.
Physical validator linkage remains required, including nonce owner checking. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.preprocess13
    (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  solana_sdk_ids.system_program.id = .ok system ∧
  ∀ key, (t.entry key).copied_owner = (t.before key).copied_owner ∧
    ((t.entry key).copied_data = (t.before key).copied_data ∨
      (t.before key).copied_owner = system)
end AspisX2

namespace AspisRefine.Pool.VaultConfig.Sequence13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11 Handlers12 NonPool11

abbrev ObservedTransaction13 := Transaction21 × List ObservedRoot13

def transactionEvents13 (ts : List ObservedTransaction13) : List Step11 :=
  ts.flatMap (fun t => rootEvents13 t.2)

/-- Ordered physical endpoints, including empty transactions and empty runs. -/
def Transactions13 : List ObservedTransaction13 → PhysicalAccountState → PhysicalAccountState → Prop
  | [], before, after => before = after
  | t :: ts, before, after => t.1.before = before ∧ Transactions13 ts t.1.after after

/-- Operational evidence only, expanded explicitly in the round-13 record.
No custody, state-byte or mint-authority preservation field is stored. -/
def CommittedTrace13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  t.1.committed = true ∧
  t.1.instructions = t.2.map Prod.fst ∧
  Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  (∀ r ∈ t.2, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess) ∧
  AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1

def TransactionResult13 (token mint key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial ∧
  custodyConfigurationBytes (t.1.entry key) = custodyConfigurationBytes initial ∧
  custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧
  (stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
    ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e) ∧
  (∀ r ∈ t.2, RootResult13 token mint initial key r)

theorem preprocessing_split13 (system token key : solana_pubkey.Pubkey)
    (t : Transaction21) (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
    custodyConfigurationBytes (t.entry key) = custodyConfigurationBytes (t.before key) ∧
    stateByte11 (t.entry key) = stateByte11 (t.before key) := by
  obtain ⟨own,bytes | nonce⟩ := preprocess.2 key
  · exact same_data_split12 _ _ (Prod.ext own bytes)
  · exact False.elim (distinct (owner.symm.trans nonce))

/-- Induction invariant. The final theorem below supplies its initial domain
from round 1's physical post-initialisation image. -/
theorem transactions_fold13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (distinct : token ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
    (live : Live11 (before key)) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    Live11 (after key) ∧
    (stateByte11 (after key) = stateByte11 (before key) ∨
      ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact ⟨entry,live,Or.inl rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
    have base : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial := by
      rw [first]; exact entry
    have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst base).trans initialization.1
    have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
    have alive : Live11 (t.1.entry key) := by
      unfold Live11; rw [pre.2,first]; exact live
    rw [roots] at rootThread
    have result := committed_roots13 pool token mint pda key initial initialization canonical t.2
      (fun r mem => (evidence r mem).1) (fun r mem => (evidence r mem).2)
      t.1.entry t.1.tentative rootThread (pre.1.trans base) alive
    have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
    rw [← endpoint] at result
    have localChange : stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
        ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e := by
      rcases result.2.2.1 with same | freeze
      · exact Or.inl (same.trans pre.2)
      · exact Or.inr freeze
    have rest := ih (fun x mem => source x (List.mem_cons_of_mem _ mem))
      t.1.after after tail result.1 result.2.1
    refine ⟨rest.1,rest.2.1,?_,?_⟩
    · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
      · rcases localChange with unchanged | ⟨e,mem,freeze⟩
        · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
        · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
      · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
    · intro x mem
      rcases List.mem_cons.mp mem with eq | later
      · subst x
        exact ⟨base,pre.1.trans base,result.1,localChange,result.2.2.2⟩
      · exact rest.2.2.2 x later

/-- THE committed-sequence composition: custody at every transaction and root
boundary is initial custody, and every changed root/transaction/final state
has a mint-authorised Freeze/Thaw witness in that very interval. -/
theorem committed_sequence13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (distinct : token ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    Live11 (after key) ∧
    (stateByte11 (after key) = stateByte11 initial ∨
      ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
  have result := transactions_fold13 pool system token mint pda key initial initialization canonical distinct
    ts source before after thread (by rw [postInitialization])
    (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  simpa only [postInitialization] using result

/-- Initial None is propagated through ONE complete matching-mint history,
including Pool-root mint observations, by the unchanged SPL row from round 11.
Neither per-root None nor per-transaction None is a hypothesis. -/
theorem committed_sequence_initial_none13 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (distinct : token ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial)
    (mintAfter : Step11 → Option solana_pubkey.Pubkey)
    (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (transactionEvents13 ts) mintAfter)
    (mintHistory : MintHistory11 mintAfter (transactionEvents13 ts) none) :
    custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
    stateByte11 (after key) = stateByte11 initial ∧
    (∀ t ∈ ts, TransactionResult13 token mint key initial t ∧
      stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∧
      ∀ r ∈ t.2, stateByte11 (r.1.post key) = stateByte11 (r.1.pre key)) := by
  have result := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
    ts source before after thread postInitialization
  have noneAt := mint_none_persists11 (transactionEvents13 ts) mintAfter splMint mintHistory
  have noFreeze : ∀ e ∈ transactionEvents13 ts, ¬ FreezeInstruction11 token mint e :=
    fun e mem => freeze_none11 token mint e (noneAt e mem)
  have member (t : ObservedTransaction13) (ht : t ∈ ts) (e : Step11) (he : e ∈ rootEvents13 t.2) :
      e ∈ transactionEvents13 ts := List.mem_flatMap.mpr ⟨t,ht,he⟩
  refine ⟨result.1,?_,?_⟩
  · rcases result.2.2.1 with same | ⟨e,mem,freeze⟩
    · exact same
    · exact False.elim (noFreeze e mem freeze)
  · intro t ht
    have tx := result.2.2.2 t ht
    refine ⟨tx,?_,?_⟩
    · rcases tx.2.2.2.1 with same | ⟨e,mem,freeze⟩
      · exact same
      · exact False.elim (noFreeze e (member t ht e mem) freeze)
    · intro r hr
      rcases (tx.2.2.2.2 r hr).2.2 with same | ⟨e,mem,freeze⟩
      · exact same
      · exact False.elim (noFreeze e (member t ht e (List.mem_flatMap.mpr ⟨r,hr,mem⟩)) freeze)

/-- Failed transactions have only the separate, named PENDING RuntimeAtomic6
case. No successful-root row is used to infer rollback. -/
theorem failed_transaction13 (t : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false)
    (key : solana_pubkey.Pubkey) :
    custodyConfigurationBytes (t.after key) = custodyConfigurationBytes (t.before key) ∧
    stateByte11 (t.after key) = stateByte11 (t.before key) :=
  failed_custody_freeze12 t runtimeAtomic6 failed key

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_sequence13
#check @committed_sequence_initial_none13
#check @failed_transaction13
#print axioms preprocessing_split13
#print axioms transactions_fold13
#print axioms committed_sequence13
#print axioms committed_sequence_initial_none13
#print axioms failed_transaction13
end AspisRefine.Pool.VaultConfig.Sequence13
end
