# Round 6 immutable definition inputs
Revision 6f5b09eaf908b31079117ca987d6953276b6ddb7

## AspisTransactionRealisation21.lean
```lean
import AspisPaymentExperiment19
import AspisPaymentPhysicalEvent19

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX2

/-- Ordered invocation tree. Atoms include direct account writes; calls include
CPIs and their complete child execution. No disjoint-account premise. -/
inductive Execution21 where
  | atom (before after : PhysicalAccountState)
  | call (ix : solana_instruction.Instruction)
      (accounts : Slice solana_account_info.AccountInfo)
      (signers : List solana_pubkey.Pubkey)
      (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
  | seq (first second : Execution21)

def Execution21.pre : Execution21 → PhysicalAccountState
  | .atom b _ => b
  | .call _ _ _ b _ _ _ => b
  | .seq a _ => a.pre

def Execution21.post : Execution21 → PhysicalAccountState
  | .atom _ a => a
  | .call _ _ _ b a success _ => if success then a else b
  | .seq _ b => b.post

/-- `atom` and `invoke` are the separately open validator semantics, NOT an
arbitrary permission to mutate state. Instantiating them with actual validator
execution is CUSTODY-TRACE20. The invocation row sees the complete child tree. -/
def Execution21.Valid
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop) : Execution21 → Prop
  | .atom b a => atom b a
  | .call ix accounts signers b a success body =>
      invoke ix accounts signers b a success body ∧ body.Valid atom invoke ∧
      body.pre = b ∧ body.post = a
  | .seq a b => a.Valid atom invoke ∧ b.Valid atom invoke ∧ a.post = b.pre

/-- Each transaction instruction is a root call. Failed CPIs may be caught;
a failed root aborts the transaction. -/
def Execution21.RootSuccess : Execution21 → Prop
  | .call _ _ _ _ _ success _ => success = true
  | _ => False

inductive Thread21 : List Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
  | nil (s) : Thread21 [] s s
  | cons (e es b a) : e.pre = b → Thread21 es e.post a → Thread21 (e :: es) b a

/-- Complete transaction endpoints. Entry includes validator preprocessing
(fees); rolledBack retains the runtime-specified fee/nonce effects on failure.
Neither is silently equated to the original pre-state. -/
structure Transaction21 where
  instructions : List Execution21
  before : PhysicalAccountState
  entry : PhysicalAccountState
  tentative : PhysicalAccountState
  rolledBack : PhysicalAccountState
  committed : Bool

def Transaction21.after (t : Transaction21) : PhysicalAccountState :=
  if t.committed then t.tentative else t.rolledBack

/-- Exact selected-root identity and source outcome. This is an operational
source/validator realization target, not a custody or field-agreement axiom.
It covers rejection as well as success, and does not mention payouts. -/
def SourceCall21 (r : PaymentRun19) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = r.program ∧ ix.data.slice = r.data ∧ accounts = r.accounts ∧
      ∃ result,
        pair_forest.process_pair_forest_terminal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          r.program r.accounts r.data r.slot r.rent r.before = .ok (result,r.after) ∧
        success = (match result with | .Ok _ => true | .Err _ => false)
  | _ => False

/-- Full ordered transaction with one selected top-level Pool call. Other
instructions may touch the SAME vault and destination. All physical endpoints
are threaded, including child CPI endpoints and rollback. `SourceCall21` must
be justified from validator/source execution, not manufactured from a payout. -/
def TransactionRealisation21
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (r : PaymentRun19) (t : Transaction21) : Prop :=
  atom t.before t.entry ∧
  (t.committed = false → rollback t.before t.entry t.tentative t.rolledBack) ∧
  Thread21 t.instructions t.entry t.tentative ∧
  (∀ e ∈ t.instructions, e.Valid atom invoke) ∧
  (t.committed = true ↔ ∀ e ∈ t.instructions, e.RootSuccess) ∧
  ∃ e ∈ t.instructions, SourceCall21 r e

 theorem committed_source_success21
    (atom : PhysicalAccountState → PhysicalAccountState → Prop)
    (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
      Bool → Execution21 → Prop)
    (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
      PhysicalAccountState → Prop)
    (r : PaymentRun19) (t : Transaction21)
    (realised : TransactionRealisation21 atom invoke rollback r t)
    (committed : t.committed = true) : HandlerSuccess19 r := by
  obtain ⟨_,_,_,_,hc,e,he,hs⟩ := realised
  have hok := hc.mp committed e he
  cases e with
  | atom b a => exact False.elim hs
  | seq a b => exact False.elim hs
  | call ix accounts signers b a success body =>
      obtain ⟨_,_,_,result,hr,hresult⟩ := hs
      cases result with
      | Ok v => cases v; exact hr
      | Err err => simp only [Execution21.RootSuccess] at hok; simp_all

 theorem rollback21 (t : Transaction21) (h : t.committed = false) :
    t.after = t.rolledBack := by simp [Transaction21.after,h]

/-- Small exact arithmetic countermodel: two individually exact settlements
produce a net transaction payout that is neither decoded instruction amount.
This refutes aggregate-to-single-fields inference, not on-chain soundness. -/
def ExactDelta21 (v0 d0 v1 d1 amount : Nat) : Prop :=
  v1 + amount = v0 ∧ d1 = d0 + amount

 theorem two_settlements_not_one_amount21 :
    ExactDelta21 20 0 15 5 5 ∧ ExactDelta21 15 5 10 10 5 ∧
    ExactDelta21 20 0 10 10 10 ∧ (5 : Nat) ≠ 10 := by
  norm_num [ExactDelta21]

 theorem net_delta_not_single_delta21 :
    ¬ (∀ v0 d0 v1 d1 v2 d2 a b total : Nat,
      ExactDelta21 v0 d0 v1 d1 a → ExactDelta21 v1 d1 v2 d2 b →
      ExactDelta21 v0 d0 v2 d2 total → a = total) := by
  intro h
  obtain ⟨ha,hb,ht,hne⟩ := two_settlements_not_one_amount21
  exact hne (h 20 0 15 5 10 10 5 5 10 ha hb ht)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_source_success21
#check @rollback21
#check @two_settlements_not_one_amount21
#check @net_delta_not_single_delta21
#print axioms committed_source_success21
#print axioms rollback21
#print axioms two_settlements_not_one_amount21
#print axioms net_delta_not_single_delta21
end AspisRefine.Payment
end

```

## AspisVaultTransactionSequence13.lean
```lean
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

```

## AspisVaultSequenceSolvency17.lean
```lean
import AspisVaultTransactionAccounting16

/-! Round 17. Finite-sequence arithmetic on the accepted CONFIG domain.
The positional root/transaction balances are retained alongside the sum.
RuntimePoolNestedOutcome15 is an instance of the adopted compiler/translation
class: see the classification in VAULT-CONS-20261117.md (AllocatorABICompilerSourceToELF,
pin-record F1/F2). EntryOwner and RuntimeOwnerChange8 remain named pending.
Failed transactions use only the separate named pending RuntimeAtomic6 theorem.
Broader composition/composed security conservation, deployment, Frozen coverage,
round-6 custody exclusion, NULLIFIER and double-spend are out of scope. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Sequence17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13 Hybrid16

/-- Outer sum is over transaction positions; each flow's inner sum is over
that transaction's ordered root receipt lists. The unchanged
transactionBalances4 below retains the corresponding physical endpoints. -/
def sequenceSum17 (flow : List Receipt1 → Nat) (observations : Observations1) : Nat :=
  (observations.map (fun rss => flow rss.flatten)).sum

/-- Pure telescoping of the round-16 conclusion, not a new runtime contract.
The input balances here are DISCHARGED by per_committed_transaction16 in the
principal theorem, never added as an execution hypothesis there. -/
theorem telescope17 (pool token key : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (balances : transactionBalances4 pool token key ts observations) :
    ledgerValue3 (after key) + sequenceSum17 (debits16 pool token key) observations =
      ledgerValue3 (before key) + sequenceSum17 (deposits16 pool token key) observations +
        sequenceSum17 (credits16 pool token key) observations := by
  induction ts generalizing observations before after with
  | nil =>
    cases observations with
    | nil =>
      change before = after at thread
      subst after
      simp [sequenceSum17]
    | cons rss rest => exact False.elim balances
  | cons t ts ih =>
    cases observations with
    | nil => exact False.elim balances
    | cons rss rest =>
      obtain ⟨first,tail⟩ := thread
      obtain ⟨_,_,one,later⟩ := balances
      have equation := balance_equation16 pool token key _ _ rss.flatten one
      have remaining := ih rest t.1.after after tail later
      have start := congrArg (fun st => ledgerValue3 (st key)) first
      simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
      omega

/-- Principal conditional source/runtime sequence theorem, for EVERY finite
committed CONFIG sequence from round 1's physical base, including the empty
sequence. Every operational hypothesis is identical to round 16. The result
retains root and transaction attribution and genuine Some endpoint amounts. -/
theorem committed_sequence_conservation17
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
    transactionBalances4 pool token key ts observations ∧
    ∃ aBase aEnd : Nat,
      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
      aEnd + sequenceSum17 (debits16 pool token key) observations =
        aBase + sequenceSum17 (deposits16 pool token key) observations +
          sequenceSum17 (credits16 pool token key) observations := by
  have result := per_committed_transaction16 pool system token mint pda key initial initialization canonical distinct
    ts observations source evidence before after thread postInitialization
  have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
    ts source before after thread postInitialization
  refine ⟨result.1,result.2,ledgerValue3 (before key),ledgerValue3 (after key),?_,?_,
    telescope17 pool token key ts observations before after thread result.2⟩
  · exact custody_amount16 token mint pda initial _ initialization (by rw [postInitialization])
      (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  · exact custody_amount16 token mint pda initial _ initialization config.1 config.2.1

/-- Nat-safe solvency: recorded withdrawals plus final physical amount cover
base plus recorded deposits. U consists of explicit nonnegative external
credits, not a residual. Same hypotheses as conservation; no solvency premise. -/
theorem committed_sequence_solvency17
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    ∃ aBase aEnd : Nat,
      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
      aBase + sequenceSum17 (deposits16 pool token key) observations ≤
        aEnd + sequenceSum17 (debits16 pool token key) observations := by
  obtain ⟨_,_,a,b,base,finish,equation⟩ := committed_sequence_conservation17
    pool system token mint pda key initial initialization canonical distinct ts observations source evidence
    before after thread postInitialization
  exact ⟨a,b,base,finish,by omega⟩

/-- Separate failed-transaction case. ONLY named pending RuntimeAtomic6
supplies rollback, including outer aborts without a returned source log.
The empty EFFECTIVE flow is used, never an attempted instruction log. -/
theorem failed_transaction_amount17 (pool token key : solana_pubkey.Pubkey) (t : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
    vaultAmount1 (t.after key) = vaultAmount1 (t.before key) ∧
    (∀ a : Nat, vaultAmount1 (t.before key) = some a → Balance4 pool token key t.before t.after []) := by
  have endpoint := runtimeAtomic6 failed
  refine ⟨by rw [endpoint],?_⟩
  intro a observed
  exact ⟨a,a,observed,by rw [endpoint]; exact observed,by simp [totals4]⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_sequence_conservation17
#check @committed_sequence_solvency17
#check @failed_transaction_amount17
#print axioms telescope17
#print axioms committed_sequence_conservation17
#print axioms committed_sequence_solvency17
#print axioms failed_transaction_amount17
end AspisRefine.Pool.VaultCons.Sequence17
end

```

## AspisVaultPhysicalStatement4.lean
```lean
import AspisVaultSequenceSolvency17

/-! Round 4, A only. Physical Layer 2 statement, NOT a proved solvency theorem.
The lead's Layer 1 / Layer 2 / join architecture is a proposal to the owner.
No emitted external FUNCTION occurs in these definitions. The old amount
observer, receipt decoder and D/W/U sums and their carriers are unchanged.
The unconditional changing-transfer satisfier must precede any proof. -/
noncomputable section
namespace AspisRefine.BorrowFix4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

/-- Selected vault data frames; atoms describe direct writes, not callees.
Token calls are summarized once. Failed scopes suppress tentative descendants.
A nested Pool scope is handled ONLY by Nested4, never by assuming its body safe. -/
def Frames4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b a => (a key).copied_data = (b key).copied_data
  | .seq a b => Frames4 pool token key ancestors a ∧ Frames4 pool token key ancestors b
  | .call ix _ _ _ _ success body =>
      success = true → ix.program_id ≠ token →
      (ix.program_id = pool → ancestors = []) →
      Frames4 pool token key (ancestors ++ [ix.program_id]) body

/-- Physical endpoint linkage, independent of source functions and outcomes. -/
def Endpoints4 (pool token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => a.post = b.pre ∧ Endpoints4 pool token ancestors a ∧ Endpoints4 pool token ancestors b
  | .call ix _ _ b a success body =>
      success = true → ix.program_id ≠ token →
      (ix.program_id = pool → ancestors = []) →
      body.pre = b ∧ body.post = a ∧ Endpoints4 pool token (ancestors ++ [ix.program_id]) body

/-- Direct physical nested rejection. No global stack-height observation.
The actual tree path, including non-Pool ancestors, determines nesting. -/
def Nested4 (pool token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => Nested4 pool token ancestors a ∧ Nested4 pool token ancestors b
  | .call ix _ _ _ _ success body =>
      (ix.program_id = pool → ancestors ≠ [] → success = false) ∧
      (success = true → ix.program_id ≠ token →
        Nested4 pool token (ancestors ++ [ix.program_id]) body)

/-- Selected successful Token occurrence, its own before and after.
This is amountEffectAt's physical consequent specialized to the selected vault;
there is no exec function, no source success equation and no alternate before.
The post width excludes treating a closed account as a surviving zero. -/
def TokenEffects4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => TokenEffects4 pool token key ancestors a ∧ TokenEffects4 pool token key ancestors b
  | .call ix _ _ b a success body =>
      (ix.program_id = token → success = true →
        NonNative3 token (b key) ∧ (a key).copied_data.deref.val.length = 165 ∧
        ∃ op, instructionOp3 (ix,ancestors) = some op ∧ RawEffect3 op key (b key) (a key)) ∧
      (success = true → ix.program_id ≠ token →
        (ix.program_id = pool → ancestors = []) →
        TokenEffects4 pool token key (ancestors ++ [ix.program_id]) body)

/-- Physical classification of this occurrence, before any summation.
Pool instructions have source-allowed transfer/unchanged opcodes. A foreign
Token occurrence has zero raw debit: this is the one-execution custody/signer
exclusion obligation, NOT an assumed root or transaction balance equation. -/
def Scope4 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => Scope4 pool token key ancestors a ∧ Scope4 pool token key ancestors b
  | .call ix _ _ _ _ success body =>
      (ix.program_id = token → success = true → ∀ op,
        instructionOp3 (ix,ancestors) = some op →
        (pool ∈ ancestors → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
        (pool ∉ ancestors → (movement3 key op).2 = 0)) ∧
      (success = true → ix.program_id ≠ token →
        (ix.program_id = pool → ancestors = []) →
        Scope4 pool token key (ancestors ++ [ix.program_id]) body)

/-- All premises are local physical statements. No invariant/conservation
conclusion is stored. Failed transaction flow is empty, never its attempted log. -/
def PhysicalTransaction4 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  if t.1.committed then
    t.1.instructions = t.2.map Prod.fst ∧
    Thread21 t.1.instructions t.1.entry t.1.tentative ∧
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
    ∀ r ∈ t.2, r.1.RootSuccess ∧ Endpoints4 pool token [] r.1 ∧
      Frames4 pool token key [] r.1 ∧ Nested4 pool token [] r.1 ∧
      TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  else rss = []

/-- Exactly the old physical solvency conclusion, with unchanged observers,
sequenceSum17, deposits16 and debits16. Failed transactions may now occur. -/
def SolvencyConclusion4 (pool token key : solana_pubkey.Pubkey)
    (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  ∃ aBase aEnd : Nat,
    vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
    aBase + sequenceSum17 (deposits16 pool token key) observations ≤
      aEnd + sequenceSum17 (debits16 pool token key) observations

/-- A statement to be proved AFTER the unconditional joint satisfier and teeth.
Initial width is the amount observer's physical post-initialization domain;
canonicality/custody/entry reads are Layer 1 duties for deriving Scope4/frames,
not opaque-function hypotheses on a sequence. -/
def Layer2Statement4 : Prop :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
    SolvencyConclusion4 pool token key observations before after

#print Layer2Statement4
#print PhysicalTransaction4
#print axioms Layer2Statement4
end AspisRefine.BorrowFix4
end

```

## AspisVaultNonPoolAccounting16.lean
```lean
import AspisVaultAmountClassification4
import RuntimePoolNestedOutcome15
import RuntimeOwnerChange8

/-! Raw projections of the adopted SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
rows (round-13 items (i)/(iii)), with the NAMED PENDING nested outcome row.
The input-domain restriction is the unchanged AmountDomain6, not Frozen
coverage. Token scopes are counted once; foreign scopes expand their bodies.
No endpoint amount or per-node custody invariant is a contract premise. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
attribute [local instance] Classical.propDecidable

/-- Scoped effective receipts. A Token instruction summarizes its complete
callee effect; its implementation writes are not counted again. Failed scopes
suppress all descendants, including forwarded privilege. -/
def scopedReceipts16 (token : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  | .atom _ _ => []
  | .seq a b => scopedReceipts16 token ancestors a ++ scopedReceipts16 token ancestors b
  | .call ix _ _ _ _ success body => if success then
      if ix.program_id = token then [(ix,ancestors)]
      else scopedReceipts16 token (ancestors ++ [ix.program_id]) body
    else []

def credits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  (rs.map (fun r => (contribution4 pool token key r).2.2)).sum

/-- Raw decoder domain of the adopted ordinary-authority branch. The legacy
Token processor recognizes multisig authority accounts by Token ownership and
355-byte length. This is a raw observation, not signer/debit exclusion. -/
def OrdinaryAuthority16 (token pda : solana_pubkey.Pubkey) (b : PhysicalAccountState) : Prop :=
  (b pda).copied_owner ≠ token ∨ (b pda).copied_data.deref.val.length ≠ 355

end AspisRefine.Pool.VaultCons.Hybrid16
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11

/-- Per-call SPL custody projection, on the existing clean live domain.
It is the raw form of custodySplit11: packing retains custody and a live state;
a mutation outside that packing alternative requires owner privilege.
It mentions neither amounts nor conservation. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (success : Bool) : Prop :=
  Canonical11 pool pda →
  (∃ mint, Initial11 token mint pda initial) →
  ∀ key, ix.program_id = token → success = true → Live11 (b key) →
    custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
    OrdinaryAuthority16 token pda b →
    (PackedEffect11 (b key) (a key) ∧ Live11 (a key)) ∨ pda ∈ signers

/-- Round-13 (i), raw authority validation. An encoded positive debit of the
selected clean account needs its owner signer; no delegate is configured.
RawEffect3 supplies arithmetic separately. This is not debit exclusion. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (signers : List solana_pubkey.Pubkey) (b : PhysicalAccountState)
    (success : Bool) : Prop :=
  Canonical11 pool pda →
  (∃ mint, Initial11 token mint pda initial) →
  ∀ key ancestors op, ix.program_id = token → success = true →
    custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
    OrdinaryAuthority16 token pda b → NonNative3 token (b key) →
    instructionOp3 (ix,ancestors) = some op →
    0 < (movement3 key op).2 → pda ∈ signers

/-- Adopted owner-only DATA frame at the current executing program.
Owner reassignment is governed separately by NAMED PENDING RuntimeOwnerChange8. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
    (current token : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  ∀ key, (b key).copied_owner = token → current ≠ token →
    (a key).copied_data = (b key).copied_data

/-- Canonical PDA privilege originates under a Pool ancestor; forwarding is
retained. Canonical11 is supplied by the principal theorem's target domain. -/
def _root_.AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
    (pool pda : solana_pubkey.Pubkey) (ancestors signers : List solana_pubkey.Pubkey) : Prop :=
  pda ∈ signers → pool ∈ ancestors

end AspisX2
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15

attribute [local instance] Classical.propDecidable

abbrev TokenCustody16 := AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
abbrev TokenAuthority16 := AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16

/-- Recursive raw projections at the SAME nodes as Raw6. Atoms use the
current executing program, not the top-level program. The origin clause is
round-13 (iii), including forwarding through arbitrary descendants. The
nested clause uses observed deployed heights and the named pending row.
Raw6 retains all raw bodies, including tentative failed bodies; these
projections recurse only through surviving foreign scopes used by the fold. -/
def RawRules16 (pool token pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey) :
    Execution21 → Prop
  | .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current token b a ∧
      (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
        ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
          writable (b key).copied_data.deref.val)
  | .seq a b => RawRules16 pool token pda initial current ancestors a ∧
      RawRules16 pool token pda initial current ancestors b
  | .call ix infos signers b a success body =>
      (ix.program_id = token → success = true → OrdinaryAuthority16 token pda b) ∧
      TokenCustody16 pool token pda initial ix signers b a success ∧
      TokenAuthority16 pool token pda initial ix signers b success ∧
      AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 pool pda ancestors signers ∧
      (ix.program_id = pool → ∃ height top,
        processor.runtime_stack_height_v1 = .ok height ∧
        solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
        AspisContracts.RuntimePoolNestedOutcome15 pool height top
          (.call ix infos signers b a success body)) ∧
      (success = true → ix.program_id ≠ token → ix.program_id ≠ pool →
        RawRules16 pool token pda initial ix.program_id (ancestors ++ [ix.program_id]) body)

/-- Pure decoder accounting on the prefix-corrected domain. A surviving
unsigned Token scope has no numeric debit, D or W, and its credit is U.
A deleted account cannot satisfy the separate packed-custody alternative. -/
theorem unsigned_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (b a : account_write.AccountCopyV1)
    (program : r.1.program_id = token) (noPool : pool ∉ r.2)
    (decoded : instructionOp3 r = some op) (effect : RawEffect3 op key b a)
    (noDebit : (movement3 key op).2 = 0) :
    ledgerValue3 a = ledgerValue3 b + (contribution4 pool token key r).2.2 ∧
    (contribution4 pool token key r).1 = 0 ∧
    (contribution4 pool token key r).2.1 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
  have accounting := movement_accounting4 pool token key r op program decoded
  have raw := effect_ledger3 op key b a effect
  have d : (contribution4 pool token key r).1 = 0 := by
    cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
  have w : (contribution4 pool token key r).2.1 = 0 := by
    cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
  exact ⟨by omega,d,w,by omega⟩

/-- Full non-Pool effective-tree accounting. Custody is proved along the
scoped induction, not assumed at raw predecessors. Nested Pool frames use
nested_effective_identity15; successful Token scopes use the SAME exec as
Raw6 and amountEffect3. U is an explicit receipt sum, never a residual. -/
theorem nonPool_accounting16 (writes : Writes6) (exec : Exec6)
    (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
    (initialization : ∃ mint, Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (valid : Raw6 writes exec e)
    (domain : AmountDomain6 token key e)
    (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
    (rules : RawRules16 pool token pda initial current ancestors e)
    (foreign : current ≠ token) (noPool : pool ∉ ancestors)
    (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (e.pre key)) :
    custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
    Live11 (e.post key) ∧
    ledgerValue3 (e.post key) = ledgerValue3 (e.pre key) +
      credits16 pool token key (scopedReceipts16 token ancestors e) ∧
    (∀ r ∈ scopedReceipts16 token ancestors e,
      (contribution4 pool token key r).1 = 0 ∧
      (contribution4 pool token key r).2.1 = 0 ∧
      ∃ op, instructionOp3 r = some op ∧ unmatchedDebit4 pool key r op = 0) := by
  induction e generalizing current ancestors with
  | atom b a =>
    have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
    have bytes := rules.1 key own foreign
    have owner : (a key).copied_owner = (b key).copied_owner := by
      by_contra changed
      obtain ⟨writable,row⟩ := rules.2 key changed
      exact foreign (row.1.trans own)
    have custody : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
      simp only [custodyConfigurationBytes,owner,bytes]
    have state : stateByte11 (a key) = stateByte11 (b key) := by simp only [stateByte11,bytes]
    refine ⟨custody.trans entry,?_,?_,?_⟩
    · change Live11 (a key)
      change Live11 (b key) at live
      unfold Live11 at *; rw [state]; exact live
    · change ledgerValue3 (a key) = ledgerValue3 (b key) + 0
      simp only [Nat.add_zero,ledgerValue3,vaultAmount1,bytes]
    · simp [scopedReceipts16]
  | seq a b ia ib =>
    have first := ia valid.1 domain.1 current ancestors rules.1 foreign noPool entry live
    have second := ib valid.2.1 domain.2 current ancestors rules.2 foreign noPool
      (valid.2.2 ▸ first.1) (valid.2.2 ▸ first.2.1)
    refine ⟨second.1,second.2.1,?_,?_⟩
    · have thread := congrArg (fun s => ledgerValue3 (s key)) valid.2.2
      simp only [Execution21.pre,Execution21.post,scopedReceipts16,credits16,List.map_append,List.sum_append] at *
      omega
    · intro r mem
      rcases List.mem_append.mp mem with ha | hb
      · exact first.2.2.2 r ha
      · exact second.2.2.2 r hb
  | call ix infos signers b a success body ih =>
    obtain ⟨ordinary,custody,authority,origin,nested,bodyRules⟩ := rules
    by_cases isPool : ix.program_id = pool
    · obtain ⟨height,top,stack,constant,nonTop,outcome⟩ := nested isPool
      have failed := (nested_effective_identity15 pool height top stack constant nonTop ix isPool
        infos signers b a success body outcome [] ancestors).1
      subst success
      exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
    · cases success with
      | false =>
        exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
      | true =>
        have absent : pda ∉ signers := fun signed => noPool (origin signed)
        by_cases isToken : ix.program_id = token
        · have packed := custody canonical initialization key isToken rfl live entry (ordinary isToken rfl)
          rcases packed with packed | signed
          · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key isToken (domain.1 isToken) valid.1
            have zero : (movement3 key op).2 = 0 := by
              by_contra h
              exact absent (authority canonical initialization key ancestors op isToken rfl entry (ordinary isToken rfl) (domain.1 isToken) decoded (by omega))
            obtain ⟨equation,d,w,x⟩ := unsigned_ledger16 pool token key (ix,ancestors) op
              (b key) (a key) isToken noPool decoded effect zero
            refine ⟨(packed_effect_custody11 _ _ packed.1).trans entry,packed.2,?_,?_⟩
            · simpa [Execution21.pre,Execution21.post,scopedReceipts16,isToken,credits16] using equation
            · intro r mem
              have equal : r = (ix,ancestors) := by simpa [scopedReceipts16,isToken] using mem
              subst r
              exact ⟨d,w,op,decoded,x⟩
          · exact False.elim (absent signed)
        · have nextNoPool : pool ∉ ancestors ++ [ix.program_id] := by simp [noPool,Ne.symm isPool]
          have childEntry : custodyConfigurationBytes (body.pre key) = custodyConfigurationBytes initial := by
            rw [valid.2.2.1]; exact entry
          have childLive : Live11 (body.pre key) := by rw [valid.2.2.1]; exact live
          have child := ih valid.2.1 domain.2 ix.program_id (ancestors ++ [ix.program_id])
            (bodyRules rfl isToken isPool) isToken nextNoPool childEntry childLive
          rw [valid.2.2.1,valid.2.2.2] at child
          simpa only [Execution21.pre,Execution21.post,ite_true,scopedReceipts16,if_neg isToken] using child

#print axioms unsigned_ledger16
#print axioms nonPool_accounting16
end AspisRefine.Pool.VaultCons.Hybrid16
end

```

## AspisVaultAmountEffect3.lean
```lean
import AspisVaultConservationStatement1

/-! VAULT-CONS G1. Adopted row, verbatim (P1-ACC-ROUND21-CUSTODY;
also AspisVaultFreezeGap10:11-25):

SPL-LEGACY-EXEC21:
For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.

Reference processor: solana-program/token at
3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs.
Transfer/Checked: 227-341, especially 307-320; MintTo/Checked: 521-582,
566-580; Burn/Checked: 586-667,655-665; Close:671-709,1030-1045.
Approve/Checked 344-391, Revoke 395-419, SetAuthority 423-517,
Freeze/Thaw 713-753 preserve amount. InitializeAccount/2/3 83-142 reject
an already initialized target; mint (27-60) / multisig (173-212) pack
incompatible lengths. SyncNative 757-784 rejects a non-native target.
GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
AmountToUiAmount 818-833, UiAmountToAmount 837-852 write no amount.
The program's Cargo.lock selects registry spl-token-interface 2.0.0,
NOT its workspace interface 3.0.0. The selected decoder accepts suffixes.
This is a successful-instruction projection, NOT a proof of the external
Token implementation, physical receipt completeness or conservation. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

inductive AmountOp3 where
  | transfer (source destination : solana_pubkey.Pubkey) (amount : Nat)
  | mint (destination : solana_pubkey.Pubkey) (amount : Nat)
  | burn (source : solana_pubkey.Pubkey) (amount : Nat)
  | close (source : solana_pubkey.Pubkey)
  | unchanged

def amountBytes3 (a : account_write.AccountCopyV1) : List U8 :=
  (a.copied_data.deref.val.drop 64).take 8

/-- Existing Initialized, non-native raw legacy image. Successful execution
supplies all additional parser/mint/authority checks; no clean-authority,
no-burn, ancestry or custody exclusion is assumed. -/
def NonNative3 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  a.copied_data.deref.val[108]? = some (1#u8) ∧
  (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)

/-- Decoder fallback on the COMPLETE successful domain. Suffixes are ignored
by spl-token-interface 2.0.0 instruction.rs:477-576. Tags 0..24 exhaust this
processor. Invalid/malformed instructions cannot have a successful instance.
Unchanged includes SyncNative on some OTHER account; on this non-native target
it rejects. Other account positions and aliases are settled by successful
parsing/packing, not assumed distinct here. -/
def fallbackOp3 (r : Receipt1) : Option AmountOp3 := do
  let tag ← r.1.data.slice.val.head?
  let t := tag.val
  let n := littleEndian1 ((r.1.data.slice.val.drop 1).take 8)
  if t = 3 ∨ t = 7 ∨ t = 8 ∨ t = 12 ∨ t = 14 ∨ t = 15 then
    if r.1.data.slice.val.length < (if t = 12 ∨ t = 14 ∨ t = 15 then 10 else 9)
      then none else
    if t = 3 ∨ t = 12 then do
      let source ← metaKey1 r.1 0
      let dest ← metaKey1 r.1 (if t = 12 then 2 else 1)
      pure (.transfer source dest n)
    else if t = 7 ∨ t = 14 then do
      let dest ← metaKey1 r.1 1
      pure (.mint dest n)
    else do
      let source ← metaKey1 r.1 0
      pure (.burn source n)
  else if t = 9 then do
    let source ← metaKey1 r.1 0
    pure (.close source)
  else if t ≤ 24 then pure .unchanged else none

/-- Reuse round 1's exact decoder on its domain, and extend to the source's
suffix-accepting domain. No round-1 definition is changed. -/
def instructionOp3 (r : Receipt1) : Option AmountOp3 :=
  match decodedFlow1 r with
  | some (false, some source, dest, n) => some (.transfer source dest n)
  | some (true, _, dest, n) => some (.mint dest n)
  | some (false, none, dest, n) => some (.mint dest n) -- unreachable for decodedFlow1
  | _ => fallbackOp3 r

/-- (credit,debit), before ancestry accounting. No truncated subtraction. -/
def movement3 (key : solana_pubkey.Pubkey) : AmountOp3 → Nat × Nat
  | .transfer source dest n => if source = dest then (0,0) else
      (if dest = key then n else 0, if source = key then n else 0)
  | .mint dest n => (if dest = key then n else 0,0)
  | .burn source n => (0,if source = key then n else 0)
  | _ => (0,0)

/-- Raw amount projection of one successful Token instruction. Closing the
selected non-native account requires ZERO and deletes its data on Solana;
none is NOT a surviving zero-balance 165-byte account. All other cases keep a
u64 amount; unchanged/irrelevant cases also preserve the eight bytes. -/
def RawEffect3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1) : Prop :=
  ∃ a : Nat, vaultAmount1 before = some a ∧ a < 2^64 ∧
    match op with
    | .close source => if source = key then
        a = 0 ∧ after.copied_data.deref.val = []
      else vaultAmount1 after = some a ∧ amountBytes3 after = amountBytes3 before
    | _ => ∃ b : Nat, vaultAmount1 after = some b ∧ b < 2^64 ∧
        b + (movement3 key op).2 = a + (movement3 key op).1 ∧
        (movement3 key op = (0,0) → amountBytes3 after = amountBytes3 before)

/-- Only for the augmented numeric ledger: a deleted account has numeric zero.
RawEffect3 retains deletion separately; vaultAmount1 remains unchanged. -/
def ledgerValue3 (a : account_write.AccountCopyV1) : Nat := (vaultAmount1 a).getD 0

end AspisRefine.Pool.VaultCons
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
/-- CONTRACT HYPOTHESIS projecting the adopted SPL-LEGACY-EXEC21 row.
exec returns some ONLY for a successful committed-effect invocation; signers,
metas/borrow identities, deployed program and complete occurrence linkage must
be supplied by the later runtime instance. No D/W/U or final balance occurs.
The scope is one instruction and the explicitly non-native Initialized domain.
Errors/rollback and Frozen-input extension are outside this projection. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (key : solana_pubkey.Pubkey), r.1.program_id = token →
    NonNative3 token (before key) → exec r.1 before = some after →
    ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key)
end AspisX2
end

```

## contracts/SdkTypeModels_poolPubkeyBytes.lean
```lean
import AspisX2.Funs

/-! Pool SdkTypeModels, solana-pubkey 2.4.0: Pubkey is a 32-byte value;
new_from_array constructs that value and to_bytes returns it (lib.rs).
This is the inverse law for successful observations, not a PDA law. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkTypeModels.poolPubkeyBytes : Prop :=
  (∀ key bytes, solana_pubkey.Pubkey.to_bytes key = .ok bytes →
    solana_pubkey.Pubkey.new_from_array bytes = .ok key) ∧
  (∀ bytes, ∃ key, solana_pubkey.Pubkey.new_from_array bytes = .ok key ∧
    solana_pubkey.Pubkey.to_bytes key = .ok bytes)

#print axioms AspisContracts.SdkTypeModels.poolPubkeyBytes
end AspisX2

```

## contracts/EntryData.lean
```lean
import contracts.S2TrustedSdkBorrow_PoolBorrowCarried
import AspisTransactionRealisation21

/-! ADOPTED runtime input-deserialization row, OWNER-DECISIONS-20261118 item 7.
This occurrence's actual complete entry slice carries root.pre data, including
duplicates. EntryOwner is owner-only and does not cover this statement.
Runtime-class twin of EntryOwner; not a source theorem or whole-handler premise. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

def _root_.AspisContracts.EntryData (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellBytes a.data = (root.pre a.key).copied_data.deref

#print axioms AspisContracts.EntryData
end AspisX2

```

## contracts/EntryLamports.lean
```lean
import AspisTransactionRealisation21

/-! ADOPTED runtime input-deserialization row, OWNER-DECISIONS-20261118 item 7.
Included because full-copy consumers observe balances. No lamports accessor
semantics or borrow success is inferred. EntryOwner covers owner only. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

abbrev PoolCellLamports := alloc.rc.Rc (core.cell.RefCell U64) → U64

def _root_.AspisContracts.EntryLamports (cellLamports : PoolCellLamports)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21) : Prop :=
  ∀ i a, Slice.index_usize accounts i = .ok a →
    cellLamports a.lamports = (root.pre a.key).copied_lamports

#print axioms AspisContracts.EntryLamports
end AspisX2

```

## contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean
```lean
import AspisX2.Funs

/-! Corrected encoding of the ADOPTED S2TrustedSdkBorrow read-side row.
Pool trust map: try_borrow_data and Ref::deref. SDK solana-account-info 2.3.0
lib.rs:121-125: data.try_borrow(), mapped to AccountBorrowFailed on failure.
The returned shared reference reads the AccountInfo's OWN carried cell.
No physical state parameter; no success assertion; no entry reconstruction.
A cell interpretation is a snapshot, never an implicit clock. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev PoolCellBytes := alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8

def _root_.AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = cellBytes a.data

#print axioms AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
end AspisX2

```