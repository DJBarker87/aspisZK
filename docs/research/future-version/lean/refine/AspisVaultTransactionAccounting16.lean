import AspisVaultRootAccounting16

/-! Round 16, ONE hybrid deliverable. Per-root and per-committed-transaction
amount accounting, with actual physical amount observations and no truncated
subtraction. Broader composition/composed conservation, deployment, Frozen
coverage, NULLIFIER and double-spend are outside this statement. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Hybrid16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13 Trace6
attribute [local instance] Classical.propDecidable

/-- Operational amount evidence, indexed by the EXACT root receipt list.
All source, raw-tree, endpoint and primitive contracts remain explicit.
No constructor carries an amount, balance or custody-invariant conclusion. -/
inductive AmountEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (root : Execution21) : List Receipt1 → Prop where
  | pool
      (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
      (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
      (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
      (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
      (readonly : Readonly16 v) (builders : SystemBuilders12)
      (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
      (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
      (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
      (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
      (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
      (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (systemId : solana_sdk_ids.system_program.id = .ok system)
      (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
      (entryOwner : Primitive3.EntryOwner accounts root)
      (computed : ComputedRoot16 pool root u s v w accounts data out)
      (domain : PoolDomain16 u s v w token key root.pre out) :
      AmountEvidence16 pool system token mint pda key initial root (computedReceipts16 pool out)
  | nonPool
      (writes : Writes6) (exec : Exec6) (validator : Execution21)
      (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
      (domain : AmountDomain6 token key root)
      (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
      (rules : RawRules16 pool token pda initial current [] root) :
      AmountEvidence16 pool system token mint pda key initial root (scopedReceipts16 token [] root)

/-- A live custody-equal image has the complete legacy length. In particular,
the final theorem never turns deletion into a surviving zero amount. -/
theorem custody_amount16 (token mint pda : solana_pubkey.Pubkey)
    (initial b : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (entry : custodyConfigurationBytes b = custodyConfigurationBytes initial) (live : Live11 b) :
    vaultAmount1 b = some (ledgerValue3 b) := by
  obtain ⟨parsed,parse,rest⟩ := initialization.2.2
  have initialSize := token_parse_length _ _ parse
  have size := live_size13 b live
  have lengths := congrArg (fun x => x.2.length) entry
  simp only [custodyConfigurationBytes,List.length_append,List.length_take,List.length_drop,initialSize] at lengths
  have full : b.copied_data.deref.val.length = 165 := by omega
  simp only [ledgerValue3,vaultAmount1,full,ite_true,Option.getD_some]

/-- (B), stated directly on physical amount observations. U is the computed
nonnegative sum of external transfer/MintTo credits; it is not an endpoint
residual. This is the ordinary-authority / Initialized G1 domain, with the
named pending nested outcome row inside RawRules16. -/
theorem nonPool_physical_amount16 (writes : Writes6) (exec : Exec6)
    (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (valid : Raw6 writes exec e) (domain : AmountDomain6 token key e)
    (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
    (rules : RawRules16 pool token pda initial current [] e)
    (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (e.pre key)) :
    ∃ a b, vaultAmount1 (e.pre key) = some a ∧ vaultAmount1 (e.post key) = some b ∧
      b = a + credits16 pool token key (scopedReceipts16 token [] e) ∧
      0 ≤ credits16 pool token key (scopedReceipts16 token [] e) ∧
      ∀ r ∈ scopedReceipts16 token [] e, ∃ op, instructionOp3 r = some op ∧
        unmatchedDebit4 pool key r op = 0 := by
  have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1
    ⟨mint,initialization⟩ canonical spl e valid domain current [] rules foreign (by simp) entry live
  exact ⟨ledgerValue3 (e.pre key),ledgerValue3 (e.post key),
    custody_amount16 token mint pda initial _ initialization entry live,
    custody_amount16 token mint pda initial _ initialization result.1 result.2.1,
    result.2.2.1,Nat.zero_le _,fun r mem => (result.2.2.2 r mem).2.2⟩

/-- The sum notation is definitionally the existing round-4 accounting, not
a new choice of D/W/U or a residual endpoint ledger. -/
theorem totals_eq16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) :
    totals4 pool token key rs =
      (deposits16 pool token key rs,debits16 pool token key rs,credits16 pool token key rs) := by
  have aux (rs : List Receipt1) (acc : Nat × Nat × Nat) :
      rs.foldl (fun a r => let b := contribution4 pool token key r
        (a.1 + b.1,a.2.1 + b.2.1,a.2.2 + b.2.2)) acc =
      (acc.1 + deposits16 pool token key rs,acc.2.1 + debits16 pool token key rs,
        acc.2.2 + credits16 pool token key rs) := by
    induction rs generalizing acc with
    | nil => simp [deposits16,debits16,credits16]
    | cons r rs ih =>
      simp only [List.foldl_cons,ih]
      simp [deposits16,debits16,credits16,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  simpa only [totals4,Nat.zero_add] using aux rs (0,0,0)

theorem zero_dw16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
    (zero : ∀ r ∈ rs, (contribution4 pool token key r).1 = 0 ∧
      (contribution4 pool token key r).2.1 = 0) :
    deposits16 pool token key rs = 0 ∧ debits16 pool token key rs = 0 := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have one := zero r List.mem_cons_self
    have rest := ih (fun r mem => zero r (List.mem_cons_of_mem _ mem))
    constructor
    · change (contribution4 pool token key r).1 + deposits16 pool token key rs = 0
      omega
    · change (contribution4 pool token key r).2.1 + debits16 pool token key rs = 0
      omega

/-- Both root cases, with CONFIG supplying the initial domain and deriving
the successor custody/live facts. (A) uses the computed endpoint, (B) the
nested effective cut. Every hypothesis is operational or a named adopted /
pending primitive row; no amount equation is an input. -/
theorem root_accounting16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (r : ObservedRoot13) (rs : List Receipt1)
    (source : Root13 pool token mint pda key initial r.1 r.2) (success : r.1.RootSuccess)
    (evidence : AmountEvidence16 pool system token mint pda key initial r.1 rs)
    (entry : custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (r.1.pre key)) :
    custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
    Live11 (r.1.post key) ∧ Balance4 pool token key r.1.pre r.1.post rs := by
  have config := root_split13 pool token mint pda key initial initialization canonical r.1 r.2 source success entry live
  refine ⟨config.1,config.2.1,ledgerValue3 (r.1.pre key),ledgerValue3 (r.1.post key),
    custody_amount16 token mint pda initial _ initialization entry live,
    custody_amount16 token mint pda initial _ initialization config.1 config.2.1,?_⟩
  rw [totals_eq16]
  cases evidence with
  | pool u s v w arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy accounts data out systemId poolDistinct systemDistinct entryOwner computed domain =>
    obtain ⟨equation,zero⟩ := pool_root_accounting16 u s v w pool system token mint pda key initial
      arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy r.1 accounts data out
      initialization entry live systemId poolDistinct systemDistinct entryOwner computed success domain
    simp only at *
    omega
  | nonPool writes exec validator complete spl domain current foreign rules =>
    have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1 ⟨mint,initialization⟩ canonical
      spl r.1 (complete.1.symm ▸ complete.2) domain current [] rules foreign (by simp) entry live
    have zero := zero_dw16 pool token key _ (fun r mem => ⟨(result.2.2.2 r mem).1,(result.2.2.2 r mem).2.1⟩)
    simp only at *
    omega

/-- Arithmetic projection of the existing Balance4 witnesses. -/
theorem balance_equation16 (pool token key : solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (rs : List Receipt1) (h : Balance4 pool token key b a rs) :
    ledgerValue3 (a key) + debits16 pool token key rs =
      ledgerValue3 (b key) + deposits16 pool token key rs + credits16 pool token key rs := by
  obtain ⟨x,y,before,after,equation⟩ := h
  rw [totals_eq16] at equation
  simpa only [ledgerValue3,before,after,Option.getD_some] using equation

/-- Ordered root induction, including empty transactions and repeated keys. -/
theorem roots_accounting16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (roots : List ObservedRoot13) (rss : List (List Receipt1))
    (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess)
    (evidence : List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) roots rss)
    (b a : PhysicalAccountState) (thread : Thread21 (roots.map Prod.fst) b a)
    (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
    custodyConfigurationBytes (a key) = custodyConfigurationBytes initial ∧ Live11 (a key) ∧
    List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) roots rss ∧
    ledgerValue3 (a key) + debits16 pool token key rss.flatten =
      ledgerValue3 (b key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
  induction evidence generalizing b a with
  | nil =>
    cases thread
    exact ⟨entry,live,.nil,by simp [debits16,deposits16,credits16]⟩
  | @cons r rs roots rss one tail ih =>
    cases thread with
    | cons _ _ _ _ first rest =>
      have thisSource := source r List.mem_cons_self
      have result := root_accounting16 pool system token mint pda key initial initialization canonical r rs thisSource.1 thisSource.2 one
        (by rw [first]; exact entry) (by rw [first]; exact live)
      have later := ih (fun r mem => source r (List.mem_cons_of_mem _ mem)) r.1.post a rest result.1 result.2.1
      refine ⟨later.1,later.2.1,.cons result.2.2 later.2.2.1,?_⟩
      have equation := balance_equation16 pool token key _ _ rs result.2.2
      have begin := congrArg (fun st => ledgerValue3 (st key)) first
      simp only [List.flatten_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
      omega

/-- Complete amount evidence is positional, just like CONFIG's observations. -/
def TransactionEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) t.2 rss

/-- Transaction preprocessing changes no selected Token data. This is the
raw owner/data preprocess13 contract, not before=entry or a balance premise. -/
theorem preprocessing_amount16 (system token key : solana_pubkey.Pubkey) (t : Transaction21)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
    (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
    ledgerValue3 (t.entry key) = ledgerValue3 (t.before key) := by
  obtain ⟨sameOwner,bytes | nonce⟩ := preprocess.2 key
  · exact data_ledger16 _ _ (Prod.ext sameOwner bytes)
  · exact False.elim (distinct (owner.symm.trans nonce))

/-- One actual committed transaction: raw observations at both endpoints,
root balances, and A_post + W = A_pre + D + U without truncated subtraction. -/
theorem committed_transaction16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (source : CommittedTrace13 pool system token mint pda key initial t)
    (evidence : TransactionEvidence16 pool system token mint pda key initial t rss)
    (entry : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial)
    (live : Live11 (t.1.before key)) :
    custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧ Live11 (t.1.after key) ∧
    List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) t.2 rss ∧
    Balance4 pool token key t.1.before t.1.after rss.flatten := by
  obtain ⟨committed,roots,thread,rootSource,preprocess⟩ := source
  have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
  have preAmount := preprocessing_amount16 system token key t.1 preprocess distinct owner
  have preLive : Live11 (t.1.entry key) := by unfold Live11; rw [pre.2]; exact live
  rw [roots] at thread
  have result := roots_accounting16 pool system token mint pda key initial initialization canonical t.2 rss rootSource evidence
    t.1.entry t.1.tentative thread (pre.1.trans entry) preLive
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
  rw [← endpoint] at result
  refine ⟨result.1,result.2.1,result.2.2.1,ledgerValue3 (t.1.before key),ledgerValue3 (t.1.after key),
    custody_amount16 token mint pda initial _ initialization entry live,
    custody_amount16 token mint pda initial _ initialization result.1 result.2.1,?_⟩
  rw [totals_eq16]
  rw [preAmount] at result
  exact result.2.2.2

theorem accounting_transactions16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (b a : PhysicalAccountState) (thread : Transactions13 ts b a)
    (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
    transactionBalances4 pool token key ts observations := by
  induction evidence generalizing b a with
  | nil => trivial
  | @cons t rss ts observations one tail ih =>
    obtain ⟨first,rest⟩ := thread
    have result := committed_transaction16 pool system token mint pda key initial initialization canonical distinct t rss
      (source t List.mem_cons_self) one (by rw [first]; exact entry) (by rw [first]; exact live)
    refine ⟨?_,result.2.2.1,result.2.2.2,?_⟩
    · exact List.Forall₂.length_eq one |>.symm
    · exact ih (fun t mem => source t (List.mem_cons_of_mem _ mem)) t.1.after a rest result.1 result.2.1

/-- Principal round-16 theorem: CONFIG's accepted finite committed sequence
supplies custody at every boundary; each positional transaction now has its
own exact D/W/U equation and each root its hybrid balance. This adds no
aggregate security/composition or deployment claim. -/
theorem per_committed_transaction16
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
    transactionBalances4 pool token key ts observations := by
  have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
    ts source before after thread postInitialization
  exact ⟨config.2.2.2,accounting_transactions16 pool system token mint pda key initial initialization canonical distinct
    ts observations source evidence before after thread (by rw [postInitialization])
    (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @per_committed_transaction16
#print axioms nonPool_physical_amount16
#print axioms custody_amount16
#print axioms totals_eq16
#print axioms zero_dw16
#print axioms root_accounting16
#print axioms balance_equation16
#print axioms roots_accounting16
#print axioms preprocessing_amount16
#print axioms committed_transaction16
#print axioms accounting_transactions16
#print axioms per_committed_transaction16
end AspisRefine.Pool.VaultCons.Hybrid16
end
