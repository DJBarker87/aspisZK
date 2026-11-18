# Round 4 immutable census source inputs
Revision `e45b8db9db71f683bad510968b3af21d162ea49b`. Old sources are quoted for statement audit, not modified or recompiled.

## docs/research/future-version/lean/refine/AspisVaultSequenceSolvency17.lean
SHA256 `8417a1599df439b80e4afdb1a0b1b8dffaacd263b0e7d56c5e5853253f9babaa`
```lean
   1 import AspisVaultTransactionAccounting16
   2
   3 /-! Round 17. Finite-sequence arithmetic on the accepted CONFIG domain.
   4 The positional root/transaction balances are retained alongside the sum.
   5 RuntimePoolNestedOutcome15 is an instance of the adopted compiler/translation
   6 class: see the classification in VAULT-CONS-20261117.md (AllocatorABICompilerSourceToELF,
   7 pin-record F1/F2). EntryOwner and RuntimeOwnerChange8 remain named pending.
   8 Failed transactions use only the separate named pending RuntimeAtomic6 theorem.
   9 Broader composition/composed security conservation, deployment, Frozen coverage,
  10 round-6 custody exclusion, NULLIFIER and double-spend are out of scope. -/
  11 noncomputable section
  12 namespace AspisRefine.Pool.VaultCons.Sequence17
  13 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  14 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  15 open AspisRefine.Pool.VaultConfig.Sequence13 Hybrid16
  16
  17 /-- Outer sum is over transaction positions; each flow's inner sum is over
  18 that transaction's ordered root receipt lists. The unchanged
  19 transactionBalances4 below retains the corresponding physical endpoints. -/
  20 def sequenceSum17 (flow : List Receipt1 → Nat) (observations : Observations1) : Nat :=
  21   (observations.map (fun rss => flow rss.flatten)).sum
  22
  23 /-- Pure telescoping of the round-16 conclusion, not a new runtime contract.
  24 The input balances here are DISCHARGED by per_committed_transaction16 in the
  25 principal theorem, never added as an execution hypothesis there. -/
  26 theorem telescope17 (pool token key : solana_pubkey.Pubkey)
  27     (ts : List ObservedTransaction13) (observations : Observations1)
  28     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  29     (balances : transactionBalances4 pool token key ts observations) :
  30     ledgerValue3 (after key) + sequenceSum17 (debits16 pool token key) observations =
  31       ledgerValue3 (before key) + sequenceSum17 (deposits16 pool token key) observations +
  32         sequenceSum17 (credits16 pool token key) observations := by
  33   induction ts generalizing observations before after with
  34   | nil =>
  35     cases observations with
  36     | nil =>
  37       change before = after at thread
  38       subst after
  39       simp [sequenceSum17]
  40     | cons rss rest => exact False.elim balances
  41   | cons t ts ih =>
  42     cases observations with
  43     | nil => exact False.elim balances
  44     | cons rss rest =>
  45       obtain ⟨first,tail⟩ := thread
  46       obtain ⟨_,_,one,later⟩ := balances
  47       have equation := balance_equation16 pool token key _ _ rss.flatten one
  48       have remaining := ih rest t.1.after after tail later
  49       have start := congrArg (fun st => ledgerValue3 (st key)) first
  50       simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
  51       omega
  52
  53 /-- Principal conditional source/runtime sequence theorem, for EVERY finite
  54 committed CONFIG sequence from round 1's physical base, including the empty
  55 sequence. Every operational hypothesis is identical to round 16. The result
  56 retains root and transaction attribution and genuine Some endpoint amounts. -/
  57 theorem committed_sequence_conservation17
  58     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  59     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  60     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  61     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  62     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  63     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  64     (postInitialization : before key = initial) :
  65     (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
  66     transactionBalances4 pool token key ts observations ∧
  67     ∃ aBase aEnd : Nat,
  68       vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  69       aEnd + sequenceSum17 (debits16 pool token key) observations =
  70         aBase + sequenceSum17 (deposits16 pool token key) observations +
  71           sequenceSum17 (credits16 pool token key) observations := by
  72   have result := per_committed_transaction16 pool system token mint pda key initial initialization canonical distinct
  73     ts observations source evidence before after thread postInitialization
  74   have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
  75     ts source before after thread postInitialization
  76   refine ⟨result.1,result.2,ledgerValue3 (before key),ledgerValue3 (after key),?_,?_,
  77     telescope17 pool token key ts observations before after thread result.2⟩
  78   · exact custody_amount16 token mint pda initial _ initialization (by rw [postInitialization])
  79       (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  80   · exact custody_amount16 token mint pda initial _ initialization config.1 config.2.1
  81
  82 /-- Nat-safe solvency: recorded withdrawals plus final physical amount cover
  83 base plus recorded deposits. U consists of explicit nonnegative external
  84 credits, not a residual. Same hypotheses as conservation; no solvency premise. -/
  85 theorem committed_sequence_solvency17
  86     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  87     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  88     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  89     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  90     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  91     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  92     (postInitialization : before key = initial) :
  93     ∃ aBase aEnd : Nat,
  94       vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  95       aBase + sequenceSum17 (deposits16 pool token key) observations ≤
  96         aEnd + sequenceSum17 (debits16 pool token key) observations := by
  97   obtain ⟨_,_,a,b,base,finish,equation⟩ := committed_sequence_conservation17
  98     pool system token mint pda key initial initialization canonical distinct ts observations source evidence
  99     before after thread postInitialization
 100   exact ⟨a,b,base,finish,by omega⟩
 101
 102 /-- Separate failed-transaction case. ONLY named pending RuntimeAtomic6
 103 supplies rollback, including outer aborts without a returned source log.
 104 The empty EFFECTIVE flow is used, never an attempted instruction log. -/
 105 theorem failed_transaction_amount17 (pool token key : solana_pubkey.Pubkey) (t : Transaction21)
 106     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
 107     vaultAmount1 (t.after key) = vaultAmount1 (t.before key) ∧
 108     (∀ a : Nat, vaultAmount1 (t.before key) = some a → Balance4 pool token key t.before t.after []) := by
 109   have endpoint := runtimeAtomic6 failed
 110   refine ⟨by rw [endpoint],?_⟩
 111   intro a observed
 112   exact ⟨a,a,observed,by rw [endpoint]; exact observed,by simp [totals4]⟩
 113
 114 set_option pp.fullNames true
 115 set_option pp.piBinderNames true
 116 #check @committed_sequence_conservation17
 117 #check @committed_sequence_solvency17
 118 #check @failed_transaction_amount17
 119 #print axioms telescope17
 120 #print axioms committed_sequence_conservation17
 121 #print axioms committed_sequence_solvency17
 122 #print axioms failed_transaction_amount17
 123 end AspisRefine.Pool.VaultCons.Sequence17
 124 end
```

## docs/research/future-version/lean/refine/AspisVaultTransactionAccounting16.lean
SHA256 `7c125eeb47762ea48693d3dce84873795b5252dd8383991f672fca6fc36b4eb8`
```lean
   1 import AspisVaultRootAccounting16
   2
   3 /-! Round 16, ONE hybrid deliverable. Per-root and per-committed-transaction
   4 amount accounting, with actual physical amount observations and no truncated
   5 subtraction. Broader composition/composed conservation, deployment, Frozen
   6 coverage, NULLIFIER and double-spend are outside this statement. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons.Hybrid16
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  11 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  12 open AspisRefine.Pool.VaultConfig.Sequence13 Trace6
  13 attribute [local instance] Classical.propDecidable
  14
  15 /-- Operational amount evidence, indexed by the EXACT root receipt list.
  16 All source, raw-tree, endpoint and primitive contracts remain explicit.
  17 No constructor carries an amount, balance or custody-invariant conclusion. -/
  18 inductive AmountEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
  19     (initial : account_write.AccountCopyV1) (root : Execution21) : List Receipt1 → Prop where
  20   | pool
  21       (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  22       (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  23       (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  24       (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  25       (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  26       (readonly : Readonly16 v) (builders : SystemBuilders12)
  27       (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  28       (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  29       (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  30       (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  31       (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32       (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33       (systemId : solana_sdk_ids.system_program.id = .ok system)
  34       (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  35       (entryOwner : Primitive3.EntryOwner accounts root)
  36       (computed : ComputedRoot16 pool root u s v w accounts data out)
  37       (domain : PoolDomain16 u s v w token key root.pre out) :
  38       AmountEvidence16 pool system token mint pda key initial root (computedReceipts16 pool out)
  39   | nonPool
  40       (writes : Writes6) (exec : Exec6) (validator : Execution21)
  41       (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator root)
  42       (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  43       (domain : AmountDomain6 token key root)
  44       (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  45       (rules : RawRules16 pool token pda initial current [] root) :
  46       AmountEvidence16 pool system token mint pda key initial root (scopedReceipts16 token [] root)
  47
  48 /-- A live custody-equal image has the complete legacy length. In particular,
  49 the final theorem never turns deletion into a surviving zero amount. -/
  50 theorem custody_amount16 (token mint pda : solana_pubkey.Pubkey)
  51     (initial b : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  52     (entry : custodyConfigurationBytes b = custodyConfigurationBytes initial) (live : Live11 b) :
  53     vaultAmount1 b = some (ledgerValue3 b) := by
  54   obtain ⟨parsed,parse,rest⟩ := initialization.2.2
  55   have initialSize := token_parse_length _ _ parse
  56   have size := live_size13 b live
  57   have lengths := congrArg (fun x => x.2.length) entry
  58   simp only [custodyConfigurationBytes,List.length_append,List.length_take,List.length_drop,initialSize] at lengths
  59   have full : b.copied_data.deref.val.length = 165 := by omega
  60   simp only [ledgerValue3,vaultAmount1,full,ite_true,Option.getD_some]
  61
  62 /-- (B), stated directly on physical amount observations. U is the computed
  63 nonnegative sum of external transfer/MintTo credits; it is not an endpoint
  64 residual. This is the ordinary-authority / Initialized G1 domain, with the
  65 named pending nested outcome row inside RawRules16. -/
  66 theorem nonPool_physical_amount16 (writes : Writes6) (exec : Exec6)
  67     (pool token mint pda key : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69     (canonical : Canonical11 pool pda)
  70     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
  71     (e : Execution21) (valid : Raw6 writes exec e) (domain : AmountDomain6 token key e)
  72     (current : solana_pubkey.Pubkey) (foreign : current ≠ token)
  73     (rules : RawRules16 pool token pda initial current [] e)
  74     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
  75     (live : Live11 (e.pre key)) :
  76     ∃ a b, vaultAmount1 (e.pre key) = some a ∧ vaultAmount1 (e.post key) = some b ∧
  77       b = a + credits16 pool token key (scopedReceipts16 token [] e) ∧
  78       0 ≤ credits16 pool token key (scopedReceipts16 token [] e) ∧
  79       ∀ r ∈ scopedReceipts16 token [] e, ∃ op, instructionOp3 r = some op ∧
  80         unmatchedDebit4 pool key r op = 0 := by
  81   have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1
  82     ⟨mint,initialization⟩ canonical spl e valid domain current [] rules foreign (by simp) entry live
  83   exact ⟨ledgerValue3 (e.pre key),ledgerValue3 (e.post key),
  84     custody_amount16 token mint pda initial _ initialization entry live,
  85     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,
  86     result.2.2.1,Nat.zero_le _,fun r mem => (result.2.2.2 r mem).2.2⟩
  87
  88 /-- The sum notation is definitionally the existing round-4 accounting, not
  89 a new choice of D/W/U or a residual endpoint ledger. -/
  90 theorem totals_eq16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) :
  91     totals4 pool token key rs =
  92       (deposits16 pool token key rs,debits16 pool token key rs,credits16 pool token key rs) := by
  93   have aux (rs : List Receipt1) (acc : Nat × Nat × Nat) :
  94       rs.foldl (fun a r => let b := contribution4 pool token key r
  95         (a.1 + b.1,a.2.1 + b.2.1,a.2.2 + b.2.2)) acc =
  96       (acc.1 + deposits16 pool token key rs,acc.2.1 + debits16 pool token key rs,
  97         acc.2.2 + credits16 pool token key rs) := by
  98     induction rs generalizing acc with
  99     | nil => simp [deposits16,debits16,credits16]
 100     | cons r rs ih =>
 101       simp only [List.foldl_cons,ih]
 102       simp [deposits16,debits16,credits16,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
 103   simpa only [totals4,Nat.zero_add] using aux rs (0,0,0)
 104
 105 theorem zero_dw16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1)
 106     (zero : ∀ r ∈ rs, (contribution4 pool token key r).1 = 0 ∧
 107       (contribution4 pool token key r).2.1 = 0) :
 108     deposits16 pool token key rs = 0 ∧ debits16 pool token key rs = 0 := by
 109   induction rs with
 110   | nil => exact ⟨rfl,rfl⟩
 111   | cons r rs ih =>
 112     have one := zero r List.mem_cons_self
 113     have rest := ih (fun r mem => zero r (List.mem_cons_of_mem _ mem))
 114     constructor
 115     · change (contribution4 pool token key r).1 + deposits16 pool token key rs = 0
 116       omega
 117     · change (contribution4 pool token key r).2.1 + debits16 pool token key rs = 0
 118       omega
 119
 120 /-- Both root cases, with CONFIG supplying the initial domain and deriving
 121 the successor custody/live facts. (A) uses the computed endpoint, (B) the
 122 nested effective cut. Every hypothesis is operational or a named adopted /
 123 pending primitive row; no amount equation is an input. -/
 124 theorem root_accounting16
 125     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 126     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 127     (r : ObservedRoot13) (rs : List Receipt1)
 128     (source : Root13 pool token mint pda key initial r.1 r.2) (success : r.1.RootSuccess)
 129     (evidence : AmountEvidence16 pool system token mint pda key initial r.1 rs)
 130     (entry : custodyConfigurationBytes (r.1.pre key) = custodyConfigurationBytes initial)
 131     (live : Live11 (r.1.pre key)) :
 132     custodyConfigurationBytes (r.1.post key) = custodyConfigurationBytes initial ∧
 133     Live11 (r.1.post key) ∧ Balance4 pool token key r.1.pre r.1.post rs := by
 134   have config := root_split13 pool token mint pda key initial initialization canonical r.1 r.2 source success entry live
 135   refine ⟨config.1,config.2.1,ledgerValue3 (r.1.pre key),ledgerValue3 (r.1.post key),
 136     custody_amount16 token mint pda initial _ initialization entry live,
 137     custody_amount16 token mint pda initial _ initialization config.1 config.2.1,?_⟩
 138   rw [totals_eq16]
 139   cases evidence with
 140   | pool u s v w arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy accounts data out systemId poolDistinct systemDistinct entryOwner computed domain =>
 141     obtain ⟨equation,zero⟩ := pool_root_accounting16 u s v w pool system token mint pda key initial
 142       arithmetic init spl foreign writeFrame readonly builders eqRow metas signedCopy unsignedCopy r.1 accounts data out
 143       initialization entry live systemId poolDistinct systemDistinct entryOwner computed success domain
 144     simp only at *
 145     omega
 146   | nonPool writes exec validator complete spl domain current foreign rules =>
 147     have result := nonPool_accounting16 writes exec pool token pda key initial initialization.1 ⟨mint,initialization⟩ canonical
 148       spl r.1 (complete.1.symm ▸ complete.2) domain current [] rules foreign (by simp) entry live
 149     have zero := zero_dw16 pool token key _ (fun r mem => ⟨(result.2.2.2 r mem).1,(result.2.2.2 r mem).2.1⟩)
 150     simp only at *
 151     omega
 152
 153 /-- Arithmetic projection of the existing Balance4 witnesses. -/
 154 theorem balance_equation16 (pool token key : solana_pubkey.Pubkey)
 155     (b a : PhysicalAccountState) (rs : List Receipt1) (h : Balance4 pool token key b a rs) :
 156     ledgerValue3 (a key) + debits16 pool token key rs =
 157       ledgerValue3 (b key) + deposits16 pool token key rs + credits16 pool token key rs := by
 158   obtain ⟨x,y,before,after,equation⟩ := h
 159   rw [totals_eq16] at equation
 160   simpa only [ledgerValue3,before,after,Option.getD_some] using equation
 161
 162 /-- Ordered root induction, including empty transactions and repeated keys. -/
 163 theorem roots_accounting16
 164     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 165     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 166     (roots : List ObservedRoot13) (rss : List (List Receipt1))
 167     (source : ∀ r ∈ roots, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess)
 168     (evidence : List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) roots rss)
 169     (b a : PhysicalAccountState) (thread : Thread21 (roots.map Prod.fst) b a)
 170     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 171     custodyConfigurationBytes (a key) = custodyConfigurationBytes initial ∧ Live11 (a key) ∧
 172     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) roots rss ∧
 173     ledgerValue3 (a key) + debits16 pool token key rss.flatten =
 174       ledgerValue3 (b key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
 175   induction evidence generalizing b a with
 176   | nil =>
 177     cases thread
 178     exact ⟨entry,live,.nil,by simp [debits16,deposits16,credits16]⟩
 179   | @cons r rs roots rss one tail ih =>
 180     cases thread with
 181     | cons _ _ _ _ first rest =>
 182       have thisSource := source r List.mem_cons_self
 183       have result := root_accounting16 pool system token mint pda key initial initialization canonical r rs thisSource.1 thisSource.2 one
 184         (by rw [first]; exact entry) (by rw [first]; exact live)
 185       have later := ih (fun r mem => source r (List.mem_cons_of_mem _ mem)) r.1.post a rest result.1 result.2.1
 186       refine ⟨later.1,later.2.1,.cons result.2.2 later.2.2.1,?_⟩
 187       have equation := balance_equation16 pool token key _ _ rs result.2.2
 188       have begin := congrArg (fun st => ledgerValue3 (st key)) first
 189       simp only [List.flatten_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
 190       omega
 191
 192 /-- Complete amount evidence is positional, just like CONFIG's observations. -/
 193 def TransactionEvidence16 (pool system token mint pda key : solana_pubkey.Pubkey)
 194     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
 195   List.Forall₂ (fun r rs => AmountEvidence16 pool system token mint pda key initial r.1 rs) t.2 rss
 196
 197 /-- Transaction preprocessing changes no selected Token data. This is the
 198 raw owner/data preprocess13 contract, not before=entry or a balance premise. -/
 199 theorem preprocessing_amount16 (system token key : solana_pubkey.Pubkey) (t : Transaction21)
 200     (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
 201     (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
 202     ledgerValue3 (t.entry key) = ledgerValue3 (t.before key) := by
 203   obtain ⟨sameOwner,bytes | nonce⟩ := preprocess.2 key
 204   · exact data_ledger16 _ _ (Prod.ext sameOwner bytes)
 205   · exact False.elim (distinct (owner.symm.trans nonce))
 206
 207 /-- One actual committed transaction: raw observations at both endpoints,
 208 root balances, and A_post + W = A_pre + D + U without truncated subtraction. -/
 209 theorem committed_transaction16
 210     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 211     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 212     (distinct : token ≠ system) (t : ObservedTransaction13) (rss : List (List Receipt1))
 213     (source : CommittedTrace13 pool system token mint pda key initial t)
 214     (evidence : TransactionEvidence16 pool system token mint pda key initial t rss)
 215     (entry : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial)
 216     (live : Live11 (t.1.before key)) :
 217     custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧ Live11 (t.1.after key) ∧
 218     List.Forall₂ (fun r rs => Balance4 pool token key r.1.pre r.1.post rs) t.2 rss ∧
 219     Balance4 pool token key t.1.before t.1.after rss.flatten := by
 220   obtain ⟨committed,roots,thread,rootSource,preprocess⟩ := source
 221   have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 222   have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
 223   have preAmount := preprocessing_amount16 system token key t.1 preprocess distinct owner
 224   have preLive : Live11 (t.1.entry key) := by unfold Live11; rw [pre.2]; exact live
 225   rw [roots] at thread
 226   have result := roots_accounting16 pool system token mint pda key initial initialization canonical t.2 rss rootSource evidence
 227     t.1.entry t.1.tentative thread (pre.1.trans entry) preLive
 228   have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
 229   rw [← endpoint] at result
 230   refine ⟨result.1,result.2.1,result.2.2.1,ledgerValue3 (t.1.before key),ledgerValue3 (t.1.after key),
 231     custody_amount16 token mint pda initial _ initialization entry live,
 232     custody_amount16 token mint pda initial _ initialization result.1 result.2.1,?_⟩
 233   rw [totals_eq16]
 234   rw [preAmount] at result
 235   exact result.2.2.2
 236
 237 theorem accounting_transactions16
 238     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 239     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 240     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 241     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 242     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 243     (b a : PhysicalAccountState) (thread : Transactions13 ts b a)
 244     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial) (live : Live11 (b key)) :
 245     transactionBalances4 pool token key ts observations := by
 246   induction evidence generalizing b a with
 247   | nil => trivial
 248   | @cons t rss ts observations one tail ih =>
 249     obtain ⟨first,rest⟩ := thread
 250     have result := committed_transaction16 pool system token mint pda key initial initialization canonical distinct t rss
 251       (source t List.mem_cons_self) one (by rw [first]; exact entry) (by rw [first]; exact live)
 252     refine ⟨?_,result.2.2.1,result.2.2.2,?_⟩
 253     · exact List.Forall₂.length_eq one |>.symm
 254     · exact ih (fun t mem => source t (List.mem_cons_of_mem _ mem)) t.1.after a rest result.1 result.2.1
 255
 256 /-- Principal round-16 theorem: CONFIG's accepted finite committed sequence
 257 supplies custody at every boundary; each positional transaction now has its
 258 own exact D/W/U equation and each root its hybrid balance. This adds no
 259 aggregate security/composition or deployment claim. -/
 260 theorem per_committed_transaction16
 261     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 262     (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
 263     (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
 264     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 265     (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
 266     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 267     (postInitialization : before key = initial) :
 268     (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
 269     transactionBalances4 pool token key ts observations := by
 270   have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 271     ts source before after thread postInitialization
 272   exact ⟨config.2.2.2,accounting_transactions16 pool system token mint pda key initial initialization canonical distinct
 273     ts observations source evidence before after thread (by rw [postInitialization])
 274     (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)⟩
 275
 276 set_option pp.fullNames true
 277 set_option pp.piBinderNames true
 278 #check @per_committed_transaction16
 279 #print axioms nonPool_physical_amount16
 280 #print axioms custody_amount16
 281 #print axioms totals_eq16
 282 #print axioms zero_dw16
 283 #print axioms root_accounting16
 284 #print axioms balance_equation16
 285 #print axioms roots_accounting16
 286 #print axioms preprocessing_amount16
 287 #print axioms committed_transaction16
 288 #print axioms accounting_transactions16
 289 #print axioms per_committed_transaction16
 290 end AspisRefine.Pool.VaultCons.Hybrid16
 291 end
```

## docs/research/future-version/lean/refine/AspisVaultRootSequence13.lean
SHA256 `f29306a38ff05b6581bf7a12c5460b549f55b03204667a4cb133fddc1a457428`
```lean
   1 import AspisVaultTerminalConfig8
   2 import AspisVaultPoolHandlers12
   3 import AspisVaultFreezeAuthority11
   4
   5 /-! Round 13: operational root evidence, with no preservation field.
   6 EntryOwner remains named and pending. Conservation and deployment observation
   7 are out of scope. The mint observation list must include all matching-mint
   8 authority updates, including those in Pool roots, not only vault writes. -/
   9 noncomputable section
  10 namespace AspisRefine.Pool.VaultConfig.Sequence13
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  12 open Logged28 Combined30 Faithful31 Primitive3 Split11 Handlers12 NonPool11
  13 open AspisRefine.State.Log5
  14 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  15
  16 /-- The three constructors contain only source equations, runtime contracts,
  17 metadata identity and trace threading. They do not contain byte invariants. -/
  18 inductive Root13 (pool token mint pda key : solana_pubkey.Pubkey)
  19     (initial : account_write.AccountCopyV1) (root : Execution21) (events : List Step11) : Prop where
  20   | terminal
  21     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  22     (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  23     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  24     (createExecute : SignedCopyOneSemantics)
  25     (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
  26     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  27     (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
  28     (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
  29     (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
  30     (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
  31     (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
  32     (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
  33     (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
  34     (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
  35     (invoke : InvocationSemantics) (verifier : InvocationPostState)
  36     (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  37     (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
  38     (execute : SignedCopyTwoSemantics)
  39     (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
  40     (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
  41     (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
  42     (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
  43     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  44     (writePost : WriteDataPostState)
  45     (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
  46     (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
  47       (fun key => (root.pre key).copied_data.deref))
  48     (accounts : Slice solana_account_info.AccountInfo)
  49     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  50     (runtime after : processor.SolanaPoolCpiRuntimeV1)
  51     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  52     (system : solana_pubkey.Pubkey)
  53     (systemId : solana_sdk_ids.system_program.id = .ok system)
  54     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  55     (entryOwner : Primitive3.EntryOwner accounts root)
  56     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  57     (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent
  58       runtime unsigned signed verifier writePost root)
  59     (h : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) : Root13 pool token mint pda key initial root events
  60   | handler
  61     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  62     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  63     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  64     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  65     (builders : SystemBuilders12)
  66     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  67     (system : solana_pubkey.Pubkey)
  68     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  69     (systemId : solana_sdk_ids.system_program.id = .ok system)
  70     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  71     (entryOwner : EntryOwner accounts root)
  72     (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
  73     (kind : Write6.HandlerKind) (otherHandlers : kind ≠ .terminal)
  74     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  75     (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
  76     (source : Write6.SourceLog solana pool accounts kind out) : Root13 pool token mint pda key initial root events
  77   | nonPool
  78     (program : solana_pubkey.Pubkey)
  79     (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
  80     (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
  81     (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 program pool pda events)
  82     (different : program ≠ pool)
  83     (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
  84     (thread : Thread11 events (root.pre key) (root.post key)) :
  85     Root13 pool token mint pda key initial root events
  86
  87 /-- A live state byte forces the legacy prefix to exist. -/
  88 theorem live_size13 (a : account_write.AccountCopyV1) (live : Live11 a) :
  89     109 ≤ a.copied_data.deref.val.length := by
  90   by_contra h
  91   have empty : a.copied_data.deref.val.drop 108 = [] := List.drop_eq_nil_iff.mpr (by omega)
  92   rcases live with h | h <;> simp [stateByte11,empty] at h
  93
  94 /-- Round 8's stronger projection implies both later projections, without
  95 assuming the post-state's length. Its length follows from equality. -/
  96 theorem terminal_split13 (before after : account_write.AccountCopyV1)
  97     (live : Live11 before) (same : configurationBytes after = configurationBytes before) :
  98     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  99     stateByte11 after = stateByte11 before := by
 100   have bs := live_size13 before live
 101   have len := congrArg (fun c => c.2.length) same
 102   simp only [configurationBytes,List.length_append,List.length_take,List.length_drop] at len
 103   have az : 72 ≤ after.copied_data.deref.val.length := by omega
 104   exact configuration_split12 before after (by omega) az same
 105
 106 theorem root_split13 (pool token mint pda key : solana_pubkey.Pubkey)
 107     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 108     (canonical : Canonical11 pool pda) (root : Execution21) (events : List Step11)
 109     (source : Root13 pool token mint pda key initial root events)
 110     (success : root.RootSuccess)
 111     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
 112     (live : Live11 (root.pre key)) :
 113     custodyConfigurationBytes (root.post key) = custodyConfigurationBytes initial ∧
 114     Live11 (root.post key) ∧
 115     (stateByte11 (root.post key) = stateByte11 (root.pre key) ∨
 116       ∃ e ∈ events, FreezeInstruction11 token mint e) := by
 117   have owner : (root.pre key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 118   cases source with
 119   | terminal =>
 120     have same : configurationBytes (root.post key) = configurationBytes (root.pre key) := by
 121       apply Prefix8.terminal_configuration8 (program := pool) (token := token) (vaultKey := key)
 122       all_goals assumption
 123     have split := terminal_split13 _ _ live same
 124     exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
 125   | handler =>
 126     have split : custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
 127         stateByte11 (root.post key) = stateByte11 (root.pre key) := by
 128       apply handler_custody_freeze12 (program := pool) (token := token) (mint := mint)
 129         (pda := pda) (initial := initial)
 130       all_goals assumption
 131     exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
 132   | nonPool program spl runtime origins different ordinary thread =>
 133     exact nonPool_root_split11 program token mint pool pda initial events spl runtime origins
 134       initialization canonical different ordinary _ _ thread entry live
 135
 136 set_option pp.fullNames true
 137 set_option pp.piBinderNames true
 138 #check @root_split13
 139 #print axioms live_size13
 140 #print axioms terminal_split13
 141 #print axioms root_split13
 142 end AspisRefine.Pool.VaultConfig.Sequence13
 143 end
```

## docs/research/future-version/lean/refine/AspisVaultTransactionSequence13.lean
SHA256 `b66f3312df809b24daf39ea12024d92e69839b453bc554e5b5e38a303a14ed66`
```lean
   1 import AspisVaultCommittedRoots13
   2
   3 /-! Round 13. Conditional composition over actual transaction endpoints.
   4 EntryOwner (inside Root13) and RuntimeAtomic6 remain named and pending.
   5 Conservation and the deployment observation are out of scope. -/
   6 noncomputable section
   7 namespace AspisX2
   8 open Aeneas Aeneas.Std AspisRefine.Payment
   9
  10 /-- Raw fee/nonce preprocessing projection of RUNTIME-CUSTODY21's complete
  11 validator trace paragraph (quoted in AspisVaultFreezeGap10). Fees affect
  12 lamports; nonce advance may change System-owned data. This is a runtime
  13 CONTRACT hypothesis, not derived from the successful-root endpoint rows.
  14 It mentions neither custodyConfigurationBytes nor the vault state byte.
  15 Physical validator linkage remains required, including nonce owner checking. -/
  16 def _root_.AspisContracts.RUNTIME_CUSTODY21.preprocess13
  17     (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  18   solana_sdk_ids.system_program.id = .ok system ∧
  19   ∀ key, (t.entry key).copied_owner = (t.before key).copied_owner ∧
  20     ((t.entry key).copied_data = (t.before key).copied_data ∨
  21       (t.before key).copied_owner = system)
  22 end AspisX2
  23
  24 namespace AspisRefine.Pool.VaultConfig.Sequence13
  25 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11 Handlers12 NonPool11
  26
  27 abbrev ObservedTransaction13 := Transaction21 × List ObservedRoot13
  28
  29 def transactionEvents13 (ts : List ObservedTransaction13) : List Step11 :=
  30   ts.flatMap (fun t => rootEvents13 t.2)
  31
  32 /-- Ordered physical endpoints, including empty transactions and empty runs. -/
  33 def Transactions13 : List ObservedTransaction13 → PhysicalAccountState → PhysicalAccountState → Prop
  34   | [], before, after => before = after
  35   | t :: ts, before, after => t.1.before = before ∧ Transactions13 ts t.1.after after
  36
  37 /-- Operational evidence only, expanded explicitly in the round-13 record.
  38 No custody, state-byte or mint-authority preservation field is stored. -/
  39 def CommittedTrace13 (pool system token mint pda key : solana_pubkey.Pubkey)
  40     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  41   t.1.committed = true ∧
  42   t.1.instructions = t.2.map Prod.fst ∧
  43   Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  44   (∀ r ∈ t.2, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess) ∧
  45   AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1
  46
  47 def TransactionResult13 (token mint key : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  49   custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial ∧
  50   custodyConfigurationBytes (t.1.entry key) = custodyConfigurationBytes initial ∧
  51   custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧
  52   (stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
  53     ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e) ∧
  54   (∀ r ∈ t.2, RootResult13 token mint initial key r)
  55
  56 theorem preprocessing_split13 (system token key : solana_pubkey.Pubkey)
  57     (t : Transaction21) (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
  58     (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
  59     custodyConfigurationBytes (t.entry key) = custodyConfigurationBytes (t.before key) ∧
  60     stateByte11 (t.entry key) = stateByte11 (t.before key) := by
  61   obtain ⟨own,bytes | nonce⟩ := preprocess.2 key
  62   · exact same_data_split12 _ _ (Prod.ext own bytes)
  63   · exact False.elim (distinct (owner.symm.trans nonce))
  64
  65 /-- Induction invariant. The final theorem below supplies its initial domain
  66 from round 1's physical post-initialisation image. -/
  67 theorem transactions_fold13 (pool system token mint pda key : solana_pubkey.Pubkey)
  68     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
  70     (ts : List ObservedTransaction13)
  71     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  72     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  73     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  74     (live : Live11 (before key)) :
  75     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
  76     Live11 (after key) ∧
  77     (stateByte11 (after key) = stateByte11 (before key) ∨
  78       ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
  79     (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
  80   induction ts generalizing before after with
  81   | nil =>
  82     change before = after at thread
  83     subst after
  84     exact ⟨entry,live,Or.inl rfl,by simp⟩
  85   | cons t ts ih =>
  86     obtain ⟨first,tail⟩ := thread
  87     obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
  88     have base : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial := by
  89       rw [first]; exact entry
  90     have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst base).trans initialization.1
  91     have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
  92     have alive : Live11 (t.1.entry key) := by
  93       unfold Live11; rw [pre.2,first]; exact live
  94     rw [roots] at rootThread
  95     have result := committed_roots13 pool token mint pda key initial initialization canonical t.2
  96       (fun r mem => (evidence r mem).1) (fun r mem => (evidence r mem).2)
  97       t.1.entry t.1.tentative rootThread (pre.1.trans base) alive
  98     have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
  99     rw [← endpoint] at result
 100     have localChange : stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
 101         ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e := by
 102       rcases result.2.2.1 with same | freeze
 103       · exact Or.inl (same.trans pre.2)
 104       · exact Or.inr freeze
 105     have rest := ih (fun x mem => source x (List.mem_cons_of_mem _ mem))
 106       t.1.after after tail result.1 result.2.1
 107     refine ⟨rest.1,rest.2.1,?_,?_⟩
 108     · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
 109       · rcases localChange with unchanged | ⟨e,mem,freeze⟩
 110         · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
 111         · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
 112       · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
 113     · intro x mem
 114       rcases List.mem_cons.mp mem with eq | later
 115       · subst x
 116         exact ⟨base,pre.1.trans base,result.1,localChange,result.2.2.2⟩
 117       · exact rest.2.2.2 x later
 118
 119 /-- THE committed-sequence composition: custody at every transaction and root
 120 boundary is initial custody, and every changed root/transaction/final state
 121 has a mint-authorised Freeze/Thaw witness in that very interval. -/
 122 theorem committed_sequence13 (pool system token mint pda key : solana_pubkey.Pubkey)
 123     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 124     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 125     (ts : List ObservedTransaction13)
 126     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 127     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 128     (postInitialization : before key = initial) :
 129     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 130     Live11 (after key) ∧
 131     (stateByte11 (after key) = stateByte11 initial ∨
 132       ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
 133     (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
 134   have result := transactions_fold13 pool system token mint pda key initial initialization canonical distinct
 135     ts source before after thread (by rw [postInitialization])
 136     (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
 137   simpa only [postInitialization] using result
 138
 139 /-- Initial None is propagated through ONE complete matching-mint history,
 140 including Pool-root mint observations, by the unchanged SPL row from round 11.
 141 Neither per-root None nor per-transaction None is a hypothesis. -/
 142 theorem committed_sequence_initial_none13 (pool system token mint pda key : solana_pubkey.Pubkey)
 143     (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 144     (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 145     (ts : List ObservedTransaction13)
 146     (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 147     (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 148     (postInitialization : before key = initial)
 149     (mintAfter : Step11 → Option solana_pubkey.Pubkey)
 150     (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (transactionEvents13 ts) mintAfter)
 151     (mintHistory : MintHistory11 mintAfter (transactionEvents13 ts) none) :
 152     custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 153     stateByte11 (after key) = stateByte11 initial ∧
 154     (∀ t ∈ ts, TransactionResult13 token mint key initial t ∧
 155       stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∧
 156       ∀ r ∈ t.2, stateByte11 (r.1.post key) = stateByte11 (r.1.pre key)) := by
 157   have result := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 158     ts source before after thread postInitialization
 159   have noneAt := mint_none_persists11 (transactionEvents13 ts) mintAfter splMint mintHistory
 160   have noFreeze : ∀ e ∈ transactionEvents13 ts, ¬ FreezeInstruction11 token mint e :=
 161     fun e mem => freeze_none11 token mint e (noneAt e mem)
 162   have member (t : ObservedTransaction13) (ht : t ∈ ts) (e : Step11) (he : e ∈ rootEvents13 t.2) :
 163       e ∈ transactionEvents13 ts := List.mem_flatMap.mpr ⟨t,ht,he⟩
 164   refine ⟨result.1,?_,?_⟩
 165   · rcases result.2.2.1 with same | ⟨e,mem,freeze⟩
 166     · exact same
 167     · exact False.elim (noFreeze e mem freeze)
 168   · intro t ht
 169     have tx := result.2.2.2 t ht
 170     refine ⟨tx,?_,?_⟩
 171     · rcases tx.2.2.2.1 with same | ⟨e,mem,freeze⟩
 172       · exact same
 173       · exact False.elim (noFreeze e (member t ht e mem) freeze)
 174     · intro r hr
 175       rcases (tx.2.2.2.2 r hr).2.2 with same | ⟨e,mem,freeze⟩
 176       · exact same
 177       · exact False.elim (noFreeze e (member t ht e (List.mem_flatMap.mpr ⟨r,hr,mem⟩)) freeze)
 178
 179 /-- Failed transactions have only the separate, named PENDING RuntimeAtomic6
 180 case. No successful-root row is used to infer rollback. -/
 181 theorem failed_transaction13 (t : Transaction21)
 182     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false)
 183     (key : solana_pubkey.Pubkey) :
 184     custodyConfigurationBytes (t.after key) = custodyConfigurationBytes (t.before key) ∧
 185     stateByte11 (t.after key) = stateByte11 (t.before key) :=
 186   failed_custody_freeze12 t runtimeAtomic6 failed key
 187
 188 set_option pp.fullNames true
 189 set_option pp.piBinderNames true
 190 #check @committed_sequence13
 191 #check @committed_sequence_initial_none13
 192 #check @failed_transaction13
 193 #print axioms preprocessing_split13
 194 #print axioms transactions_fold13
 195 #print axioms committed_sequence13
 196 #print axioms committed_sequence_initial_none13
 197 #print axioms failed_transaction13
 198 end AspisRefine.Pool.VaultConfig.Sequence13
 199 end
```

## docs/research/future-version/lean/refine/AspisVaultNonPoolAccounting16.lean
SHA256 `9acb3e2f123034dba29d3af662c866a2620e21ef35863cb33206eb49672475de`
```lean
   1 import AspisVaultAmountClassification4
   2 import RuntimePoolNestedOutcome15
   3 import RuntimeOwnerChange8
   4
   5 /-! Raw projections of the adopted SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   6 rows (round-13 items (i)/(iii)), with the NAMED PENDING nested outcome row.
   7 The input-domain restriction is the unchanged AmountDomain6, not Frozen
   8 coverage. Token scopes are counted once; foreign scopes expand their bodies.
   9 No endpoint amount or per-node custody invariant is a contract premise. -/
  10 noncomputable section
  11 namespace AspisRefine.Pool.VaultCons.Hybrid16
  12 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  13 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  14 attribute [local instance] Classical.propDecidable
  15
  16 /-- Scoped effective receipts. A Token instruction summarizes its complete
  17 callee effect; its implementation writes are not counted again. Failed scopes
  18 suppress all descendants, including forwarded privilege. -/
  19 def scopedReceipts16 (token : solana_pubkey.Pubkey)
  20     (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  21   | .atom _ _ => []
  22   | .seq a b => scopedReceipts16 token ancestors a ++ scopedReceipts16 token ancestors b
  23   | .call ix _ _ _ _ success body => if success then
  24       if ix.program_id = token then [(ix,ancestors)]
  25       else scopedReceipts16 token (ancestors ++ [ix.program_id]) body
  26     else []
  27
  28 def credits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  29   (rs.map (fun r => (contribution4 pool token key r).2.2)).sum
  30
  31 /-- Raw decoder domain of the adopted ordinary-authority branch. The legacy
  32 Token processor recognizes multisig authority accounts by Token ownership and
  33 355-byte length. This is a raw observation, not signer/debit exclusion. -/
  34 def OrdinaryAuthority16 (token pda : solana_pubkey.Pubkey) (b : PhysicalAccountState) : Prop :=
  35   (b pda).copied_owner ≠ token ∨ (b pda).copied_data.deref.val.length ≠ 355
  36
  37 end AspisRefine.Pool.VaultCons.Hybrid16
  38 namespace AspisX2
  39 open Aeneas Aeneas.Std AspisRefine.Payment
  40 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  41 open AspisRefine.Pool.VaultConfig.Split11
  42
  43 /-- Per-call SPL custody projection, on the existing clean live domain.
  44 It is the raw form of custodySplit11: packing retains custody and a live state;
  45 a mutation outside that packing alternative requires owner privilege.
  46 It mentions neither amounts nor conservation. -/
  47 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawCustody16 (pool token pda : solana_pubkey.Pubkey)
  48     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  49     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  50     (success : Bool) : Prop :=
  51   Canonical11 pool pda →
  52   (∃ mint, Initial11 token mint pda initial) →
  53   ∀ key, ix.program_id = token → success = true → Live11 (b key) →
  54     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  55     OrdinaryAuthority16 token pda b →
  56     (PackedEffect11 (b key) (a key) ∧ Live11 (a key)) ∨ pda ∈ signers
  57
  58 /-- Round-13 (i), raw authority validation. An encoded positive debit of the
  59 selected clean account needs its owner signer; no delegate is configured.
  60 RawEffect3 supplies arithmetic separately. This is not debit exclusion. -/
  61 def _root_.AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16 (pool token pda : solana_pubkey.Pubkey)
  62     (initial : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  63     (signers : List solana_pubkey.Pubkey) (b : PhysicalAccountState)
  64     (success : Bool) : Prop :=
  65   Canonical11 pool pda →
  66   (∃ mint, Initial11 token mint pda initial) →
  67   ∀ key ancestors op, ix.program_id = token → success = true →
  68     custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  69     OrdinaryAuthority16 token pda b → NonNative3 token (b key) →
  70     instructionOp3 (ix,ancestors) = some op →
  71     0 < (movement3 key op).2 → pda ∈ signers
  72
  73 /-- Adopted owner-only DATA frame at the current executing program.
  74 Owner reassignment is governed separately by NAMED PENDING RuntimeOwnerChange8. -/
  75 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16
  76     (current token : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Prop :=
  77   ∀ key, (b key).copied_owner = token → current ≠ token →
  78     (a key).copied_data = (b key).copied_data
  79
  80 /-- Canonical PDA privilege originates under a Pool ancestor; forwarding is
  81 retained. Canonical11 is supplied by the principal theorem's target domain. -/
  82 def _root_.AspisContracts.RUNTIME_CUSTODY21.rawOrigin16
  83     (pool pda : solana_pubkey.Pubkey) (ancestors signers : List solana_pubkey.Pubkey) : Prop :=
  84   pda ∈ signers → pool ∈ ancestors
  85
  86 end AspisX2
  87 namespace AspisRefine.Pool.VaultCons.Hybrid16
  88 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  89 open AspisRefine.Pool.VaultConfig.Split11 Trace6 Hybrid15
  90
  91 attribute [local instance] Classical.propDecidable
  92
  93 abbrev TokenCustody16 := AspisContracts.SPL_LEGACY_EXEC21.rawCustody16
  94 abbrev TokenAuthority16 := AspisContracts.SPL_LEGACY_EXEC21.rawAuthority16
  95
  96 /-- Recursive raw projections at the SAME nodes as Raw6. Atoms use the
  97 current executing program, not the top-level program. The origin clause is
  98 round-13 (iii), including forwarding through arbitrary descendants. The
  99 nested clause uses observed deployed heights and the named pending row.
 100 Raw6 retains all raw bodies, including tentative failed bodies; these
 101 projections recurse only through surviving foreign scopes used by the fold. -/
 102 def RawRules16 (pool token pda : solana_pubkey.Pubkey)
 103     (initial : account_write.AccountCopyV1)
 104     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey) :
 105     Execution21 → Prop
 106   | .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 current token b a ∧
 107       (∀ key, (a key).copied_owner ≠ (b key).copied_owner →
 108         ∃ writable : Bool, AspisContracts.RuntimeOwnerChange8 current (b key).copied_owner
 109           writable (b key).copied_data.deref.val)
 110   | .seq a b => RawRules16 pool token pda initial current ancestors a ∧
 111       RawRules16 pool token pda initial current ancestors b
 112   | .call ix infos signers b a success body =>
 113       (ix.program_id = token → success = true → OrdinaryAuthority16 token pda b) ∧
 114       TokenCustody16 pool token pda initial ix signers b a success ∧
 115       TokenAuthority16 pool token pda initial ix signers b success ∧
 116       AspisContracts.RUNTIME_CUSTODY21.rawOrigin16 pool pda ancestors signers ∧
 117       (ix.program_id = pool → ∃ height top,
 118         processor.runtime_stack_height_v1 = .ok height ∧
 119         solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧
 120         AspisContracts.RuntimePoolNestedOutcome15 pool height top
 121           (.call ix infos signers b a success body)) ∧
 122       (success = true → ix.program_id ≠ token → ix.program_id ≠ pool →
 123         RawRules16 pool token pda initial ix.program_id (ancestors ++ [ix.program_id]) body)
 124
 125 /-- Pure decoder accounting on the prefix-corrected domain. A surviving
 126 unsigned Token scope has no numeric debit, D or W, and its credit is U.
 127 A deleted account cannot satisfy the separate packed-custody alternative. -/
 128 theorem unsigned_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 129     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 130     (program : r.1.program_id = token) (noPool : pool ∉ r.2)
 131     (decoded : instructionOp3 r = some op) (effect : RawEffect3 op key b a)
 132     (noDebit : (movement3 key op).2 = 0) :
 133     ledgerValue3 a = ledgerValue3 b + (contribution4 pool token key r).2.2 ∧
 134     (contribution4 pool token key r).1 = 0 ∧
 135     (contribution4 pool token key r).2.1 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 136   have accounting := movement_accounting4 pool token key r op program decoded
 137   have raw := effect_ledger3 op key b a effect
 138   have d : (contribution4 pool token key r).1 = 0 := by
 139     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 140   have w : (contribution4 pool token key r).2.1 = 0 := by
 141     cases op <;> simp [contribution4,decodedFlow4,decoded,program,noPool] <;> split_ifs <;> rfl
 142   exact ⟨by omega,d,w,by omega⟩
 143
 144 /-- Full non-Pool effective-tree accounting. Custody is proved along the
 145 scoped induction, not assumed at raw predecessors. Nested Pool frames use
 146 nested_effective_identity15; successful Token scopes use the SAME exec as
 147 Raw6 and amountEffect3. U is an explicit receipt sum, never a residual. -/
 148 theorem nonPool_accounting16 (writes : Writes6) (exec : Exec6)
 149     (pool token pda key : solana_pubkey.Pubkey)
 150     (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
 151     (initialization : ∃ mint, Initial11 token mint pda initial)
 152     (canonical : Canonical11 pool pda)
 153     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 154     (e : Execution21) (valid : Raw6 writes exec e)
 155     (domain : AmountDomain6 token key e)
 156     (current : solana_pubkey.Pubkey) (ancestors : List solana_pubkey.Pubkey)
 157     (rules : RawRules16 pool token pda initial current ancestors e)
 158     (foreign : current ≠ token) (noPool : pool ∉ ancestors)
 159     (entry : custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial)
 160     (live : Live11 (e.pre key)) :
 161     custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
 162     Live11 (e.post key) ∧
 163     ledgerValue3 (e.post key) = ledgerValue3 (e.pre key) +
 164       credits16 pool token key (scopedReceipts16 token ancestors e) ∧
 165     (∀ r ∈ scopedReceipts16 token ancestors e,
 166       (contribution4 pool token key r).1 = 0 ∧
 167       (contribution4 pool token key r).2.1 = 0 ∧
 168       ∃ op, instructionOp3 r = some op ∧ unmatchedDebit4 pool key r op = 0) := by
 169   induction e generalizing current ancestors with
 170   | atom b a =>
 171     have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
 172     have bytes := rules.1 key own foreign
 173     have owner : (a key).copied_owner = (b key).copied_owner := by
 174       by_contra changed
 175       obtain ⟨writable,row⟩ := rules.2 key changed
 176       exact foreign (row.1.trans own)
 177     have custody : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
 178       simp only [custodyConfigurationBytes,owner,bytes]
 179     have state : stateByte11 (a key) = stateByte11 (b key) := by simp only [stateByte11,bytes]
 180     refine ⟨custody.trans entry,?_,?_,?_⟩
 181     · change Live11 (a key)
 182       change Live11 (b key) at live
 183       unfold Live11 at *; rw [state]; exact live
 184     · change ledgerValue3 (a key) = ledgerValue3 (b key) + 0
 185       simp only [Nat.add_zero,ledgerValue3,vaultAmount1,bytes]
 186     · simp [scopedReceipts16]
 187   | seq a b ia ib =>
 188     have first := ia valid.1 domain.1 current ancestors rules.1 foreign noPool entry live
 189     have second := ib valid.2.1 domain.2 current ancestors rules.2 foreign noPool
 190       (valid.2.2 ▸ first.1) (valid.2.2 ▸ first.2.1)
 191     refine ⟨second.1,second.2.1,?_,?_⟩
 192     · have thread := congrArg (fun s => ledgerValue3 (s key)) valid.2.2
 193       simp only [Execution21.pre,Execution21.post,scopedReceipts16,credits16,List.map_append,List.sum_append] at *
 194       omega
 195     · intro r mem
 196       rcases List.mem_append.mp mem with ha | hb
 197       · exact first.2.2.2 r ha
 198       · exact second.2.2.2 r hb
 199   | call ix infos signers b a success body ih =>
 200     obtain ⟨ordinary,custody,authority,origin,nested,bodyRules⟩ := rules
 201     by_cases isPool : ix.program_id = pool
 202     · obtain ⟨height,top,stack,constant,nonTop,outcome⟩ := nested isPool
 203       have failed := (nested_effective_identity15 pool height top stack constant nonTop ix isPool
 204         infos signers b a success body outcome [] ancestors).1
 205       subst success
 206       exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 207     · cases success with
 208       | false =>
 209         exact ⟨entry,live,by simp [Execution21.pre,Execution21.post,scopedReceipts16,credits16],by simp [scopedReceipts16]⟩
 210       | true =>
 211         have absent : pda ∉ signers := fun signed => noPool (origin signed)
 212         by_cases isToken : ix.program_id = token
 213         · have packed := custody canonical initialization key isToken rfl live entry (ordinary isToken rfl)
 214           rcases packed with packed | signed
 215           · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key isToken (domain.1 isToken) valid.1
 216             have zero : (movement3 key op).2 = 0 := by
 217               by_contra h
 218               exact absent (authority canonical initialization key ancestors op isToken rfl entry (ordinary isToken rfl) (domain.1 isToken) decoded (by omega))
 219             obtain ⟨equation,d,w,x⟩ := unsigned_ledger16 pool token key (ix,ancestors) op
 220               (b key) (a key) isToken noPool decoded effect zero
 221             refine ⟨(packed_effect_custody11 _ _ packed.1).trans entry,packed.2,?_,?_⟩
 222             · simpa [Execution21.pre,Execution21.post,scopedReceipts16,isToken,credits16] using equation
 223             · intro r mem
 224               have equal : r = (ix,ancestors) := by simpa [scopedReceipts16,isToken] using mem
 225               subst r
 226               exact ⟨d,w,op,decoded,x⟩
 227           · exact False.elim (absent signed)
 228         · have nextNoPool : pool ∉ ancestors ++ [ix.program_id] := by simp [noPool,Ne.symm isPool]
 229           have childEntry : custodyConfigurationBytes (body.pre key) = custodyConfigurationBytes initial := by
 230             rw [valid.2.2.1]; exact entry
 231           have childLive : Live11 (body.pre key) := by rw [valid.2.2.1]; exact live
 232           have child := ih valid.2.1 domain.2 ix.program_id (ancestors ++ [ix.program_id])
 233             (bodyRules rfl isToken isPool) isToken nextNoPool childEntry childLive
 234           rw [valid.2.2.1,valid.2.2.2] at child
 235           simpa only [Execution21.pre,Execution21.post,ite_true,scopedReceipts16,if_neg isToken] using child
 236
 237 #print axioms unsigned_ledger16
 238 #print axioms nonPool_accounting16
 239 end AspisRefine.Pool.VaultCons.Hybrid16
 240 end
```

## docs/research/future-version/lean/refine/AspisVaultRootAccounting16.lean
SHA256 `5045d5c1a04ad6a565423dc3bf1e21a26c7bdc03e01e8b19dafd2666818c52c9`
```lean
   1 import AspisVaultPoolAccounting16
   2
   3 /-! Round 16 endpoint specialization. ComputedRoot16 stores only emitted
   4 source equations and the unchanged named endpoint contracts, never a balance
   5 or preservation conclusion. EntryOwner remains NAMED PENDING. -/
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultCons.Hybrid16
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   9 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  10 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  11 open AspisRefine.State.Log5
  12 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  13
  14 inductive ComputedRoot16 (pool : solana_pubkey.Pubkey) (root : Execution21)
  15     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  16     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  17     (out : List (Entry processor.SolanaPoolCpiRuntimeV1)) : Prop where
  18   | terminal (slot : U64) (rent : solana_rent.Rent) (runtime after : processor.SolanaPoolCpiRuntimeV1)
  19       (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent runtime u s v w root)
  20       (computed : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
  21       ComputedRoot16 pool root u s v w accounts data out
  22   | handler (kind : Write6.HandlerKind) (other : kind ≠ .terminal)
  23       (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
  24       (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
  25       (source : Write6.SourceLog solana pool accounts kind out) :
  26       ComputedRoot16 pool root u s v w accounts data out
  27
  28 theorem computed_source16
  29     (pool : solana_pubkey.Pubkey) (root : Execution21)
  30     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  31     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  32     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  33     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  34     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  35     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  36     (evidence : ComputedRoot16 pool root u s v w accounts data out)
  37     (success : root.RootSuccess) :
  38     (∃ kind, Write6.SourceLog solana pool accounts kind out) ∧ GoodEntries16 out ∧
  39       root.post = fold u s v w root.pre out := by
  40   cases evidence with
  41   | terminal slot rent runtime after faithful computed =>
  42     exact ⟨⟨.terminal,.terminal data slot rent runtime after out computed⟩,
  43       terminal_shape16 metas signedCopy pool accounts data slot rent runtime after out computed,
  44       faithful success after out computed⟩
  45   | handler kind other faithful computed source =>
  46     refine ⟨⟨kind,source⟩,?_,faithful success out computed⟩
  47     cases source with
  48     | «initialize» d rent r after log h => exact initialize_shape16 solana _ _ _ _ _ _ _ h
  49     | checkpoint d rent r after log h => exact checkpoint_shape16 solana _ _ _ _ _ _ _ h
  50     | deposit d rent r after log h => exact deposit_shape16 unsignedCopy _ _ _ _ _ _ _ h
  51     | terminal => exact False.elim (other rfl)
  52
  53 /-- (A): the root's D/W equation follows from the adopted endpoint and its
  54 actual computed source log. All WRITE exclusions are proved from source;
  55 primitive custody/liveness and amount states are threaded by the fold proof.
  56 No raw child translation or RuntimeCpiExact13 is an input. -/
  57 theorem pool_root_accounting16
  58     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  59     (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  60     (arithmetic : PoolArithmetic16 token u s) (init : ExistingInit16 u s)
  61     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  62     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  63     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  64     (readonly : Readonly16 v) (builders : SystemBuilders12)
  65     (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  66     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  67     (signedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  68     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  69     (root : Execution21) (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  70     (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
  71     (initialization : Initial11 token mint pda initial)
  72     (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
  73     (live : Live11 (root.pre key))
  74     (systemId : solana_sdk_ids.system_program.id = .ok system)
  75     (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
  76     (entryOwner : Primitive3.EntryOwner accounts root)
  77     (computed : ComputedRoot16 pool root u s v w accounts data out)
  78     (success : root.RootSuccess)
  79     (domain : PoolDomain16 u s v w token key root.pre out) :
  80     ledgerValue3 (root.post key) + debits16 pool token key (computedReceipts16 pool out) =
  81       ledgerValue3 (root.pre key) + deposits16 pool token key (computedReceipts16 pool out) ∧
  82     credits16 pool token key (computedReceipts16 pool out) = 0 := by
  83   obtain ⟨⟨kind,source⟩,shape,endpoint⟩ := computed_source16 pool root u s v w accounts data out
  84     metas signedCopy unsignedCopy computed success
  85   have excluded a lo hi bytes ans (mem : Entry.WRITE a lo hi bytes ans ∈ out) : a.key ≠ key :=
  86     Write6.every_write_ne_vault eqRow solana pool system token key accounts kind out systemId source root entryOwner
  87       ((congrArg Prod.fst entry).trans initialization.1) poolDistinct systemDistinct a lo hi bytes ans mem
  88   have result := pool_fold_accounting16 u s v w pool token mint pda key arithmetic init spl foreign writeFrame readonly
  89     builders initial initialization root.pre out entry live shape domain excluded
  90   rw [endpoint]
  91   exact result.2.2
  92
  93 #print axioms computed_source16
  94 #print axioms pool_root_accounting16
  95 end AspisRefine.Pool.VaultCons.Hybrid16
  96 end
```

## docs/research/future-version/lean/refine/AspisVaultPoolArithmetic16.lean
SHA256 `b93a6356d692a7fdcf145e70208acd80ccb2a4ffb4acacbdcdabed76fa1bc28c`
```lean
   1 import AspisVaultNoTransferSource16
   2 import AspisVaultNonPoolAccounting16
   3
   4 /-! Round-16 primitive arithmetic, using the same unsigned/signed functions as
   5 Faithful31.fold. SPL amountEffect3 is specialized at successful actual runtime
   6 boundaries; the raw InitializeAccount3 and readonly frames are projections of
   7 the adopted full SPL/runtime semantics, not balance assumptions. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14
  15 def unsignedExec16 (u : InvocationPostState) (infos : Slice solana_account_info.AccountInfo) : Exec6 :=
  16   fun ix b => if solana_program.program.invoke ix infos = .ok (.Ok ()) then some (u ix infos b) else none
  17
  18 def signedExec16 (s : SignedInvocationPostState) (infos : Slice solana_account_info.AccountInfo)
  19     (seeds : Slice (Slice (Slice U8))) : Exec6 :=
  20   fun ix b => if solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) then some (s ix infos seeds b) else none
  21
  22 end AspisRefine.Pool.VaultCons.Hybrid16
  23 namespace AspisX2
  24 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
  25 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  26 open AspisRefine.Pool.VaultConfig.Split11
  27
  28 /-- Full adopted SPL amount row at the actual successful invoke boundary.
  29 Its content is exactly amountEffect3, with no source shape or fold equation. -/
  30 def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16 (token : solana_pubkey.Pubkey)
  31     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  32   (∀ infos, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (unsignedExec16 u infos) token) ∧
  33   (∀ infos seeds, AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 (signedExec16 s infos seeds) token)
  34
  35 /-- Existing initialized accounts cannot be reinitialized by opcode 18.
  36 Rejected CPI has no effective owner/data mutation. No amount equation occurs. -/
  37 def _root_.AspisContracts.SPL_LEGACY_EXEC21.existingInit16 (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  38   ∀ token mint pda initial, Initial11 token mint pda initial →
  39   ∀ ix b key, ix.program_id = token → ix.data.slice.val.head? = some (18#u8) →
  40     Live11 (b key) → custodyConfigurationBytes (b key) = custodyConfigurationBytes initial →
  41     (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
  42     (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key))
  43
  44 /-- Validator writable privilege frame, including rejected calls. -/
  45 def _root_.AspisContracts.RuntimeCpi.readonly16 (v : InvocationPostState) : Prop :=
  46   ∀ ix infos b key, ¬ instructionWritable ix key → v ix infos b key = b key
  47
  48 end AspisX2
  49 namespace AspisRefine.Pool.VaultCons.Hybrid16
  50 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  51 open Logged28 Combined30 Faithful31 Trace6 AspisRefine.Pool.VaultConfig
  52 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  53 attribute [local instance] Classical.propDecidable
  54
  55 abbrev PoolArithmetic16 := AspisContracts.SPL_LEGACY_EXEC21.poolArithmetic16
  56 abbrev ExistingInit16 := AspisContracts.SPL_LEGACY_EXEC21.existingInit16
  57 abbrev Readonly16 := AspisContracts.RuntimeCpi.readonly16
  58
  59 /-- The primitive instruction is literally the source log record's instruction. -/
  60 theorem call_rawEffect16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  61     (token key : solana_pubkey.Pubkey) (arithmetic : PoolArithmetic16 token u s)
  62     (c : CallRecord R) (b : PhysicalAccountState)
  63     (program : (instruction c).program_id = token) (domain : NonNative3 token (b key))
  64     (success : System5.success c) (ancestors : List solana_pubkey.Pubkey) :
  65     ∃ op, instructionOp3 (instruction c,ancestors) = some op ∧
  66       RawEffect3 op key (b key) (poolEffect u s b c key) := by
  67   cases c with
  68   | invoke r a ix infos result =>
  69     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  70     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  71     simp only [unsignedExec16,success,ite_true]
  72     rfl
  73   | invoke_signed r a ix infos seeds result =>
  74     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  75     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  76     simp only [signedExec16,success,ite_true]
  77     rfl
  78   | invoke_copy_v1 r a ix infos index result =>
  79     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  80     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  81     simp only [unsignedExec16,success,ite_true]
  82     rfl
  83   | invoke_copy_two_v1 r a ix infos first second result =>
  84     apply arithmetic.1 infos (ix,ancestors) b _ key program domain
  85     change solana_program.program.invoke ix infos = .ok (.Ok ()) at success
  86     simp only [unsignedExec16,success,ite_true]
  87     rfl
  88   | invoke_signed_copy_v1 r a ix infos seeds index result =>
  89     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  90     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  91     simp only [signedExec16,success,ite_true]
  92     rfl
  93   | invoke_signed_copy_owner_and_account_v1 r a ix infos seeds oi ai result =>
  94     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
  95     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
  96     simp only [signedExec16,success,ite_true]
  97     rfl
  98   | invoke_signed_copy_two_v1 r a ix infos seeds first second result =>
  99     apply arithmetic.2 infos seeds (ix,ancestors) b _ key program domain
 100     change solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()) at success
 101     simp only [signedExec16,success,ite_true]
 102     rfl
 103
 104 /-- Only the existing two source-allowed Token tags can occur. The decoder's
 105 successful result at tag 12 is a transfer; tag 18 is unchanged. -/
 106 theorem allowed_op16 (r : Receipt1) (op : AmountOp3)
 107     (tag : r.1.data.slice.val.head? = some (12#u8) ∨
 108       r.1.data.slice.val.head? = some (18#u8))
 109     (decoded : instructionOp3 r = some op) :
 110     (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged := by
 111   rcases tag with tag | tag
 112   · simp only [instructionOp3,decodedFlow1,fallbackOp3,tag] at decoded
 113     simp at decoded
 114     split_ifs at decoded <;>
 115       cases hs : metaKey1 r.1 0 <;> cases hd : metaKey1 r.1 2 <;>
 116       simp [hs,hd] at decoded
 117     all_goals first
 118       | (subst op; exact Or.inl ⟨_,_,_,rfl⟩)
 119       | contradiction
 120   · have same : instructionOp3 r = some .unchanged := by
 121       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
 122     exact Or.inr (Option.some.inj (decoded.symm.trans same))
 123
 124 /-- No unplanned numeric debit/credit remains in a Pool transfer occurrence.
 125 The existing prefix-corrected D/W terms use the actual encoded instruction. -/
 126 theorem pool_ledger16 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
 127     (op : AmountOp3) (b a : account_write.AccountCopyV1)
 128     (program : r.1.program_id = token) (ancestry : pool ∈ r.2)
 129     (decoded : instructionOp3 r = some op)
 130     (allowed : (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged)
 131     (raw : RawEffect3 op key b a) :
 132     ledgerValue3 a + (contribution4 pool token key r).2.1 =
 133       ledgerValue3 b + (contribution4 pool token key r).1 ∧
 134     (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 135   have accounting := movement_accounting4 pool token key r op program decoded
 136   have equation := effect_ledger3 op key b a raw
 137   have zero : (contribution4 pool token key r).2.2 = 0 ∧ unmatchedDebit4 pool key r op = 0 := by
 138     rcases allowed with ⟨src,dst,n,rfl⟩ | rfl <;>
 139       simp [contribution4,decodedFlow4,decoded,program,ancestry,unmatchedDebit4] <;>
 140       split_ifs <;> simp_all
 141   exact ⟨by omega,zero⟩
 142
 143 /-- No-transfer source helper on the SAME fold primitive. Ownership and all
 144 bytes are retained; this is stronger than erasing the amount bytes. -/
 145 theorem noTransfer_step16 {R : Type}
 146     (u : InvocationPostState) (s : SignedInvocationPostState)
 147     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
 148     (init : ExistingInit16 u s) (builders : SystemBuilders12)
 149     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 150     (initialization : Initial11 token mint pda initial)
 151     (b : PhysicalAccountState) (key : solana_pubkey.Pubkey)
 152     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
 153     (live : Live11 (b key)) (c : CallRecord R) (shape : NoTransferIx16 (instruction c)) :
 154     systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 155   have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
 156   have step (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
 157       (∀ infos, systemConfig5 (u ix infos b key) = systemConfig5 (b key)) ∧
 158       (∀ infos seeds, systemConfig5 (s ix infos seeds b key) = systemConfig5 (b key)) := by
 159     by_cases isToken : ix.program_id = token
 160     · rcases good with system | tag
 161       · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 162         exact False.elim (system_built_not_token a b c d e f g h ix system token initialization.2.1 isToken)
 163       · exact init token mint pda initial initialization ix b key isToken tag live entry
 164     · obtain ⟨up,sp⟩ := foreign token ix b key owner isToken
 165       exact ⟨up,sp⟩
 166   cases c <;> first | exact (step _ shape).1 _ | exact (step _ shape).2 _ _
 167
 168 #print axioms call_rawEffect16
 169 #print axioms allowed_op16
 170 #print axioms pool_ledger16
 171 #print axioms noTransfer_step16
 172 end AspisRefine.Pool.VaultCons.Hybrid16
 173 end
```

## docs/research/future-version/lean/refine/AspisVaultPoolAccounting16.lean
SHA256 `fa589b567246ecf15f16e36ee34554db3e07e5cd4ef685498424ec831d50455a`
```lean
   1 import AspisVaultPoolArithmetic16
   2 import AspisVaultPoolSource16
   3
   4 /-! Round 16: amount accounting on the actual computed Pool log. The amount
   5 contracts constrain the same primitive interpretations as the adopted endpoint.
   6 The domain is explicitly the existing Initialized non-native G1 domain;
   7 Frozen-input extension and physical deployment linkage remain separate. -/
   8 noncomputable section
   9 namespace AspisRefine.Pool.VaultCons.Hybrid16
  10 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  11 open Logged28 Combined30 Faithful31 AspisRefine.Pool.VaultConfig
  12 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  13 attribute [local instance] Classical.propDecidable
  14
  15 def debits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  16   (rs.map (fun r => (contribution4 pool token key r).2.1)).sum
  17
  18 def deposits16 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat :=
  19   (rs.map (fun r => (contribution4 pool token key r).1)).sum
  20
  21 /-- Receipt instructions are computed from the actual source log. System and
  22 InitializeAccount3 contribute zero; only the planned Token transfers survive
  23 numeric accounting. Verifier and WRITE are framed separately, not CPI terms. -/
  24 def computedReceipts16 {R : Type} (pool : solana_pubkey.Pubkey) : List (Entry R) → List Receipt1 :=
  25   List.filterMap (fun e => match e with | .pool c => some (instruction c,[pool]) | _ => none)
  26
  27 /-- Repeats the unchanged G1 caller domain at each actual primitive state.
  28 This contains no effect or amount equation. -/
  29 def PoolDomain16 {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
  30     (v : InvocationPostState) (w : WriteDataPostState) (token key : solana_pubkey.Pubkey) :
  31     PhysicalAccountState → List (Entry R) → Prop
  32   | _, [] => True
  33   | b, e :: es =>
  34       (match e with | .pool c => (instruction c).program_id = token → NonNative3 token (b key) | _ => True) ∧
  35       PoolDomain16 u s v w token key (effect u s v w b e) es
  36
  37 theorem noTransfer_contribution16 (builders : SystemBuilders12)
  38     (pool token key : solana_pubkey.Pubkey)
  39     (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
  40     (ix : solana_instruction.Instruction) (good : NoTransferIx16 ix) :
  41     contribution4 pool token key (ix,[pool]) = (0,0,0) := by
  42   rcases good with built | tag
  43   · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
  44     have ne := system_built_not_token a b c d e f g h ix built token tokenId
  45     simp [contribution4,ne]
  46   · have decoded : instructionOp3 (ix,[pool]) = some .unchanged := by
  47       simp [instructionOp3,decodedFlow1,fallbackOp3,tag]
  48     simp [contribution4,decodedFlow4,decoded]
  49
  50 theorem data_ledger16 (b a : account_write.AccountCopyV1)
  51     (same : systemConfig5 a = systemConfig5 b) : ledgerValue3 a = ledgerValue3 b := by
  52   have bytes : a.copied_data = b.copied_data := congrArg Prod.snd same
  53   simp only [ledgerValue3,vaultAmount1,bytes]
  54
  55 /-- Source-classified fold, not a preservation callback. Every nonzero term
  56 is a successful source-planned Token transfer and uses round 3's full amount
  57 projection. The induction also derives custody/liveness at each fold input. -/
  58 theorem pool_fold_accounting16 {R : Type}
  59     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  60     (pool token mint pda key : solana_pubkey.Pubkey)
  61     (arithmetic : PoolArithmetic16 token u s)
  62     (init : ExistingInit16 u s)
  63     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  64     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  65     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  66     (readonly : Readonly16 v) (builders : SystemBuilders12)
  67     (initial : account_write.AccountCopyV1)
  68     (initialization : Initial11 token mint pda initial)
  69     (b : PhysicalAccountState) (log : List (Entry R))
  70     (entry : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial)
  71     (live : Live11 (b key)) (shape : GoodEntries16 log)
  72     (domain : PoolDomain16 u s v w token key b log)
  73     (excluded : ∀ a lo hi bytes ans, Entry.WRITE a lo hi bytes ans ∈ log → a.key ≠ key) :
  74     custodyConfigurationBytes (fold u s v w b log key) = custodyConfigurationBytes initial ∧
  75     Live11 (fold u s v w b log key) ∧
  76     ledgerValue3 (fold u s v w b log key) + debits16 pool token key (computedReceipts16 pool log) =
  77       ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool log) ∧
  78     credits16 pool token key (computedReceipts16 pool log) = 0 := by
  79   induction log generalizing b with
  80   | nil => exact ⟨entry,live,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
  81   | cons e es ih =>
  82     have good := shape e List.mem_cons_self
  83     have owner : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  84     have one : custodyConfigurationBytes (effect u s v w b e key) = custodyConfigurationBytes (b key) ∧
  85         stateByte11 (effect u s v w b e key) = stateByte11 (b key) ∧
  86         ledgerValue3 (effect u s v w b e key) + debits16 pool token key (computedReceipts16 pool [e]) =
  87           ledgerValue3 (b key) + deposits16 pool token key (computedReceipts16 pool [e]) ∧
  88         credits16 pool token key (computedReceipts16 pool [e]) = 0 := by
  89       cases e with
  90       | pool c =>
  91         rcases good with nt | ⟨safe,success⟩
  92         · have same := noTransfer_step16 u s foreign init builders token mint pda initial initialization b key entry live c nt
  93           have split := same_data_split12 _ _ same
  94           have eq := data_ledger16 _ _ same
  95           have zero := noTransfer_contribution16 builders pool token key initialization.2.1 (instruction c) nt
  96           exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
  97             by simp [computedReceipts16,credits16,zero]⟩
  98         · have split := pool_step12 u s spl foreign builders token mint pda initial initialization b key entry live c safe
  99           by_cases isToken : (instruction c).program_id = token
 100           · obtain ⟨op,decoded,raw⟩ := call_rawEffect16 u s token key arithmetic c b isToken (domain.1 isToken) success [pool]
 101             have tags : (instruction c).data.slice.val.head? = some (12#u8) ∨
 102                 (instruction c).data.slice.val.head? = some (18#u8) := by
 103               rcases safe with built | ⟨tag,tail,bytes,tagEq⟩
 104               · obtain ⟨a,b,c,d,e,f,g,h⟩ := builders
 105                 exact False.elim (system_built_not_token a b c d e f g h _ built token initialization.2.1 isToken)
 106               · change (instruction c).data.val.head? = _ ∨ (instruction c).data.val.head? = _
 107                 rw [bytes]
 108                 rcases tagEq with rfl | rfl <;> simp
 109             obtain ⟨eq,zero,_⟩ := pool_ledger16 pool token key (instruction c,[pool]) op (b key)
 110               (poolEffect u s b c key) isToken (by simp) decoded (allowed_op16 _ _ tags decoded) raw
 111             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16] using eq,
 112               by simpa [computedReceipts16,credits16] using zero⟩
 113           · have raw := foreign token (instruction c) b key owner isToken
 114             have same : systemConfig5 (poolEffect u s b c key) = systemConfig5 (b key) := by
 115               cases c <;> first | exact raw.1 _ | exact raw.2 _ _
 116             have eq := data_ledger16 _ _ same
 117             have zero : contribution4 pool token key (instruction c,[pool]) = (0,0,0) := by simp [contribution4,isToken]
 118             exact ⟨split.1,split.2,by simpa [effect,computedReceipts16,debits16,deposits16,zero] using eq,
 119               by simp [computedReceipts16,credits16,zero]⟩
 120       | verifier c =>
 121         cases c with
 122         | invoke_for_return_data r a ix infos ans =>
 123           have same := readonly ix infos b key (good key)
 124           change custodyConfigurationBytes (v ix infos b key) = _ ∧ _
 125           simp only [effect,same]
 126           exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 127       | WRITE a lo hi bytes ans =>
 128         have same := writeFrame a lo hi bytes b key (excluded a lo hi bytes ans List.mem_cons_self)
 129         change custodyConfigurationBytes (w a lo hi bytes b key) = _ ∧ _
 130         simp only [effect,same]
 131         exact ⟨True.intro,True.intro,by simp [computedReceipts16,debits16,deposits16,fold],rfl⟩
 132     have nextLive : Live11 (effect u s v w b e key) := by unfold Live11 at *; rw [one.2.1]; exact live
 133     have rest := ih (effect u s v w b e) (one.1.trans entry) nextLive
 134       (fun x mem => shape x (List.mem_cons_of_mem _ mem)) domain.2
 135       (fun a lo hi bytes ans mem => excluded a lo hi bytes ans (List.mem_cons_of_mem _ mem))
 136     refine ⟨rest.1,rest.2.1,?_,?_⟩
 137     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 138         cases e <;> rfl
 139       simp only [fold,List.foldl_cons,receipts,debits16,deposits16,List.map_append,List.sum_append] at *
 140       exact (by omega)
 141     · have receipts : computedReceipts16 pool (e :: es) = computedReceipts16 pool [e] ++ computedReceipts16 pool es := by
 142         cases e <;> rfl
 143       simp only [receipts,credits16,List.map_append,List.sum_append] at *
 144       omega
 145
 146 #print axioms noTransfer_contribution16
 147 #print axioms data_ledger16
 148 #print axioms pool_fold_accounting16
 149 end AspisRefine.Pool.VaultCons.Hybrid16
 150 end
```

## docs/research/future-version/lean/refine/AspisVaultPoolSource16.lean
SHA256 `def23fae3ad8e6176bbecbaff5768e82d4116aeac28125afd17dbcc654f802f7`
```lean
   1 import AspisVaultNoTransferSource16
   2
   3 /-! Round-16 computation-only source classification. The only nontrivial
   4 Token movements come from the actual planned settlement records. -/
   5 noncomputable section
   6 namespace AspisX2
   7 open Aeneas Aeneas.Std
   8 /-- RuntimeCpi + S2TrustedSdkBorrow, unsigned form of the accepted round-8
   9 signedCopySuccess projection: the wrapper propagates invoke errors. -/
  10 def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16 : Prop :=
  11   ∀ ix infos first second copies,
  12     account_write.invoke_copy_two_v1 ix infos first second = .ok (.Ok copies) →
  13     solana_program.program.invoke ix infos = .ok (.Ok ())
  14 end AspisX2
  15 namespace AspisRefine.Pool.VaultCons.Hybrid16
  16 open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
  17 open Logged28 Combined30 AspisRefine.State.Log5 AspisRefine.Pool.VaultConfig
  18 open AspisRefine.Pool.VaultConfig.Prefix8
  19 open AspisRefine.State.MarkerFold33
  20 local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  21
  22 def GoodEntries16 {R : Type} (log : List (Entry R)) : Prop :=
  23   ∀ e ∈ log, match e with
  24     | .pool c => NoTransferIx16 (instruction c) ∨ (SafeIx (instruction c) ∧ System5.success c)
  25     | .WRITE _ _ _ _ _ => True
  26     | .verifier (.invoke_for_return_data _ _ ix _ _) => ∀ key, ¬ instructionWritable ix key
  27
  28 theorem good_append16 {R : Type} (a b : List (Entry R)) :
  29     GoodEntries16 (a ++ b) ↔ GoodEntries16 a ∧ GoodEntries16 b := by
  30   simp only [GoodEntries16,List.mem_append,or_imp,forall_and]
  31
  32 theorem good_pool16 {R : Type} (r : R) (calls : List (CallRecord R))
  33     (h : NoTransferLog16 (r,calls)) : GoodEntries16 (calls.map Entry.pool) := by
  34   intro e member
  35   obtain ⟨c,hc,rfl⟩ := List.mem_map.mp member
  36   exact Or.inl (h c hc)
  37
  38 macro "finish_write_shape16" h:ident good:ident : tactic => `(tactic|
  39   (trace_steps $h
  40    all_goals
  41      have he := Result.ok_injective $h
  42      try casesm* _ × _
  43      cases he
  44      try casesm* Unit
  45      subst_vars
  46      try simp only [List.append_assoc]
  47      first
  48      | exact $good
  49      | (apply (good_append16 _ _).mpr; exact ⟨$good,by simp [GoodEntries16]⟩)))
  50
  51 theorem root_shape16 {R : Type} (a : solana_account_info.AccountInfo)
  52     (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
  53     (h : rootWrites a pw initial = .ok (.Ok (),out))
  54     (good : GoodEntries16 initial) : GoodEntries16 out := by
  55   cases pw <;> unfold rootWrites write emit at h
  56   all_goals finish_write_shape16 h good
  57
  58 theorem initialize_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  59     (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
  60     (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
  61     (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out))
  62     (good : GoodEntries16 initial) : GoodEntries16 out := by
  63   unfold initializeWrites write emit at h
  64   finish_write_shape16 h good
  65
  66 theorem checkpoint_writes_shape16 {R : Type} (ca ma : solana_account_info.AccountInfo)
  67     (len : Usize) (ci : Array U8 192#usize) (mi : Array U8 384#usize)
  68     (initial out : List (Entry R))
  69     (h : checkpointWrites ca ma len ci mi initial = .ok (.Ok (),out))
  70     (good : GoodEntries16 initial) : GoodEntries16 out := by
  71   unfold checkpointWrites write emit at h
  72   finish_write_shape16 h good
  73
  74 theorem deposit_writes_shape16 {R : Type} (accounts : Slice solana_account_info.AccountInfo)
  75     (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
  76     (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
  77     (h : depositWrites accounts index created mode inputs initial = .ok (.Ok (),out))
  78     (good : GoodEntries16 initial) : GoodEntries16 out := by
  79   unfold depositWrites write emit at h
  80   trace_steps h
  81   all_goals
  82     try casesm* _ × _
  83     trace_steps h
  84     apply root_shape16 _ _ _ _ h
  85     apply (good_append16 _ _).mpr
  86     exact ⟨good,by simp [GoodEntries16]⟩
  87
  88 theorem initialize_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  89     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  90     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
  91     (h : initializeTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
  92     GoodEntries16 out := by
  93   unfold initializeTrace at h
  94   trace_steps h
  95   all_goals
  96     try casesm* _ × _
  97     trace_steps h
  98     have he := Result.ok_injective h
  99     try casesm* _ × _
 100     cases he
 101     try casesm* Unit
 102     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 103     subst_vars
 104     unfold create_initialize_accounts_v1Trace at *
 105     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 106     simp only [List.nil_append] at logEq
 107     apply initialize_writes_shape16 _ _ _ _ _ _ (by assumption)
 108     rw [logEq]
 109     exact good_pool16 _ calls (nt_pair_forest_create_initialize_accounts_v1 inst _ _ _ _ _ _ source (by simp [NoTransferLog16]))
 110
 111 theorem checkpoint_shape16 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 112     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 113     (data : Slice U8) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
 114     (h : checkpointTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 115     GoodEntries16 out := by
 116   unfold checkpointTrace at h
 117   trace_steps h
 118   all_goals
 119     try casesm* _ × _
 120     trace_steps h
 121     have he := Result.ok_injective h
 122     try casesm* _ × _
 123     cases he
 124     try casesm* Unit
 125     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 126     subst_vars
 127     unfold create_checkpoint_account_if_needed_v1Trace at *
 128     obtain ⟨calls,source,logEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 129     simp only [List.nil_append] at logEq
 130     apply checkpoint_writes_shape16 _ _ _ _ _ _ _ (by assumption)
 131     rw [logEq]
 132     exact good_pool16 _ calls (nt_pair_forest_create_checkpoint_account_if_needed_v1 inst _ _ _ _ _ _ _ source (by simp [NoTransferLog16]))
 133
 134 theorem unsigned_copy_shape16
 135     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 136     (r a : processor.SolanaPoolCpiRuntimeV1) (ix : solana_instruction.Instruction)
 137     (infos : Slice solana_account_info.AccountInfo) (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
 138     (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
 139     (h : (logged solana).invoke_copy_two_v1 (r,[]) ix infos 0#usize 2#usize = .ok (.Ok copies,(a,calls)))
 140     (safe : SafeIx ix) : GoodEntries16 (calls.map Entry.pool) := by
 141   dsimp only [logged] at h
 142   obtain ⟨call,log⟩ := appendCall_inv r a [] calls _ _ _ h
 143   rw [log]
 144   intro e mem
 145   simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
 146   subst e
 147   right
 148   refine ⟨safe,?_⟩
 149   apply unsignedCopy _ _ _ _ _
 150   unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at call
 151   raw_success8 call
 152
 153 theorem deposit_settlement_shape16
 154     (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 155     (r a : processor.SolanaPoolCpiRuntimeV1) (accounts : Slice solana_account_info.AccountInfo)
 156     (start : Usize) (plan : vault.LegacyDepositTransferPlanV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
 157     (h : pair_forest.settle_deposit_transfer_v1 (logged solana) (r,[]) accounts start plan = .ok (.Ok (),(a,calls)))
 158     (safe : SafeIx plan.instruction) : GoodEntries16 (calls.map Entry.pool) := by
 159   unfold pair_forest.settle_deposit_transfer_v1 at h
 160   repeat' (accepted_steps h; casesm _ × _)
 161   all_goals
 162     have he := Result.ok_injective h
 163     cases he
 164     casesm* core.result.Result _ _
 165     all_goals
 166       simp_all only [bind_tc_eq,bind_ok,Result.ok.injEq,reduceCtorEq,core.ops.control_flow.ControlFlow.Continue.injEq]
 167       all_goals
 168         exact unsigned_copy_shape16 unsignedCopy r a plan.instruction _ _ calls (by assumption) safe
 169
 170 theorem deposit_shape16 (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
 171     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 172     (data : Slice U8) (rent : solana_rent.Rent) (r s : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
 173     (h : depositTrace solana program accounts data rent r [] = .ok ((.Ok (),s),out)) :
 174     GoodEntries16 out := by
 175   unfold depositTrace at h
 176   repeat' (trace_steps h; casesm _ × _)
 177   all_goals trace_steps h
 178   all_goals
 179     have he := Result.ok_injective h
 180     try casesm* _ × _
 181     cases he
 182     try casesm* Unit
 183     simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 184     subst_vars
 185     unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
 186     obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
 187     obtain ⟨post,settle,postEq⟩ := collect_inv _ Entry.pool _ _ _ _ (by assumption)
 188     have pg := nt_pair_forest_prepare_deposit_writable_page_v1 solana _ _ _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16])
 189     have sg := deposit_settlement_shape16 unsignedCopy _ _ _ _ _ post settle
 190       (deposit_plan_safe _ _ _ _ _ _ (by assumption))
 191     simp only [Prod.mk.injEq] at *
 192     repeat' casesm _ ∧ _
 193     subst_vars
 194     apply deposit_writes_shape16 _ _ _ _ _ _ _ (by assumption)
 195     try simp only [List.nil_append]
 196     exact (good_append16 _ _).mpr ⟨good_pool16 _ pre pg,sg⟩
 197 theorem terminal_shape16
 198     (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
 199     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
 200     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 201     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
 202     (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
 203     (h : run solana program accounts data slot rent r [] = .ok ((.Ok (),a),out)) : GoodEntries16 out := by
 204   unfold run at h
 205   trace_steps h
 206   all_goals
 207     have he := Result.ok_injective h
 208     try casesm* _ × _
 209     cases he
 210     obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,hp,hv,hs,hw⟩ :=
 211       terminal_stages solana program accounts data slot rent r _ _ _ (by assumption)
 212     unfold prepareTrace at hp
 213     obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
 214     have pg : GoodEntries16 l1 := by
 215       rw [preEq]
 216       simp only [List.nil_append]
 217       exact good_pool16 _ pre (nt_pair_forest_prepare_terminal_marker_v1 solana _ _ _ _ _ _ _ prepare (by simp [NoTransferLog16]))
 218     obtain ⟨ix,infos,p,d,call,verEq,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ hv
 219     have vg : GoodEntries16 l2 := by
 220       rw [verEq]
 221       exact (good_append16 _ _).mpr ⟨pg,by simpa [GoodEntries16] using readonly⟩
 222     have sg : GoodEntries16 l3 := by
 223       cases plan with
 224       | none =>
 225         unfold settleTrace at hs
 226         obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
 227         rw [settlement_none] at settled
 228         have equal := Result.ok_injective settled
 229         cases equal
 230         simpa [postEq] using vg
 231       | some plan =>
 232         unfold settleTrace at hs
 233         obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
 234         obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post _ _ _ plan settled
 235         have safe : SafeIx plan.instruction :=
 236           (prepared_plan_safe (logged solana) _ _ _ _ _ _ _ _ _ _ prepare) plan rfl
 237         rw [postEq,log]
 238         apply (good_append16 _ _).mpr
 239         refine ⟨vg,?_⟩
 240         intro e mem
 241         simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
 242         subst e
 243         exact Or.inr ⟨safe,raw_copy_two8 copySuccess _ _ _ _ _ _ _ _ call⟩
 244     unfold terminalWrites write emit at hw
 245     simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw
 246     trace_steps hw
 247     all_goals
 248       have he := Result.ok_injective hw
 249       try casesm* _ × _
 250       cases he
 251       try casesm* Unit
 252       simp_all only [Aeneas.Std.lift,Result.ok.injEq]
 253       subst_vars
 254       apply (good_append16 _ _).mpr
 255       refine ⟨?_,by simp [GoodEntries16]⟩
 256       apply root_shape16 _ _ _ _ (by assumption)
 257       exact (good_append16 _ _).mpr ⟨sg,by simp [GoodEntries16]⟩
 258
 259 #print axioms good_append16
 260 #print axioms good_pool16
 261 #print axioms root_shape16
 262 #print axioms initialize_writes_shape16
 263 #print axioms checkpoint_writes_shape16
 264 #print axioms deposit_writes_shape16
 265 #print axioms initialize_shape16
 266 #print axioms checkpoint_shape16
 267 #print axioms unsigned_copy_shape16
 268 #print axioms deposit_settlement_shape16
 269 #print axioms deposit_shape16
 270 #print axioms terminal_shape16
 271 end AspisRefine.Pool.VaultCons.Hybrid16
 272 end
```

## docs/research/future-version/lean/refine/AspisVaultPoolEffects12.lean
SHA256 `59e8c701c618aac18a551cbe1907c6236069ecfc0d62fdd9776d7bd0ccdbd024`
```lean
   1 import AspisVaultCustodyBytes11
   2 import AspisVaultTerminalConfig8
   3
   4 /-! Raw primitive projections of the adopted SPL-LEGACY-EXEC21,
   5 RUNTIME-CUSTODY21 and AccountWriteBoundary rows. No endpoint equality is a
   6 contract. These concern the SAME interpretations as RuntimeFaithfulPool6.
   7 An existing initialized clean non-native account cannot be reinitialized by
   8 InitializeAccount3; TransferChecked packs only its amount (a delegated source
   9 is excluded by Initial11 and the retained custody bytes). Frozen/error cases
  10 are unchanged. Foreign programs cannot write Token-owned owner/data. Writes
  11 frame other keys even on an error; no successful write or bounds are inferred.
  12 The deployed Token image/decoder and complete physical occurrence linkage are
  13 still release obligations. -/
  14 noncomputable section
  15 namespace AspisX2
  16 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.Pool.Faithful31
  17 open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Primitive3
  18
  19 /-- Raw amount-only byte effect for the two Token opcodes emitted by Pool,
  20 on the existing initialized clean vault domain. This includes rejected calls
  21 with no effective mutation. It supplies neither source provenance nor an
  22 account-fold or custody/state endpoint equality. -/
  23 def _root_.AspisContracts.SPL_LEGACY_EXEC21.poolAmount12
  24     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  25   ∀ token mint pda initial, Initial11 token mint pda initial →
  26   ∀ ix before key, ix.program_id = token →
  27     (ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8)) →
  28     Live11 (before key) →
  29     custodyConfigurationBytes (before key) = custodyConfigurationBytes initial →
  30     72 ≤ (before key).copied_data.deref.val.length ∧
  31     (∀ infos, transferBytes4 (before key) (u ix infos before key)) ∧
  32     (∀ infos seeds, transferBytes4 (before key) (s ix infos seeds before key))
  33
  34 /-- Validator ownership and refresh projection, including unrelated accounts
  35 and rejected invocation effects. No Pool source classification is assumed. -/
  36 def _root_.AspisContracts.RUNTIME_CUSTODY21.poolForeign12
  37     (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  38   ∀ token ix before key, (before key).copied_owner = token → ix.program_id ≠ token →
  39     (∀ infos, systemConfig5 (u ix infos before key) = systemConfig5 (before key)) ∧
  40     (∀ infos seeds, systemConfig5 (s ix infos seeds before key) = systemConfig5 (before key))
  41
  42 /-- Unrelated-key frame of the adopted write boundary. The guarded successful
  43 write contract remains unchanged; this projection also covers rejected writes.
  44 No data, owner, lamport or range assertion about the written key is supplied. -/
  45 def _root_.AspisContracts.AccountWriteBoundary.poolFrame12 (w : WriteDataPostState) : Prop :=
  46   ∀ a start stop bytes before key, a.key ≠ key → w a start stop bytes before key = before key
  47 end AspisX2
  48 namespace AspisRefine.Pool.VaultConfig.Handlers12
  49 open Aeneas Aeneas.Std AspisX2 Primitive3 Split11
  50
  51 /-- Round 8's stronger byte projection determines both round 11 projections.
  52 The named existing legacy-account domain provides the prefix lengths. -/
  53 theorem configuration_split12 (before after : account_write.AccountCopyV1)
  54     (bs : 72 ≤ before.copied_data.deref.val.length)
  55     (asz : 72 ≤ after.copied_data.deref.val.length)
  56     (same : configurationBytes after = configurationBytes before) :
  57     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  58     stateByte11 after = stateByte11 before := by
  59   have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst same
  60   have bytes := congrArg Prod.snd same
  61   change after.copied_data.deref.val.take 64 ++ after.copied_data.deref.val.drop 72 =
  62     before.copied_data.deref.val.take 64 ++ before.copied_data.deref.val.drop 72 at bytes
  63   have ah : 64 ≤ after.copied_data.deref.val.length := by omega
  64   have bh : 64 ≤ before.copied_data.deref.val.length := by omega
  65   have head := congrArg (List.take 64) bytes
  66   have tail := congrArg (List.drop 64) bytes
  67   simp [List.take_append,ah,bh] at head
  68   simp [List.drop_append,ah,bh] at tail
  69   have st := congrArg (fun xs : List U8 => (xs.drop 36).head?) tail
  70   have cu := congrArg (fun xs : List U8 => xs.take 36 ++ xs.drop 37) tail
  71   simp only [List.drop_drop] at st cu
  72   constructor
  73   · unfold custodyConfigurationBytes
  74     apply Prod.ext owner
  75     simpa only [custodyConfigurationBytes,head,List.append_assoc] using congrArg
  76       (after.copied_data.deref.val.take 64 ++ ·) cu
  77   · exact st
  78
  79 #print axioms configuration_split12
  80 end AspisRefine.Pool.VaultConfig.Handlers12
  81 end
```

## docs/research/future-version/lean/refine/AspisVaultPoolFold12.lean
SHA256 `520d1adbfa66433523ff4da9a313b163233f33cecbc6c161566d7de8f7e575e9`
```lean
   1 import AspisVaultPoolEffects12
   2 import AspisVaultPoolSource12
   3 import AspisVaultNoAdministrativeCpi
   4 import AspisStateRuntime6 -- unchanged row; contracts/RuntimeFaithfulPool6.lean facade
   5
   6 noncomputable section
   7 namespace AspisRefine.Pool.VaultConfig.Handlers12
   8 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
   9 open Logged28 Combined30 Faithful31 Primitive3 Split11
  10
  11 /-- Existing SDK-builder rows, factored for readability. No account-state or
  12 preservation assertion is included. These are the unchanged round-1 rows. -/
  13 def SystemBuilders12 : Prop :=
  14   AspisContracts.SdkInstructionBuilders.poolCreateAccount ∧
  15   AspisContracts.SdkInstructionBuilders.poolTransfer ∧
  16   AspisContracts.SdkInstructionBuilders.poolAllocate ∧
  17   AspisContracts.SdkInstructionBuilders.poolAssign ∧
  18   AspisContracts.SdkInstructionBuilders.poolCreateAccountWithSeed ∧
  19   AspisContracts.SdkInstructionBuilders.poolAllocateWithSeed ∧
  20   AspisContracts.SdkInstructionBuilders.poolAssignWithSeed ∧
  21   AspisContracts.SdkConstant.poolSystemTokenDistinct
  22
  23 theorem raw_split12 (before after : account_write.AccountCopyV1)
  24     (size : 72 ≤ before.copied_data.deref.val.length)
  25     (raw : transferBytes4 before after) :
  26     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  27     stateByte11 after = stateByte11 before := by
  28   have nextSize : 72 ≤ after.copied_data.deref.val.length := by
  29     rcases raw.2 with same | ⟨amount,len,packed⟩
  30     · rw [same]; exact size
  31     · rw [packed]
  32       simp only [replaceAmount,List.length_append,List.length_take,List.length_drop,len]
  33       omega
  34   exact configuration_split12 before after size nextSize (Token4.bytes_configuration before after size raw)
  35
  36 theorem same_data_split12 (before after : account_write.AccountCopyV1)
  37     (raw : systemConfig5 after = systemConfig5 before) :
  38     custodyConfigurationBytes after = custodyConfigurationBytes before ∧
  39     stateByte11 after = stateByte11 before := by
  40   have owner : after.copied_owner = before.copied_owner := congrArg Prod.fst raw
  41   have bytes : after.copied_data = before.copied_data := congrArg Prod.snd raw
  42   constructor
  43   · unfold custodyConfigurationBytes
  44     rw [bytes,owner]
  45   · unfold stateByte11
  46     rw [bytes]
  47
  48 /-- Symbolic primitive result. Source provenance is supplied by the three
  49 handler shape theorems, not a top-level assumption of the requested equality. -/
  50 theorem pool_step12 {R : Type}
  51     (u : InvocationPostState) (s : SignedInvocationPostState)
  52     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  53     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  54     (builders : SystemBuilders12)
  55     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  56     (initialization : Initial11 token mint pda initial)
  57     (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
  58     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  59     (live : Live11 (before key)) (c : CallRecord R) (safe : SafeIx (instruction c)) :
  60     custodyConfigurationBytes (poolEffect u s before c key) = custodyConfigurationBytes (before key) ∧
  61     stateByte11 (poolEffect u s before c key) = stateByte11 (before key) := by
  62   have own : (before key).copied_owner = token :=
  63     (congrArg Prod.fst entry).trans initialization.1
  64   have step (ix : solana_instruction.Instruction) (good : SafeIx ix) :
  65       (∀ infos, custodyConfigurationBytes (u ix infos before key) = custodyConfigurationBytes (before key) ∧
  66         stateByte11 (u ix infos before key) = stateByte11 (before key)) ∧
  67       (∀ infos seeds, custodyConfigurationBytes (s ix infos seeds before key) = custodyConfigurationBytes (before key) ∧
  68         stateByte11 (s ix infos seeds before key) = stateByte11 (before key)) := by
  69     by_cases isToken : ix.program_id = token
  70     · rcases good with system | ⟨tag,tail,bytes,tagEq⟩
  71       · obtain ⟨a,b,d,e,f,g,h,j⟩ := builders
  72         exact False.elim (system_built_not_token a b d e f g h j ix system token initialization.2.1 isToken)
  73       · have tags : ix.data.val.head? = some (12#u8) ∨ ix.data.val.head? = some (18#u8) := by
  74           rw [bytes]; rcases tagEq with rfl | rfl <;> simp
  75         obtain ⟨size,up,sp⟩ := spl token mint pda initial initialization ix before key isToken tags live entry
  76         exact ⟨fun infos => raw_split12 _ _ size (up infos),
  77           fun infos seeds => raw_split12 _ _ size (sp infos seeds)⟩
  78     · obtain ⟨up,sp⟩ := foreign token ix before key own isToken
  79       exact ⟨fun infos => same_data_split12 _ _ (up infos),
  80         fun infos seeds => same_data_split12 _ _ (sp infos seeds)⟩
  81   cases c <;> first | exact (step _ safe).1 _ | exact (step _ safe).2 _ _
  82
  83 /-- Round 8's ordered CPI/WRITE pattern generalized to the other handlers.
  84 The WRITE key exclusion is source-derived at the root theorem below. -/
  85 theorem fold_split12 {R : Type}
  86     (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
  87     (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
  88     (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
  89     (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
  90     (builders : SystemBuilders12)
  91     (token mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  92     (initialization : Initial11 token mint pda initial)
  93     (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
  94     (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  95     (live : Live11 (before key)) (log : List (Entry R))
  96     (shape : GoodEntries12 log)
  97     (excluded : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key) :
  98     custodyConfigurationBytes (fold u s v w before log key) = custodyConfigurationBytes initial ∧
  99     stateByte11 (fold u s v w before log key) = stateByte11 (before key) := by
 100   induction log generalizing before with
 101   | nil => exact ⟨entry,rfl⟩
 102   | cons e rest ih =>
 103     have one := shape e List.mem_cons_self
 104     have tail : GoodEntries12 rest := fun x hx => shape x (List.mem_cons_of_mem _ hx)
 105     have ex : ∀ a start stop bytes answer, Entry.WRITE a start stop bytes answer ∈ rest → a.key ≠ key :=
 106       fun a lo hi b ans mem => excluded a lo hi b ans (List.mem_cons_of_mem _ mem)
 107     have step : custodyConfigurationBytes (effect u s v w before e key) = custodyConfigurationBytes (before key) ∧
 108         stateByte11 (effect u s v w before e key) = stateByte11 (before key) := by
 109       cases e with
 110       | pool c => exact pool_step12 u s spl foreign builders token mint pda initial initialization before key entry live c one
 111       | verifier c => exact False.elim one
 112       | WRITE a lo hi bytes answer =>
 113         have same := writeFrame a lo hi bytes before key (excluded a lo hi bytes answer List.mem_cons_self)
 114         change custodyConfigurationBytes (w a lo hi bytes before key) = _ ∧ stateByte11 (w a lo hi bytes before key) = _
 115         rw [same]; exact ⟨rfl,rfl⟩
 116     have nextLive : Live11 (effect u s v w before e key) := by
 117       unfold Live11 at *
 118       rw [step.2]
 119       exact live
 120     have next := ih (effect u s v w before e) (step.1.trans entry) nextLive tail ex
 121     exact ⟨next.1,next.2.trans step.2⟩
 122
 123 #print axioms raw_split12
 124 #print axioms same_data_split12
 125 #print axioms pool_step12
 126 #print axioms fold_split12
 127 end AspisRefine.Pool.VaultConfig.Handlers12
 128 end
```

## docs/research/future-version/lean/refine/AspisVaultCustodyBytes11.lean
SHA256 `36d73ae8ed1f4ffbd1edeb9092a5d805a213796fb629459dc3737f94e6169bc4`
```lean
   1 import AspisVaultFreezeGap10
   2 import AspisVaultConfiguration
   3
   4 /-! Round 11: explicit split of round 9, as ruled in the round-10 FINDING.
   5 The earlier configurationBytes and freeze counterexample are retained unchanged.
   6
   7 Contracts below project the ADOPTED SPL-LEGACY-EXEC21 and RUNTIME-CUSTODY21
   8 paragraphs quoted verbatim in AspisVaultFreezeGap10. They introduce no axioms.
   9 SPL's full transition semantics supplies the packing/authorization alternatives;
  10 runtime supplies writer ownership and PDA signature provenance. Deployment
  11 linkage of the Token decoder/image and complete trace remains a release input.
  12
  13 IMPORTANT SCOPE: absence of Pool ANYWHERE in the invocation ancestry is stronger
  14 than a non-Pool top-level program. We prove the former and expose the remaining
  15 source/trace link for the latter. We do not install the false projection that a
  16 non-Pool top-level caller precludes a nested Pool invoke_signed.
  17
  18 Freeze authorization includes legacy Token multisig validation: the authority
  19 account itself need not carry signer privilege in that branch. 'Signed by the
  20 mint freeze authority' must mean this authorization, not always is_signer=true.
  21 -/
  22 noncomputable section
  23 namespace AspisRefine.Pool.VaultConfig.Split11
  24 open Aeneas Aeneas.Std AspisX2 Primitive3 FreezeGap10
  25
  26 /-- Program owner and the serialized custody fields: mint [0,32), authority
  27 [32,64), delegate [72,108), is_native [109,121), delegated_amount [121,129),
  28 close_authority [129,165). Amount [64,72) and state byte 108 are excluded.
  29 Optional payloads as well as tags are retained, as in the earlier projection. -/
  30 def custodyConfigurationBytes (account : account_write.AccountCopyV1) :=
  31   (account.copied_owner, account.copied_data.deref.val.take 64 ++
  32     (account.copied_data.deref.val.drop 72).take 36 ++
  33     account.copied_data.deref.val.drop 109)
  34
  35 def stateByte11 (account : account_write.AccountCopyV1) : Option U8 :=
  36   (account.copied_data.deref.val.drop 108).head?
  37
  38 /-- Full symbolic legacy packing; every component is variable. -/
  39 def packed11 (head amount delegate : List U8) (state : U8) (tail : List U8) :=
  40   head ++ amount ++ delegate ++ [state] ++ tail
  41
  42 /-- Pure byte fact, independent of Token/runtime trust and concrete numerals. -/
  43 theorem packed_custody11 (account : account_write.AccountCopyV1)
  44     (head amount delegate tail : List U8) (state : U8)
  45     (headLength : head.length = 64) (amountLength : amount.length = 8)
  46     (delegateLength : delegate.length = 36)
  47     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  48     custodyConfigurationBytes account = (account.copied_owner, head ++ delegate ++ tail) := by
  49   simp [custodyConfigurationBytes, bytes, packed11, List.take_append,
  50     List.drop_append, headLength, amountLength, delegateLength]
  51
  52 theorem packed_state11 (account : account_write.AccountCopyV1)
  53     (head amount delegate tail : List U8) (state : U8)
  54     (headLength : head.length = 64) (amountLength : amount.length = 8)
  55     (delegateLength : delegate.length = 36)
  56     (bytes : account.copied_data.deref.val = packed11 head amount delegate state tail) :
  57     stateByte11 account = some state := by
  58   simp [stateByte11, bytes, packed11, List.drop_append,
  59     headLength, amountLength, delegateLength]
  60
  61 /-- Raw amount/state packing effect. This permits independent amount and state
  62 changes; authorization and opcode restrictions are separate clauses. -/
  63 def PackedEffect11 (before after : account_write.AccountCopyV1) : Prop :=
  64   after.copied_owner = before.copied_owner ∧
  65   ∃ head oldAmount newAmount delegate tail oldState newState,
  66     head.length = 64 ∧ oldAmount.length = 8 ∧ newAmount.length = 8 ∧
  67     delegate.length = 36 ∧ tail.length = 56 ∧
  68     before.copied_data.deref.val = packed11 head oldAmount delegate oldState tail ∧
  69     after.copied_data.deref.val = packed11 head newAmount delegate newState tail
  70
  71 theorem packed_effect_custody11 (before after : account_write.AccountCopyV1)
  72     (effect : PackedEffect11 before after) :
  73     custodyConfigurationBytes after = custodyConfigurationBytes before := by
  74   obtain ⟨owner,h,oa,na,d,t,os,ns,hl,ol,nl,dl,_,b,a⟩ := effect
  75   rw [packed_custody11 after h na d t ns hl nl dl a,
  76     packed_custody11 before h oa d t os hl ol dl b,owner]
  77
  78 /-- Named round-1 initial domain, not an assumed preservation fact. Borrowed
  79 and copied images must still be linked to the physical initial image. -/
  80 def Initial11 (token mint pda : solana_pubkey.Pubkey)
  81     (initial : account_write.AccountCopyV1) : Prop :=
  82   initial.copied_owner = token ∧
  83   vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  84   ∃ parsed, vault.parse_legacy_token_account_v1 initial.copied_data.deref = .ok (.Ok parsed) ∧
  85     parsed.mint = mint ∧ parsed.authority = pda ∧ Clean parsed
  86
  87 /-- The named canonical-address precondition of RUNTIME-CUSTODY21. -/
  88 def Canonical11 (program pda : solana_pubkey.Pubkey) : Prop :=
  89   ∃ pool bump, vault.pool_v1_vault_authority_address program pool = .ok (pda,bump)
  90
  91 def Live11 (account : account_write.AccountCopyV1) : Prop :=
  92   stateByte11 account = some (1#u8) ∨ stateByte11 account = some (2#u8)
  93
  94 /-- Observation carrier only. `ancestors` lists ALL caller program ids, not
  95 just the immediate caller. Mint freeze authority is read at THIS occurrence. -/
  96 structure Step11 where
  97   program : solana_pubkey.Pubkey
  98   ancestors : List solana_pubkey.Pubkey
  99   signers : List solana_pubkey.Pubkey
 100   opcode : U8
 101   -- Decoder observation: non-multisig, non-system/incinerator vault authority.
 102   ordinaryVaultAuthority : Bool
 103   mint : solana_pubkey.Pubkey
 104   freezeAccountAuthority : solana_pubkey.Pubkey
 105   freezeAuthority : Option solana_pubkey.Pubkey
 106   multisigMembers : List solana_pubkey.Pubkey
 107   threshold : Nat
 108   before : account_write.AccountCopyV1
 109   after : account_write.AccountCopyV1
 110
 111 /-- Exact authorization alternatives needed here. In the multisig alternative,
 112 observed distinct configured members provide the threshold. Decoder/linkage
 113 must identify the Token-owned initialized multisig, its m/n and member list.
 114 No fact about the state byte is contained in this predicate. -/
 115 def FreezeAuthorization11 (e : Step11) : Prop :=
 116   ∃ authority, e.freezeAuthority = some authority ∧
 117     e.freezeAccountAuthority = authority ∧
 118     (authority ∈ e.signers ∨
 119       (0 < e.threshold ∧ e.threshold ≤ e.multisigMembers.length ∧
 120        e.multisigMembers.Nodup ∧ ∀ key ∈ e.multisigMembers, key ∈ e.signers))
 121
 122 /-- Decoded FreezeAccount/ThawAccount, with matching vault mint supplied by the
 123 semantic projection. Opcodes 10/11 are the legacy Token discriminants. -/
 124 def FreezeInstruction11 (token mint : solana_pubkey.Pubkey) (e : Step11) : Prop :=
 125   e.program = token ∧ e.mint = mint ∧
 126   ((e.opcode = 10#u8 ∧ stateByte11 e.before = some (1#u8) ∧
 127       stateByte11 e.after = some (2#u8)) ∨
 128    (e.opcode = 11#u8 ∧ stateByte11 e.before = some (2#u8) ∧
 129       stateByte11 e.after = some (1#u8))) ∧ FreezeAuthorization11 e
 130
 131
 132 set_option pp.fullNames true
 133 set_option pp.piBinderNames true
 134 #check @packed_custody11
 135 #print axioms packed_custody11
 136 #check @packed_state11
 137 #print axioms packed_state11
 138 #check @packed_effect_custody11
 139 #print axioms packed_effect_custody11
 140
 141 end AspisRefine.Pool.VaultConfig.Split11
 142 end
```

## docs/research/future-version/lean/refine/AspisVaultCustodyProjections11.lean
SHA256 `ae803b7bb6ea9c839010225194e640efe9ef756b4494e4492a30832c7c2033d1`
```lean
   1 import AspisVaultCustodyBytes11
   2
   3 noncomputable section
   4 namespace AspisX2
   5 open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
   6 /-- SPL-LEGACY-EXEC21 projection on an existing canonical, non-native, clean
   7 vault (possibly frozen): Token either packs only amount/state, with state
   8 changes restricted to freeze/thaw, or validates the vault owner signer for an
   9 authority/delegate/close/reinitialization effect. The base is deployment checked
  10 by round 1; the input's custody equality retains that domain through induction.
  11 This is a contract on decoded occurrences, NOT a proof of deployed execution. -/
  12 def _root_.AspisContracts.SPL_LEGACY_EXEC21.custodySplit11
  13     (token mint pda : solana_pubkey.Pubkey)
  14     (initial : account_write.AccountCopyV1) (events : List Step11) : Prop :=
  15   Initial11 token mint pda initial →
  16   ∀ e ∈ events, e.program = token → e.ordinaryVaultAuthority = true → Live11 e.before →
  17     custodyConfigurationBytes e.before = custodyConfigurationBytes initial →
  18     (PackedEffect11 e.before e.after ∧
  19       (stateByte11 e.after = stateByte11 e.before ∨ FreezeInstruction11 token mint e)) ∨
  20     pda ∈ e.signers
  21
  22
  23 /-- RUNTIME-CUSTODY21 projection. Foreign programs cannot change a live
  24 Token-owned vault's owner/data. A canonical off-curve Pool PDA signer at a
  25 callee has a Pool ancestor; inherited/forwarded privilege is INCLUDED.
  26 No exclusion from the top-level program alone is asserted. -/
  27 def _root_.AspisContracts.RUNTIME_CUSTODY21.custodySplit11
  28     (token pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  29   Canonical11 pool pda →
  30   (∀ e ∈ events, e.before.copied_owner = token → e.program ≠ token →
  31     e.after.copied_owner = e.before.copied_owner ∧
  32     e.after.copied_data.deref.val = e.before.copied_data.deref.val) ∧
  33   (∀ e ∈ events, pda ∈ e.signers → pool ∈ e.ancestors)
  34
  35
  36
  37 end AspisX2
  38 end
```

## docs/research/future-version/lean/refine/AspisVaultOriginProjection11.lean
SHA256 `e581e78ddb668e4f10ffea955d4553bec881d2c6b259136c21bfb2f2923eb4fc`
```lean
   1 import AspisVaultCustodyBytes11
   2 import AspisStateDispatcherLogs5
   3
   4 /-! The origin/trace PROJECTION of the adopted RUNTIME-CUSTODY21, applied to
   5 the pinned Pool processor, and the RuntimeStackHeight boundary row. No custody
   6 or state preservation conclusion occurs in these contracts. The instrumentation
   7 is the existing processTrace5_simulation; its log includes every Pool primitive
   8 CPI/WRITE. A PDA signer requires an actual Pool invoke_signed entry, so its
   9 origin log is nonempty. This projection forgets which signed entry it was.
  10 A non-Pool top-level root makes every such ancestor Pool invocation nested.
  11 It does NOT assert that a non-Pool root excludes attempted Pool invocations.
  12
  13 RuntimeStackHeight trust-map row 66: runtime wrapper, stack-height wrapper.
  14 Pinned processor.rs:1243-1264 explicitly binds the deployed target to the
  15 get_stack_height syscall; the host fallback is NOT the deployed semantics.
  16 SdkConstant row 30 supplies TRANSACTION_LEVEL_STACK_HEIGHT. This contract
  17 needs only equality/inequality, not the numerical top-level height or word width.
  18 Occurrence/source identity and deployed runtime feature linkage remain release
  19 inputs of the existing complete/faithful trace row; no new source-preservation
  20 assumption is substituted for the gate theorem.
  21 -/
  22 noncomputable section
  23 namespace AspisX2
  24 open Aeneas Aeneas.Std AspisRefine.Pool.VaultConfig.Split11
  25 open AspisRefine.State.Log5 AspisRefine.Pool.Combined30
  26
  27 /-- Runtime observations at a nested Pool origin. All fields are data. -/
  28 structure PoolOrigin11 where
  29   accounts : Slice solana_account_info.AccountInfo
  30   data : Slice U8
  31   height : Usize
  32   top : Usize
  33   answer : core.result.Result Unit solana_program_error.ProgramError
  34   log : List (Entry processor.SolanaPoolCpiRuntimeV1)
  35
  36 /-- Exact needed projection of RuntimeStackHeight + SdkConstant, at a nested
  37 occurrence. The source equation is supplied separately by the trace row. -/
  38 def _root_.AspisContracts.RuntimeStackHeight.nested11 (o : PoolOrigin11) : Prop :=
  39   processor.runtime_stack_height_v1 = .ok o.height ∧
  40   solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok o.top ∧ o.height ≠ o.top
  41
  42 /-- An actual PDA signer below a non-Pool root has an originating nested Pool
  43 source invocation with a nonempty computed primitive log. This is occurrence
  44 identity/faithful trace plus signer-origin, not an endpoint constraint. It can
  45 be contradicted by source rejection; it does not assume rejection. -/
  46 def _root_.AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11
  47     (root pool pda : solana_pubkey.Pubkey) (events : List Step11) : Prop :=
  48   Canonical11 pool pda → root ≠ pool →
  49   ∀ e ∈ events, pda ∈ e.signers → ∃ origin : PoolOrigin11,
  50     AspisContracts.RuntimeStackHeight.nested11 origin ∧
  51     processTrace5 pool origin.accounts origin.data [] = .ok (origin.answer,origin.log) ∧
  52     origin.log ≠ []
  53
  54 end AspisX2
  55 end
```

## docs/research/future-version/lean/refine/AspisVaultTraceComplete6.lean
SHA256 `0c9b1f1af586e1ed1219fc28889968d093b50d5d07ef39e54bc2d96fccc5dc6e`
```lean
   1 import AspisVaultReceiptGap5
   2 import AspisVaultConservationStatement4
   3
   4 /-! RUNTIME-CUSTODY21, adopted complete-trace paragraph, verbatim:
   5
   6 The ordered instruction/CPI/write trace is complete and faithful to validator
   7 execution, including every writable-account effect and success/failure result.
   8 Nested failed calls roll back to their entry states. Top-level instruction
   9 failure aborts instruction effects. Full transaction endpoints also contain
  10 fee effects and, for validated durable-nonce transactions, the retained nonce
  11 advance. These runtime preprocessing and rollback effects must instantiate
  12 `atom before entry` and `rollback before entry tentative rolledBack` in the
  13 new relation; no claim that failed physical post-state equals original pre-state
  14 is made.
  15
  16 This projection relates two RAW trees, not receipts or an amount equation.
  17 `validator` must be the actual complete validator tree, with the same raw write
  18 and instruction interpretations. Its physical instantiation remains a release
  19 obligation. Equality includes all atoms, call bodies, outcomes and endpoints.
  20 EntryOwner and RuntimeAtomic6 remain named and pending.
  21 -/
  22 noncomputable section
  23 namespace AspisRefine.Pool.VaultCons.Trace6
  24 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  25 attribute [local instance] Classical.propDecidable
  26
  27 abbrev Exec6 := solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState
  28 abbrev Writes6 := PhysicalAccountState → PhysicalAccountState → Prop
  29
  30 def Invoke6 (exec : Exec6) (ix : solana_instruction.Instruction)
  31     (_ : Slice solana_account_info.AccountInfo) (_ : List solana_pubkey.Pubkey)
  32     (b a : PhysicalAccountState) (success : Bool) (_ : Execution21) : Prop :=
  33   if success then exec ix b = some a else True
  34
  35 /-- Raw validator relation, including writes, recursive endpoints and errors.
  36 The relation is separately instantiated, not inferred from endpoint rows. -/
  37 def Raw6 (writes : Writes6) (exec : Exec6) (e : Execution21) : Prop :=
  38   e.Valid writes (Invoke6 exec)
  39
  40 end AspisRefine.Pool.VaultCons.Trace6
  41 namespace AspisX2
  42 open AspisRefine.Payment AspisRefine.Pool.VaultCons.Trace6
  43
  44 def _root_.AspisContracts.RUNTIME_CUSTODY21.traceComplete6
  45     (writes : Writes6) (exec : Exec6) (validator observed : Execution21) : Prop :=
  46   observed = validator ∧ Raw6 writes exec validator
  47 end AspisX2
  48 namespace AspisRefine.Pool.VaultCons.Trace6
  49 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  50 attribute [local instance] Classical.propDecidable
  51
  52 /-- Data only. Paths distinguish identical repeated instructions; ancestors
  53 are outermost first and exclude the current instruction. -/
  54 structure Occurrence6 where
  55   path : List Nat
  56   receipt : Receipt1
  57   before : PhysicalAccountState
  58   after : PhysicalAccountState
  59
  60 /-- Entry order. A failed enclosing call suppresses its WHOLE subtree from
  61 committed effects. The raw contract still retains that subtree and its result. -/
  62 def occurrences6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
  63     Execution21 → List Occurrence6
  64   | .atom _ _ => []
  65   | .seq a b => occurrences6 (path ++ [0]) ancestors a ++ occurrences6 (path ++ [1]) ancestors b
  66   | .call ix _ _ b a success body => if success then
  67       ⟨path,(ix,ancestors),b,a⟩ :: occurrences6 (path ++ [0]) (ancestors ++ [ix.program_id]) body
  68     else []
  69
  70 def touches6 (key : solana_pubkey.Pubkey) (o : Occurrence6) : Prop :=
  71   ∃ m ∈ o.receipt.1.accounts.val, m.pubkey = key
  72
  73 def vaultOccurrences6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Occurrence6 :=
  74   (occurrences6 [] [] e).filter (fun o => touches6 key o)
  75
  76 /-- This is precisely the Receipt1 list accepted by the unchanged round-4
  77 statement. Positions and duplicate instructions are retained by List.map. -/
  78 def receipts6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Receipt1 :=
  79   (vaultOccurrences6 key e).map Occurrence6.receipt
  80
  81 def flagged6 (pool key : solana_pubkey.Pubkey) (e : Execution21) : List (Receipt1 × Bool) :=
  82   (receipts6 key e).map (fun r => (r,decide (pool ∈ r.2)))
  83
  84 /-- COMPLETE ordered positional projection, stronger than set equality:
  85 no permutation, deduplication or ancestor replacement is permitted. -/
  86 theorem complete_ordered6 (writes : Writes6) (exec : Exec6)
  87     (validator observed : Execution21)
  88     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
  89     (key : solana_pubkey.Pubkey) :
  90     vaultOccurrences6 key observed =
  91       (occurrences6 [] [] validator).filter (fun o => touches6 key o) ∧
  92     receipts6 key observed = (vaultOccurrences6 key validator).map Occurrence6.receipt := by
  93   rcases complete with ⟨rfl,_⟩
  94   exact ⟨rfl,rfl⟩
  95
  96 theorem pool_ancestry6 (pool key : solana_pubkey.Pubkey) (e : Execution21)
  97     (r : Receipt1) (flag : Bool) (member : (r,flag) ∈ flagged6 pool key e) :
  98     flag = true ↔ pool ∈ r.2 := by
  99   obtain ⟨s,_,eq⟩ := List.mem_map.mp member
 100   cases eq
 101   simp
 102
 103 theorem failed_subtree6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey)
 104     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 105     (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (body : Execution21) :
 106     occurrences6 path ancestors (.call ix infos signers b a false body) = [] := rfl
 107
 108 /-- Raw instruction effects for every occurrence, with the SAME exec as the
 109 complete-trace row. No extra per-occurrence source-success premise is needed. -/
 110 theorem occurrence_exec6 (writes : Writes6) (exec : Exec6) (e : Execution21)
 111     (valid : Raw6 writes exec e) (path : List Nat)
 112     (ancestors : List solana_pubkey.Pubkey) (o : Occurrence6)
 113     (member : o ∈ occurrences6 path ancestors e) :
 114     exec o.receipt.1 o.before = some o.after := by
 115   induction e generalizing path ancestors with
 116   | atom b a => simp [occurrences6] at member
 117   | seq a b ia ib =>
 118     rcases List.mem_append.mp member with ha | hb
 119     · exact ia valid.1 _ _ ha
 120     · exact ib valid.2.1 _ _ hb
 121   | call ix infos signers b a success body ih =>
 122     cases success with
 123     | false => simp [occurrences6] at member
 124     | true =>
 125       rcases List.mem_cons.mp member with eq | later
 126       · subst o; exact valid.1
 127       · exact ih valid.2.1 _ _ later
 128
 129 /-- G1 applied to every selected Token occurrence on its EXISTING domain.
 130 Frozen-input coverage is deliberately not asserted. -/
 131 theorem occurrence_amountEffect6 (writes : Writes6) (exec : Exec6)
 132     (validator observed : Execution21)
 133     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 134     (token key : solana_pubkey.Pubkey)
 135     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 136     (o : Occurrence6) (member : o ∈ vaultOccurrences6 key observed)
 137     (program : o.receipt.1.program_id = token)
 138     (domain : NonNative3 token (o.before key)) :
 139     ∃ op, instructionOp3 o.receipt = some op ∧ RawEffect3 op key (o.before key) (o.after key) := by
 140   have raw : Raw6 writes exec observed := complete.1.symm ▸ complete.2
 141   exact spl o.receipt o.before o.after key program domain
 142     (occurrence_exec6 writes exec observed raw [] [] o (List.mem_filter.mp member).1)
 143
 144 /-- Scoped effect fold. Atoms are raw WRITE effects; successful invocations
 145 fold their full child execution. Failed invocations return their ENTRY state,
 146 without folding any tentative child effect into the enclosing execution.
 147 This does not add inclusive parent deltas to child deltas (double counting).
 148 The raw source effect at a successful call is exec ix entry, as proved above. -/
 149 def EffectFold6 (writes : Writes6) : Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
 150   | .atom _ _, b, a => writes b a
 151   | .seq x y, b, a => ∃ mid, EffectFold6 writes x b mid ∧ EffectFold6 writes y mid a
 152   | .call _ _ _ _ _ success body, b, a =>
 153       if success then EffectFold6 writes body b a else a = b
 154
 155 theorem endpoint_fold6 (writes : Writes6) (exec : Exec6) (e : Execution21)
 156     (valid : Raw6 writes exec e) : EffectFold6 writes e e.pre e.post := by
 157   induction e with
 158   | atom b a => exact valid
 159   | seq a b ia ib =>
 160     exact ⟨a.post,ia valid.1,valid.2.2 ▸ ib valid.2.1⟩
 161   | call ix infos signers b a success body ih =>
 162     cases success with
 163     | false => exact rfl
 164     | true =>
 165       have h := ih valid.2.1
 166       rw [valid.2.2.1,valid.2.2.2] at h
 167       exact h
 168
 169 /-- Amount endpoint is the observation of the same raw effect fold. This is
 170 an endpoint reconstruction, NOT the D/W/U conservation equation. RawEffect3
 171 for every successful Token occurrence is supplied by occurrence_amountEffect6.
 172 A flat sum/classification and Frozen coverage belong to later composition. -/
 173 theorem endpoint_amount_fold6 (writes : Writes6) (exec : Exec6)
 174     (validator observed : Execution21)
 175     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 176     (key : solana_pubkey.Pubkey) :
 177     ∃ endpoint, EffectFold6 writes observed observed.pre endpoint ∧
 178       endpoint = observed.post ∧ vaultAmount1 (endpoint key) = vaultAmount1 (observed.post key) := by
 179   exact ⟨observed.post,endpoint_fold6 writes exec observed (complete.1.symm ▸ complete.2),rfl,rfl⟩
 180
 181 /-- Domain of the EXISTING G1 projection, at every committed Token call.
 182 This is a caller/domain obligation, not Frozen coverage or an effect premise. -/
 183 def AmountDomain6 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
 184   | .atom _ _ => True
 185   | .seq a b => AmountDomain6 token key a ∧ AmountDomain6 token key b
 186   | .call ix _ _ b _ success body => if success then
 187       (ix.program_id = token → NonNative3 token (b key)) ∧ AmountDomain6 token key body
 188     else True
 189
 190 /-- Relational amount-effect fold. Inclusive Token effects summarize their
 191 scope once; other programs expand to their ordered children and raw WRITE
 192 steps. All descendants remain in receipts6 and receive their own G1 audit.
 193 This scope rule avoids adding inclusive parent effects to child effects.
 194 Deletion remains none, rather than silently becoming a surviving zero. -/
 195 def AmountFold6 (writes : Writes6) (token key : solana_pubkey.Pubkey)
 196     (ancestors : List solana_pubkey.Pubkey) : Execution21 → Option Nat → Option Nat → Prop
 197   | .atom _ _, input, output => ∃ b a, writes b a ∧
 198       vaultAmount1 (b key) = input ∧ vaultAmount1 (a key) = output
 199   | .seq x y, input, output => ∃ mid, AmountFold6 writes token key ancestors x input mid ∧
 200       AmountFold6 writes token key ancestors y mid output
 201   | .call ix _ _ _ _ success body, input, output =>
 202       if success then
 203         if ix.program_id = token then
 204           ∃ op b a, instructionOp3 (ix,ancestors) = some op ∧
 205             RawEffect3 op key b a ∧ vaultAmount1 b = input ∧ vaultAmount1 a = output
 206         else AmountFold6 writes token key (ancestors ++ [ix.program_id]) body input output
 207       else output = input
 208
 209 /-- Endpoint AMOUNT equals the scoped fold of G1 effects and raw writes.
 210 No D/W/U equation or unmatched-debit exclusion is assumed or concluded. -/
 211 theorem amount_effect_fold6 (writes : Writes6) (exec : Exec6)
 212     (token key : solana_pubkey.Pubkey)
 213     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 214     (e : Execution21) (valid : Raw6 writes exec e)
 215     (domain : AmountDomain6 token key e) (ancestors : List solana_pubkey.Pubkey) :
 216     AmountFold6 writes token key ancestors e
 217       (vaultAmount1 (e.pre key)) (vaultAmount1 (e.post key)) := by
 218   induction e generalizing ancestors with
 219   | atom b a => exact ⟨b,a,valid,rfl,rfl⟩
 220   | seq a b ia ib =>
 221     refine ⟨vaultAmount1 (a.post key),ia valid.1 domain.1 ancestors,?_⟩
 222     have result := ib valid.2.1 domain.2 ancestors
 223     rw [valid.2.2] at *
 224     exact result
 225   | call ix infos signers b a success body ih =>
 226     cases success with
 227     | false => exact rfl
 228     | true =>
 229       by_cases program : ix.program_id = token
 230       · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key program
 231           (domain.1 program) valid.1
 232         simp only [AmountFold6, ite_true, program, Execution21.pre, Execution21.post]
 233         exact ⟨op,b key,a key,decoded,effect,rfl,rfl⟩
 234       · have result := ih valid.2.1 domain.2 (ancestors ++ [ix.program_id])
 235         rw [valid.2.2.1,valid.2.2.2] at result
 236         simpa only [AmountFold6, ite_true, if_neg program, Execution21.pre, Execution21.post] using result
 237
 238 /-- Round-4 observations, indexed by transaction and then root occurrence.
 239 The record carries no balance assertion and does not alter Root13.events. -/
 240 def observations6 (key : solana_pubkey.Pubkey)
 241     (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) : Observations1 :=
 242   ts.map (fun t => t.2.map (fun r => receipts6 key r.1))
 243
 244 theorem observations_shape6 (key : solana_pubkey.Pubkey)
 245     (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) :
 246     (observations6 key ts).length = ts.length ∧
 247     ∀ t ∈ ts, (t.2.map (fun r => receipts6 key r.1)).length = t.2.length := by
 248   constructor
 249   · simp only [observations6, List.length_map]
 250   · intro t _; simp only [List.length_map]
 251
 252 /-- Positional transaction bridge to the exact lists accepted by Statement4.
 253 The complete-tree row is required for EACH actual root; the endpoint-only
 254 CommittedTrace13 package is reused, never claimed to imply completeness. -/
 255 theorem transaction_receipts6 (writes : Writes6) (exec : Exec6)
 256     (pool system token mint pda key : solana_pubkey.Pubkey)
 257     (initial : account_write.AccountCopyV1)
 258     (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
 259     (source : AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13
 260       pool system token mint pda key initial t)
 261     (validators : List Execution21)
 262     (complete : List.Forall₂
 263       (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) validators t.1.instructions) :
 264     t.2.map (fun r => receipts6 key r.1) = validators.map (receipts6 key) := by
 265   have helper : ∀ xs ys, List.Forall₂
 266       (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) xs ys → ys = xs := by
 267     intro xs ys h
 268     induction h with
 269     | nil => rfl
 270     | cons h _ ih => exact congrArg₂ List.cons h.1 ih
 271   have equal := helper _ _ complete
 272   rw [← equal,source.2.1,List.map_map]
 273   rfl
 274
 275 /-- Combined root G2 projection. The adopted raw trace and SPL contracts are
 276 explicit; AmountDomain6 repeats exactly the existing G1 input domain. -/
 277 theorem g2_6 (writes : Writes6) (exec : Exec6)
 278     (validator observed : Execution21)
 279     (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
 280     (pool token key : solana_pubkey.Pubkey)
 281     (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
 282     (domain : AmountDomain6 token key observed) :
 283     receipts6 key observed = receipts6 key validator ∧
 284     (∀ r flag, (r,flag) ∈ flagged6 pool key observed → (flag = true ↔ pool ∈ r.2)) ∧
 285     AmountFold6 writes token key [] observed
 286       (vaultAmount1 (observed.pre key)) (vaultAmount1 (observed.post key)) := by
 287   exact ⟨congrArg (receipts6 key) complete.1,
 288     fun r flag mem => pool_ancestry6 pool key observed r flag mem,
 289     amount_effect_fold6 writes exec token key spl observed (complete.1.symm ▸ complete.2) domain []⟩
 290
 291 /-- Inhabited without any source-success, amount or custody hypothesis. -/
 292 theorem satisfier6 (state : PhysicalAccountState) (exec : Exec6) :
 293     AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq exec (.atom state state) (.atom state state) :=
 294   ⟨rfl,rfl⟩
 295
 296 /-- The round-5 endpoint-indistinguishable bodies are distinguished by the
 297 complete-tree contract. This does not assert either synthetic tree is actual. -/
 298 theorem two_children_violator6 (writes : Writes6) (exec : Exec6)
 299     (ix first second : solana_instruction.Instruction)
 300     (infos : Slice solana_account_info.AccountInfo)
 301     (b mid a : PhysicalAccountState) :
 302     ¬ AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
 303       (.call ix infos [] b a true (.atom b a))
 304       (.call ix infos [] b a true (ReceiptGap5.twoChildren first second infos b mid a)) := by
 305   intro h
 306   have impossible := Execution21.call.inj h.1
 307   cases impossible.2.2.2.2.2.2
 308
 309 set_option pp.fullNames true
 310 set_option pp.piBinderNames true
 311 #check @complete_ordered6
 312 #check @pool_ancestry6
 313 #check @failed_subtree6
 314 #check @occurrence_exec6
 315 #check @occurrence_amountEffect6
 316 #check @endpoint_fold6
 317 #check @endpoint_amount_fold6
 318 #check @amount_effect_fold6
 319 #check @observations_shape6
 320 #check @transaction_receipts6
 321 #check @g2_6
 322 #check @satisfier6
 323 #check @two_children_violator6
 324 #print axioms complete_ordered6
 325 #print axioms pool_ancestry6
 326 #print axioms failed_subtree6
 327 #print axioms occurrence_exec6
 328 #print axioms occurrence_amountEffect6
 329 #print axioms endpoint_fold6
 330 #print axioms endpoint_amount_fold6
 331 #print axioms amount_effect_fold6
 332 #print axioms observations_shape6
 333 #print axioms transaction_receipts6
 334 #print axioms g2_6
 335 #print axioms satisfier6
 336 #print axioms two_children_violator6
 337 end AspisRefine.Pool.VaultCons.Trace6
 338 end
```

## docs/research/future-version/lean/refine/AspisStateRuntime6.lean
SHA256 `d153482a5a3b0966392822cb855a152cb7411d227e72be710aeedcf31cd96b49`
```lean
   1 import AspisStateDispatcherLogs5
   2 import contracts.RuntimeFaithful31
   3
   4 /-! Status: target not yet established.
   5 RuntimeFaithfulPool6 and RuntimeAtomic6 instantiate the already-adopted runtime
   6 class (OWNER-DECISIONS-20261117 item 7), per STATE round 6. They are hypotheses,
   7 not new axioms. All four primitive interpretations are exactly Faithful31's.
   8 The original RuntimeFaithful31 is neither edited nor strengthened. -/
   9 noncomputable section
  10 namespace AspisRefine.State.Runtime6
  11 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  12 open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
  13
  14 /-- Shared endpoint formula, indexed only by the computed successful logs.
  15 This definition is logical factoring, not a further runtime clause. -/
  16 def FaithfulLogs6 {R : Type} (successLogs : List (Entry R) → Prop)
  17     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  18     (verifier : InvocationPostState) (writePost : WriteDataPostState)
  19     (root : Execution21) : Prop :=
  20   root.RootSuccess → ∀ log, successLogs log →
  21     Endpoint unsigned signed verifier writePost log root
  22
  23 /-- Every committed successful emitted processor root: all keys and all
  24 AccountCopy fields equal the same ordered fold used by RuntimeFaithful31.
  25 The log is computed by round 5, never supplied as a preservation premise.
  26 As with RuntimeFaithful31, source/root occurrence identity is an application
  27 obligation; the row is universally parameterized by the selected occurrence. -/
  28 def _root_.AspisContracts.RuntimeFaithfulPool6
  29     (program : solana_pubkey.Pubkey)
  30     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  31     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  32     (verifier : InvocationPostState) (writePost : WriteDataPostState)
  33     (root : Execution21) : Prop :=
  34   FaithfulLogs6 (fun log => Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
  35     unsigned signed verifier writePost root
  36
  37 /-- Failed transaction atomicity over the Transaction21 BEFORE endpoint.
  38 This is literal whole-account equality, including lamports. It does not
  39 silently replace before with Transaction21.entry (the post-fee endpoint).
  40 It is recorded as the same adopted runtime class, as directed in round 6. -/
  41 def _root_.AspisContracts.RuntimeAtomic6 (transaction : Transaction21) : Prop :=
  42   transaction.committed = false → transaction.after = transaction.before
  43
  44 /-- The terminal instantiation of the shared formula is EXACTLY the existing
  45 RuntimeFaithful31, for arbitrary R and the original runtime instance. -/
  46 theorem terminal_instance_eq31 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  47     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  48     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R)
  49     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  50     (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21) :
  51     FaithfulLogs6 (fun log => ∃ after,
  52       run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log))
  53       unsigned signed verifier writePost root ↔
  54     AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime
  55       unsigned signed verifier writePost root := by
  56   constructor
  57   · intro row committed after log success
  58     exact row committed log ⟨after,success⟩
  59   · intro row committed log success
  60     obtain ⟨after,success⟩ := success
  61     exact row committed after log success
  62
  63 /-- All successful source roots have a computed log and its exact physical
  64 endpoint under the named general runtime hypothesis. No marker conclusion. -/
  65 theorem process_endpoint
  66     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  67     (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  68     (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21)
  69     (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data
  70       unsigned signed verifier writePost root)
  71     (committed : root.RootSuccess)
  72     (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
  73     ∃ log, Log5.processTrace5 program accounts data [] = .ok (.Ok (),log) ∧
  74       root.post = fold unsigned signed verifier writePost root.pre log := by
  75   obtain ⟨log,computed⟩ := Log5.process_success_logged program accounts data success
  76   exact ⟨log,computed,runtimeFaithfulPool6 committed log computed⟩
  77
  78 /-- Atomicity preserves every account, including accounts absent from all
  79 instruction account lists. No RootSuccess, marker type, or source assumption. -/
  80 theorem failed_transaction_unchanged (transaction : Transaction21)
  81     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  82     (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
  83     transaction.after key = transaction.before key :=
  84   congrFun (runtimeAtomic6 failed) key
  85
  86 /-- Requested owner/length/data projection, in fact for EVERY account on a
  87 failed transaction. The committed-success marker case is a separate obligation. -/
  88 theorem failed_transaction_fields (transaction : Transaction21)
  89     (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  90     (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
  91     (transaction.after key).copied_owner = (transaction.before key).copied_owner ∧
  92     (transaction.after key).copied_data.deref.val.length =
  93       (transaction.before key).copied_data.deref.val.length ∧
  94     (transaction.after key).copied_data = (transaction.before key).copied_data := by
  95   rw [failed_transaction_unchanged transaction runtimeAtomic6 failed key]
  96   exact ⟨rfl,rfl,rfl⟩
  97
  98 /-- Structural satisfier for a supplied ACTUAL successful processor log.
  99 No validity of the primitive interpretations or synthetic root is asserted. -/
 100 theorem pool_satisfier
 101     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 102     (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 103     (verifier : InvocationPostState) (writePost : WriteDataPostState)
 104     (entry : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
 105     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
 106     (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log)) :
 107     AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
 108       (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
 109         true (.atom entry (fold unsigned signed verifier writePost entry log))) := by
 110   intro _ other computed
 111   have he := Result.ok_injective (success.symm.trans computed)
 112   have hl := congrArg Prod.snd he
 113   dsimp only at hl
 114   subst other
 115   rfl
 116
 117 /-- A distinct endpoint violates the general row at the supplied actual log. -/
 118 theorem pool_endpoint_violator
 119     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 120     (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 121     (verifier : InvocationPostState) (writePost : WriteDataPostState)
 122     (entry final : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
 123     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey) (body : Execution21)
 124     (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
 125     (different : final ≠ fold unsigned signed verifier writePost entry log) :
 126     ¬ AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
 127       (.call ix accounts signers entry final true body) := by
 128   intro row
 129   exact different (row rfl log success)
 130
 131 /-- The existing carrier leaves rollback open; this row rules out precisely
 132 nonidentity failed endpoints, without imposing any successful-transaction clause. -/
 133 theorem atomic_iff (transaction : Transaction21) (failed : transaction.committed = false) :
 134     AspisContracts.RuntimeAtomic6 transaction ↔ transaction.rolledBack = transaction.before := by
 135   simp only [AspisContracts.RuntimeAtomic6,Transaction21.after,failed,Bool.false_eq_true,
 136     ↓reduceIte,true_implies]
 137
 138 set_option pp.fullNames true
 139 set_option pp.piBinderNames true
 140 #print AspisContracts.RuntimeFaithfulPool6
 141 #print FaithfulLogs6
 142 #print AspisContracts.RuntimeAtomic6
 143 #check @terminal_instance_eq31
 144 #check @process_endpoint
 145 #check @failed_transaction_unchanged
 146 #check @failed_transaction_fields
 147 #check @pool_satisfier
 148 #check @pool_endpoint_violator
 149 #check @atomic_iff
 150 #print axioms AspisContracts.RuntimeFaithfulPool6
 151 #print axioms AspisContracts.RuntimeAtomic6
 152 #print axioms terminal_instance_eq31
 153 #print axioms process_endpoint
 154 #print axioms failed_transaction_unchanged
 155 #print axioms failed_transaction_fields
 156 #print axioms pool_satisfier
 157 #print axioms pool_endpoint_violator
 158 #print axioms atomic_iff
 159 end AspisRefine.State.Runtime6
 160 end
```

## docs/research/future-version/lean/refine/AspisVaultConservationStatement1.lean
SHA256 `064fd16b126bca86929774e4d303ff470e8208deebcca33b0d55e71ae36dbaac`
```lean
   1 import AspisVaultTransactionSequence13
   2
   3 /-! VAULT-CONS round 1: a specification, NOT a conservation theorem.
   4 Receipts below are raw observations. Their complete physical/source linkage is
   5 an open obligation; no contract or hypothesis asserting conservation is added.
   6 The target is not asserted for arbitrary, invented receipt lists. -/
   7 noncomputable section
   8 namespace AspisRefine.Pool.VaultCons
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  10 open AspisRefine.Pool.VaultConfig.Split11
  11 open AspisRefine.Pool.VaultConfig.Sequence13
  12 attribute [local instance] Classical.propDecidable
  13
  14 /-- Mathematical little-endian decoding, with no machine-word arithmetic. -/
  15 def littleEndian1 : List U8 → Nat
  16   | [] => 0
  17   | b :: bs => b.val + 256 * littleEndian1 bs
  18
  19 /-- Amount is independent of Initialized/Frozen. Short/long images are outside
  20 this observation's domain, rather than silently decoding a missing byte as 0. -/
  21 def vaultAmount1 (a : account_write.AccountCopyV1) : Option Nat :=
  22   if a.copied_data.deref.val.length = 165 then
  23     some (littleEndian1 ((a.copied_data.deref.val.drop 64).take 8))
  24   else none
  25
  26 /-- Raw successful, committed-effect instruction observation: instruction and
  27 ALL invoking ancestors. Occurrences are positional list entries (duplicates
  28 are retained). Excluding rolled-back child effects needs runtime linkage. -/
  29 abbrev Receipt1 := solana_instruction.Instruction × List solana_pubkey.Pubkey
  30
  31 /-- Raw AccountMeta lookup; not an AccountInfo name or a token authority. -/
  32 def metaKey1 (ix : solana_instruction.Instruction) (n : Nat) : Option solana_pubkey.Pubkey :=
  33   (ix.accounts.slice.val[n]?).map (fun m => m.pubkey)
  34
  35 /-- Exact legacy Transfer (3), TransferChecked (12), MintTo (7), MintToChecked
  36 (14) wire shape. MintTo's account 0 is the mint, not a debited token account.
  37 Instruction success supplies mint/decimals/authority checks in later proofs. -/
  38 def decodedFlow1 (r : Receipt1) : Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) := do
  39   let ix := r.1
  40   let tag ← ix.data.slice.val.head?
  41   let checked := tag = 12#u8 ∨ tag = 14#u8
  42   if ix.data.slice.val.length ≠ (if checked then 10 else 9) then none else do
  43     let amount := littleEndian1 ((ix.data.slice.val.drop 1).take 8)
  44     if tag = 3#u8 ∨ tag = 12#u8 then
  45       let source ← metaKey1 ix 0
  46       let destination ← metaKey1 ix (if tag = 12#u8 then 2 else 1)
  47       some (false, some source, destination, amount)
  48     else if tag = 7#u8 ∨ tag = 14#u8 then
  49       let destination ← metaKey1 ix 1
  50       some (true, none, destination, amount)
  51     else none
  52
  53 /-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
  54 actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
  55 contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
  56 excluding them is a required conservation proof obligation. -/
  57 def contribution1 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  58   if r.1.program_id ≠ token then (0,0,0) else
  59   match decodedFlow1 r with
  60   | none => (0,0,0)
  61   | some (minted,source,destination,amount) =>
  62     if minted then (0,0,if destination = key then amount else 0)
  63     else if source = some destination then (0,0,0)
  64     else if pool ∈ r.2 then
  65       (if destination = key then amount else 0,
  66        if source = some key then amount else 0,0)
  67     else (0,0,if destination = key then amount else 0)
  68
  69 def totals1 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  70   rs.foldl (fun a r => let b := contribution1 pool token key r
  71     (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)
  72
  73 /-- No truncated Nat subtraction and no wraparound. Existential amounts must
  74 be exactly the two raw physical amount observations. -/
  75 def Balance1 (pool token key : solana_pubkey.Pubkey)
  76     (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  77   ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
  78     b + (totals1 pool token key rs).2.1 =
  79       a + (totals1 pool token key rs).1 + (totals1 pool token key rs).2.2
  80
  81 /-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
  82 identical observations cannot collapse into one map entry. -/
  83 abbrev Observations1 := List (List (List Receipt1))
  84
  85 def transactionBalances1 (pool token key : solana_pubkey.Pubkey) :
  86     List ObservedTransaction13 → Observations1 → Prop
  87   | [], [] => True
  88   | t :: ts, rs :: rss =>
  89       rs.length = t.2.length ∧
  90       List.Forall₂ (fun r receipts => Balance1 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
  91       Balance1 pool token key t.1.before t.1.after rs.flatten ∧
  92       transactionBalances1 pool token key ts rss
  93   | _, _ => False
  94
  95 /-- ONE target predicate: the accepted round-13 operational domain, plus the
  96 amount claim at every root, every transaction and the complete interval.
  97 This definition does not prove the predicate inhabited. Raw receipt linkage,
  98 D/W source attribution and amount semantics remain explicit record obligations.
  99 No conservation conclusion is used as a premise or adopted runtime contract. -/
 100 def VaultConservationStatement1 (pool system token mint pda key : solana_pubkey.Pubkey)
 101     (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
 102     (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
 103   Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
 104   (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
 105   Transactions13 ts before after ∧ before key = initial ∧
 106   transactionBalances1 pool token key ts observations ∧
 107   Balance1 pool token key before after observations.flatten.flatten
 108
 109 set_option pp.fullNames true
 110 set_option pp.piBinderNames true
 111 #print VaultConservationStatement1
 112 #print Balance1
 113 #print axioms littleEndian1
 114 #print axioms vaultAmount1
 115 #print axioms decodedFlow1
 116 #print axioms contribution1
 117 #print axioms totals1
 118 #print axioms Balance1
 119 #print axioms transactionBalances1
 120 #print axioms VaultConservationStatement1
 121 end AspisRefine.Pool.VaultCons
 122 end
```

## docs/research/future-version/lean/refine/AspisVaultConservationStatement4.lean
SHA256 `0009152e3c9f51c75d8e6db50c7e5118bc1655e7b0abfe78c240c0bce5d0c1af`
```lean
   1 import AspisVaultAmountEffect3
   2
   3 /-! Round 4 corrects the round-1 accounting specification (now superseded).
   4 Processor dependency: registry spl-token-interface 2.0.0 instruction.rs:497-513
   5 and 527-542: amount is the first eight bytes after the tag; checked forms also
   6 require a decimals byte; trailing bytes are ignored. instructionOp3 already
   7 implements this complete prefix domain, with decodedFlow1 as an exact-length
   8 fast path and fallbackOp3 for the rest. This projection keeps precisely its
   9 Transfer/TransferChecked and MintTo/MintToChecked cases. Burn/Close are NOT
  10 credits and remain visible to the classification theorem. No external decoder
  11 refinement or G2 receipt linkage is claimed. -/
  12 noncomputable section
  13 namespace AspisRefine.Pool.VaultCons
  14 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  15 open AspisRefine.Pool.VaultConfig.Split11
  16 open AspisRefine.Pool.VaultConfig.Sequence13
  17 attribute [local instance] Classical.propDecidable
  18
  19 def decodedFlow4 (r : Receipt1) :
  20     Option (Bool × Option solana_pubkey.Pubkey × solana_pubkey.Pubkey × Nat) :=
  21   match instructionOp3 r with
  22   | some (.transfer source dest n) => some (false, some source, dest, n)
  23   | some (.mint dest n) => some (true, none, dest, n)
  24   | _ => none
  25
  26 /-- (D,W,U). D/W are Pool-ancestry transfers, pending source attribution to
  27 actual deposit/withdrawal plans; MintTo always belongs to U. Self-transfers
  28 contribute zero. Unattributed debits are NOT subtracted from U or hidden here:
  29 excluding them is a required conservation proof obligation. -/
  30 def contribution4 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) : Nat × Nat × Nat :=
  31   if r.1.program_id ≠ token then (0,0,0) else
  32   match decodedFlow4 r with
  33   | none => (0,0,0)
  34   | some (minted,source,destination,amount) =>
  35     if minted then (0,0,if destination = key then amount else 0)
  36     else if source = some destination then (0,0,0)
  37     else if pool ∈ r.2 then
  38       (if destination = key then amount else 0,
  39        if source = some key then amount else 0,0)
  40     else (0,0,if destination = key then amount else 0)
  41
  42 def totals4 (pool token key : solana_pubkey.Pubkey) (rs : List Receipt1) : Nat × Nat × Nat :=
  43   rs.foldl (fun a r => let b := contribution4 pool token key r
  44     (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (0,0,0)
  45
  46 /-- No truncated Nat subtraction and no wraparound. Existential amounts must
  47 be exactly the two raw physical amount observations. -/
  48 def Balance4 (pool token key : solana_pubkey.Pubkey)
  49     (before after : PhysicalAccountState) (rs : List Receipt1) : Prop :=
  50   ∃ a b : Nat, vaultAmount1 (before key) = some a ∧ vaultAmount1 (after key) = some b ∧
  51     b + (totals4 pool token key rs).2.1 =
  52       a + (totals4 pool token key rs).1 + (totals4 pool token key rs).2.2
  53
  54 /-- Receipts are indexed POSITIONALLY by transaction and root, so repeated
  55 identical observations cannot collapse into one map entry. -/
  56 -- Observations1 is reused unchanged from round 1.
  57
  58 def transactionBalances4 (pool token key : solana_pubkey.Pubkey) :
  59     List ObservedTransaction13 → Observations1 → Prop
  60   | [], [] => True
  61   | t :: ts, rs :: rss =>
  62       rs.length = t.2.length ∧
  63       List.Forall₂ (fun r receipts => Balance4 pool token key r.1.pre r.1.post receipts) t.2 rs ∧
  64       Balance4 pool token key t.1.before t.1.after rs.flatten ∧
  65       transactionBalances4 pool token key ts rss
  66   | _, _ => False
  67
  68 /-- ONE target predicate: the accepted round-13 operational domain, plus the
  69 amount claim at every root, every transaction and the complete interval.
  70 This definition does not prove the predicate inhabited. Raw receipt linkage,
  71 D/W source attribution and amount semantics remain explicit record obligations.
  72 No conservation conclusion is used as a premise or adopted runtime contract. -/
  73 def VaultConservationStatement4 (pool system token mint pda key : solana_pubkey.Pubkey)
  74     (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
  75     (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
  76   Initial11 token mint pda initial ∧ Canonical11 pool pda ∧ token ≠ system ∧
  77   (∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t) ∧
  78   Transactions13 ts before after ∧ before key = initial ∧
  79   transactionBalances4 pool token key ts observations ∧
  80   Balance4 pool token key before after observations.flatten.flatten
  81
  82 set_option pp.fullNames true
  83 set_option pp.piBinderNames true
  84 #print decodedFlow4
  85 #print VaultConservationStatement4
  86 #print axioms VaultConservationStatement4
  87 end AspisRefine.Pool.VaultCons
  88 end
```

## docs/research/future-version/lean/refine/AspisVaultAmountEffect3.lean
SHA256 `f79c1cbcc08f041cdea07acd1e8dce2dbbbb174b39a48018f83fbea5075a2ce4`
```lean
   1 import AspisVaultConservationStatement1
   2
   3 /-! VAULT-CONS G1. Adopted row, verbatim (P1-ACC-ROUND21-CUSTODY;
   4 also AspisVaultFreezeGap10:11-25):
   5
   6 SPL-LEGACY-EXEC21:
   7 For the measured, deployed legacy Tokenkeg program, its successful instructions
   8 have the SPL Token state-transition semantics. In particular, for an existing,
   9 initialized, non-native token account whose token authority is the canonical
  10 Pool PDA (not a multisig or the system/incinerator special owner), a strict
  11 decrease in its amount at a token instruction is a Transfer/TransferChecked or
  12 Burn/BurnChecked from that account. Authority validation succeeds for its
  13 owner or its recorded delegate; for the delegate, the delegated allowance must
  14 cover the amount. For this non-multisig authority, validation requires the
  15 runtime signer privilege. Transfer to a distinct destination of the same mint
  16 subtracts the encoded amount from source and adds it to destination, with
  17 checked arithmetic; self-transfer does not create a strict debit. An error
  18 rolls back that instruction's changes. Token data cannot be changed directly
  19 by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
  20 image must be linked to these semantics at release.
  21
  22 Reference processor: solana-program/token at
  23 3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs.
  24 Transfer/Checked: 227-341, especially 307-320; MintTo/Checked: 521-582,
  25 566-580; Burn/Checked: 586-667,655-665; Close:671-709,1030-1045.
  26 Approve/Checked 344-391, Revoke 395-419, SetAuthority 423-517,
  27 Freeze/Thaw 713-753 preserve amount. InitializeAccount/2/3 83-142 reject
  28 an already initialized target; mint (27-60) / multisig (173-212) pack
  29 incompatible lengths. SyncNative 757-784 rejects a non-native target.
  30 GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
  31 AmountToUiAmount 818-833, UiAmountToAmount 837-852 write no amount.
  32 The program's Cargo.lock selects registry spl-token-interface 2.0.0,
  33 NOT its workspace interface 3.0.0. The selected decoder accepts suffixes.
  34 This is a successful-instruction projection, NOT a proof of the external
  35 Token implementation, physical receipt completeness or conservation. -/
  36 noncomputable section
  37 namespace AspisRefine.Pool.VaultCons
  38 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  39 attribute [local instance] Classical.propDecidable
  40
  41 inductive AmountOp3 where
  42   | transfer (source destination : solana_pubkey.Pubkey) (amount : Nat)
  43   | mint (destination : solana_pubkey.Pubkey) (amount : Nat)
  44   | burn (source : solana_pubkey.Pubkey) (amount : Nat)
  45   | close (source : solana_pubkey.Pubkey)
  46   | unchanged
  47
  48 def amountBytes3 (a : account_write.AccountCopyV1) : List U8 :=
  49   (a.copied_data.deref.val.drop 64).take 8
  50
  51 /-- Existing Initialized, non-native raw legacy image. Successful execution
  52 supplies all additional parser/mint/authority checks; no clean-authority,
  53 no-burn, ancestry or custody exclusion is assumed. -/
  54 def NonNative3 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  55   a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  56   a.copied_data.deref.val[108]? = some (1#u8) ∧
  57   (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)
  58
  59 /-- Decoder fallback on the COMPLETE successful domain. Suffixes are ignored
  60 by spl-token-interface 2.0.0 instruction.rs:477-576. Tags 0..24 exhaust this
  61 processor. Invalid/malformed instructions cannot have a successful instance.
  62 Unchanged includes SyncNative on some OTHER account; on this non-native target
  63 it rejects. Other account positions and aliases are settled by successful
  64 parsing/packing, not assumed distinct here. -/
  65 def fallbackOp3 (r : Receipt1) : Option AmountOp3 := do
  66   let tag ← r.1.data.slice.val.head?
  67   let t := tag.val
  68   let n := littleEndian1 ((r.1.data.slice.val.drop 1).take 8)
  69   if t = 3 ∨ t = 7 ∨ t = 8 ∨ t = 12 ∨ t = 14 ∨ t = 15 then
  70     if r.1.data.slice.val.length < (if t = 12 ∨ t = 14 ∨ t = 15 then 10 else 9)
  71       then none else
  72     if t = 3 ∨ t = 12 then do
  73       let source ← metaKey1 r.1 0
  74       let dest ← metaKey1 r.1 (if t = 12 then 2 else 1)
  75       pure (.transfer source dest n)
  76     else if t = 7 ∨ t = 14 then do
  77       let dest ← metaKey1 r.1 1
  78       pure (.mint dest n)
  79     else do
  80       let source ← metaKey1 r.1 0
  81       pure (.burn source n)
  82   else if t = 9 then do
  83     let source ← metaKey1 r.1 0
  84     pure (.close source)
  85   else if t ≤ 24 then pure .unchanged else none
  86
  87 /-- Reuse round 1's exact decoder on its domain, and extend to the source's
  88 suffix-accepting domain. No round-1 definition is changed. -/
  89 def instructionOp3 (r : Receipt1) : Option AmountOp3 :=
  90   match decodedFlow1 r with
  91   | some (false, some source, dest, n) => some (.transfer source dest n)
  92   | some (true, _, dest, n) => some (.mint dest n)
  93   | some (false, none, dest, n) => some (.mint dest n) -- unreachable for decodedFlow1
  94   | _ => fallbackOp3 r
  95
  96 /-- (credit,debit), before ancestry accounting. No truncated subtraction. -/
  97 def movement3 (key : solana_pubkey.Pubkey) : AmountOp3 → Nat × Nat
  98   | .transfer source dest n => if source = dest then (0,0) else
  99       (if dest = key then n else 0, if source = key then n else 0)
 100   | .mint dest n => (if dest = key then n else 0,0)
 101   | .burn source n => (0,if source = key then n else 0)
 102   | _ => (0,0)
 103
 104 /-- Raw amount projection of one successful Token instruction. Closing the
 105 selected non-native account requires ZERO and deletes its data on Solana;
 106 none is NOT a surviving zero-balance 165-byte account. All other cases keep a
 107 u64 amount; unchanged/irrelevant cases also preserve the eight bytes. -/
 108 def RawEffect3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
 109     (before after : account_write.AccountCopyV1) : Prop :=
 110   ∃ a : Nat, vaultAmount1 before = some a ∧ a < 2^64 ∧
 111     match op with
 112     | .close source => if source = key then
 113         a = 0 ∧ after.copied_data.deref.val = []
 114       else vaultAmount1 after = some a ∧ amountBytes3 after = amountBytes3 before
 115     | _ => ∃ b : Nat, vaultAmount1 after = some b ∧ b < 2^64 ∧
 116         b + (movement3 key op).2 = a + (movement3 key op).1 ∧
 117         (movement3 key op = (0,0) → amountBytes3 after = amountBytes3 before)
 118
 119 /-- Only for the augmented numeric ledger: a deleted account has numeric zero.
 120 RawEffect3 retains deletion separately; vaultAmount1 remains unchanged. -/
 121 def ledgerValue3 (a : account_write.AccountCopyV1) : Nat := (vaultAmount1 a).getD 0
 122
 123 end AspisRefine.Pool.VaultCons
 124 namespace AspisX2
 125 open AspisRefine.Pool.VaultCons AspisRefine.Payment
 126 /-- CONTRACT HYPOTHESIS projecting the adopted SPL-LEGACY-EXEC21 row.
 127 exec returns some ONLY for a successful committed-effect invocation; signers,
 128 metas/borrow identities, deployed program and complete occurrence linkage must
 129 be supplied by the later runtime instance. No D/W/U or final balance occurs.
 130 The scope is one instruction and the explicitly non-native Initialized domain.
 131 Errors/rollback and Frozen-input extension are outside this projection. -/
 132 def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
 133     (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
 134     (token : solana_pubkey.Pubkey) : Prop :=
 135   ∀ (r : Receipt1) (before after : PhysicalAccountState) (key : solana_pubkey.Pubkey), r.1.program_id = token →
 136     NonNative3 token (before key) → exec r.1 before = some after →
 137     ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key)
 138 end AspisX2
 139 end
```

## docs/research/future-version/lean/refine/contracts/RuntimeFaithful31.lean
SHA256 `4ef326485708a48bc872b8ea8a7bf99d23e5fcbd733b2dd51aa85105f2e8721b`
```lean
   1 import contracts.RuntimeCpi_children30
   2 import contracts.RuntimeCpi_poolInvokeFrame
   3 import contracts.RuntimeCpi_poolInvokeUnsignedFrame
   4 import contracts.RuntimeCpi_poolInvokeSignedFrame
   5
   6 /-! UNADOPTED owner proposal. This is the exhaustive account endpoint clause,
   7 not a replacement semantics for any CPI or write. The three CPI post functions
   8 and writePost are the SAME interpretations used by the separately adopted
   9 RuntimeCpi, copy-one/two, form-6 and poolWriteData contracts. They must be
  10 supplied from execution; choosing them to fit the endpoint proves no refinement.
  11 The scope is a selected successful root, not a transaction's later roots,
  12 rejected prefixes, return-data history or native history. -/
  13 noncomputable section
  14 namespace AspisRefine.Pool.Faithful31
  15 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  16 open Logged28 Combined30
  17
  18 /-- All seven Pool runtime methods use their actual ordered infos and seeds.
  19 Copy wrappers use the underlying invocation's account effect; their returned
  20 copies are governed by the existing visibility contracts. -/
  21 def poolEffect {R : Type} (unsigned : InvocationPostState)
  22     (signed : SignedInvocationPostState) (before : PhysicalAccountState) :
  23     CallRecord R → PhysicalAccountState
  24   | .invoke _ _ ix infos _ => unsigned ix infos before
  25   | .invoke_signed _ _ ix infos seeds _ => signed ix infos seeds before
  26   | .invoke_copy_v1 _ _ ix infos _ _ => unsigned ix infos before
  27   | .invoke_copy_two_v1 _ _ ix infos _ _ _ => unsigned ix infos before
  28   | .invoke_signed_copy_v1 _ _ ix infos seeds _ _ => signed ix infos seeds before
  29   | .invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before
  30   | .invoke_signed_copy_two_v1 _ _ ix infos seeds _ _ _ => signed ix infos seeds before
  31
  32 /-- WRITE does not invoke. Form 6 uses its own existing invocation post-state.
  33 The source successful-run scope propagates errors; no failed-wrapper rollback
  34 claim is made by this definition. -/
  35 def effect {R : Type} (unsigned : InvocationPostState)
  36     (signed : SignedInvocationPostState) (verifier : InvocationPostState)
  37     (writePost : WriteDataPostState) (before : PhysicalAccountState) :
  38     Entry R → PhysicalAccountState
  39   | .pool c => poolEffect unsigned signed before c
  40   | .verifier (.invoke_for_return_data _ _ ix infos _) => verifier ix infos before
  41   | .WRITE account start stop bytes _ => writePost account start stop bytes before
  42
  43 /-- Equality is over ALL keys and all AccountCopy fields, including accounts
  44 not passed to an instruction. No write-only or selected-marker projection. -/
  45 def fold {R : Type} (unsigned : InvocationPostState)
  46     (signed : SignedInvocationPostState) (verifier : InvocationPostState)
  47     (writePost : WriteDataPostState) (entry : PhysicalAccountState)
  48     (log : List (Entry R)) : PhysicalAccountState :=
  49   log.foldl (effect unsigned signed verifier writePost) entry
  50
  51 /-- The bare endpoint assertion, separated for structural tests. -/
  52 def Endpoint {R : Type} (unsigned : InvocationPostState)
  53     (signed : SignedInvocationPostState) (verifier : InvocationPostState)
  54     (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21) : Prop :=
  55   root.post = fold unsigned signed verifier writePost root.pre log
  56
  57 end AspisRefine.Pool.Faithful31
  58 namespace AspisX2
  59 open Aeneas Aeneas.Std AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
  60 open AspisRefine.Payment
  61
  62 /-- ONE proposed runtime question. For the selected committed successful Pool
  63 terminal instruction, the FINAL accounts equal the ordered combined-log fold
  64 from ENTRY. No unlogged account transition can change that endpoint. Source
  65 success and RootSuccess identify the domain, not an assumed marker property.
  66 This clause neither adopts itself nor assumes the correctness of its supplied
  67 primitive interpretations. Apply it only with the existing boundary contracts. -/
  68 def _root_.AspisContracts.RuntimeFaithful31 {R : Type}
  69     (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
  70     (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  71     (slot : U64) (rent : solana_rent.Rent) (runtime : R)
  72     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  73     (verifier : InvocationPostState) (writePost : WriteDataPostState)
  74     (root : Execution21) : Prop :=
  75   root.RootSuccess → ∀ after log,
  76     run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log) →
  77     Endpoint unsigned signed verifier writePost log root
  78
  79 end AspisX2
  80 namespace AspisRefine.Pool.Faithful31
  81 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  82 open Logged28 Combined30
  83
  84 /-- A structural satisfier for an ACTUAL supplied successful combined log.
  85 It asserts no validity of the synthetic root's body or primitive semantics. -/
  86 theorem satisfier {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  87     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  88     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
  89     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  90     (verifier : InvocationPostState) (writePost : WriteDataPostState)
  91     (entry : PhysicalAccountState) (log : List (Entry R))
  92     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
  93     (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
  94     AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
  95       unsigned signed verifier writePost
  96       (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
  97         true (.atom entry (fold unsigned signed verifier writePost entry log))) := by
  98   intro _ s' log' h'
  99   have he := Result.ok_injective (h.symm.trans h')
 100   have hl := congrArg Prod.snd he
 101   dsimp only at hl
 102   subst log'
 103   rfl
 104
 105 /-- Unlike children-only clauses, endpoint equality rejects any distinct final
 106 state, including a trailing atom, without inspecting that atom's label. -/
 107 theorem changed_endpoint_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 108     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 109     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
 110     (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 111     (verifier : InvocationPostState) (writePost : WriteDataPostState)
 112     (entry final : PhysicalAccountState) (log : List (Entry R))
 113     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
 114     (body : Execution21)
 115     (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log))
 116     (different : final ≠ fold unsigned signed verifier writePost entry log) :
 117     ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
 118       unsigned signed verifier writePost
 119       (.call ix accounts signers entry final true body) := by
 120   intro row
 121   exact different (row rfl s log h)
 122
 123 /-- The contract has no hidden restriction to accounts mentioned in the log. -/
 124 theorem endpoint_at_every_key {R : Type} (unsigned : InvocationPostState)
 125     (signed : SignedInvocationPostState) (verifier : InvocationPostState)
 126     (writePost : WriteDataPostState) (log : List (Entry R)) (root : Execution21)
 127     (h : Endpoint unsigned signed verifier writePost log root)
 128     (key : solana_pubkey.Pubkey) :
 129     root.post key = fold unsigned signed verifier writePost root.pre log key :=
 130   congrFun h key
 131
 132 /-- Synthetic identity interpretations, used ONLY to test the endpoint formula.
 133 They are not asserted to satisfy poolWriteData or copy visibility on a real run. -/
 134 def identityUnsigned : InvocationPostState := fun _ _ s => s
 135 def identitySigned : SignedInvocationPostState := fun _ _ _ s => s
 136 def identityWrite : WriteDataPostState := fun _ _ _ _ s => s
 137
 138 theorem identity_fold {R : Type} (entry : PhysicalAccountState) (log : List (Entry R)) :
 139     fold identityUnsigned identitySigned identityUnsigned identityWrite entry log = entry := by
 140   unfold fold
 141   induction log generalizing entry with
 142   | nil => rfl
 143   | cons e es ih =>
 144     have he : effect identityUnsigned identitySigned identityUnsigned identityWrite entry e = entry := by
 145       cases e with
 146       | pool c => cases c <;> rfl
 147       | verifier v => cases v; rfl
 148       | WRITE _ _ _ _ _ => rfl
 149     rw [List.foldl_cons,he]
 150     exact ih entry
 151
 152 /-- Same 208/209-byte physical endpoints as STATE's sizedState witness.
 153 Only small width-generic numerals are evaluated here. -/
 154 def sized (program : solana_pubkey.Pubkey) (n : Nat) (bound : n ≤ Usize.max) :
 155     PhysicalAccountState := fun _ =>
 156   { copied_owner := program
 157     copied_lamports := 0#u64
 158     copied_data := ⟨Slice.from (List.replicate n (0#u8)) (by simpa using bound)⟩ }
 159
 160 def entry208 (program : solana_pubkey.Pubkey) : PhysicalAccountState :=
 161   sized program 208 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;>
 162     norm_num [U32.max,U64.max,U32.numBits,U64.numBits])
 163 def final209 (program : solana_pubkey.Pubkey) : PhysicalAccountState :=
 164   sized program 209 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;>
 165     norm_num [U32.max,U64.max,U32.numBits,U64.numBits])
 166
 167 /-- Named 209-byte endpoint test, retaining the supplied nonempty source log's
 168 CPI children and appending STATE's trailing atom. This tests the proposed row's
 169 logical content, not joint satisfiability of the adopted primitive contracts.
 170 The general changed_endpoint_violator above applies to those actual supplied
 171 interpretations once their fold is proved. -/
 172 theorem endpoint209_violator {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
 173     (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 174     (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
 175     (log : List (Entry R)) (frames : InvokeRecord R → FrameData)
 176     (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
 177     (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
 178     ¬ AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
 179       identityUnsigned identitySigned identityUnsigned identityWrite
 180       (.call ix accounts signers (entry208 program) (final209 program) true
 181         (.seq (invokeBody (entry208 program) frames (invokes log))
 182           (.atom (entry208 program) (final209 program)))) := by
 183   apply changed_endpoint_violator inst program accounts data slot rent r s
 184     identityUnsigned identitySigned identityUnsigned identityWrite _ _ log ix signers _ h
 185   rw [identity_fold]
 186   intro he
 187   have hn := congrArg (fun st : PhysicalAccountState =>
 188     (st program).copied_data.deref.val.length) he
 189   simp only [final209,entry208,sized,alloc.vec.Vec.deref,alloc.vec.Vec.val,
 190     Slice.from_val,List.length_replicate] at hn
 191   omega
 192
 193 #print axioms identity_fold
 194 #print axioms endpoint209_violator
 195 #print axioms poolEffect
 196 #print axioms effect
 197 #print axioms fold
 198 #print axioms AspisContracts.RuntimeFaithful31
 199 #print axioms satisfier
 200 #print axioms changed_endpoint_violator
 201 #print axioms endpoint_at_every_key
 202 end AspisRefine.Pool.Faithful31
 203 end
```

## docs/research/future-version/lean/refine/contracts/RuntimePoolNestedOutcome15.lean
SHA256 `c33588b75a7e5cd061ce2891bd742af35951c04e37aff13873cb5a2bffbcdf7a`
```lean
   1 import AspisVaultNestedResult15
   2 import AspisVaultTraceComplete6
   3
   4 /-! NAMED PENDING, NOT ADOPTED. Round-15 fallback: only the raw success/source
   5 success implication at a nested Pool frame. No raw-child equality, absence of
   6 children, signer absence, or account endpoint is asserted by this row.
   7
   8 Motivation: Pool pin 25693841f3e, processor.rs:1087-1100,1248-1265. The gate
   9 precedes every handler. RuntimeStackHeight row 66 and SdkConstant row 30 supply
  10 the deployed height equations. The adopted successful-only endpoint rows do
  11 not link a rejected source invocation to the raw call's success flag.
  12
  13 Application must identify this very invocation, its actual account infos,
  14 instruction bytes, height and deployed source. Forwarding is unrestricted.
  15 Execution21.post already rolls back a false call; no whole-transaction
  16 RuntimeAtomic6 assertion is added here. -/
  17 noncomputable section
  18 namespace AspisX2
  19 open Aeneas Aeneas.Std AspisRefine.Payment
  20
  21 /-- At this nested Pool boundary, raw success must imply emitted processor
  22 success. This is the exact rejected-call outcome path missing from the
  23 successful endpoint clause, not a general execution/log correspondence row. -/
  24 def _root_.AspisContracts.RuntimePoolNestedOutcome15
  25     (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  26   | .call ix accounts _ _ _ success _ =>
  27       ix.program_id = pool →
  28       processor.runtime_stack_height_v1 = .ok height →
  29       solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
  30       height ≠ top → success = true →
  31       processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())
  32   | _ => True
  33 end AspisX2
  34
  35 namespace AspisRefine.Pool.VaultCons.Hybrid15
  36 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  37 open Trace6
  38
  39 /-- Failed calls satisfy the proposed implication independently of any
  40 endpoint, body or source equation. This is a logical witness, not adoption. -/
  41 theorem nested_outcome_satisfier15
  42     (pool : solana_pubkey.Pubkey) (height top : Usize)
  43     (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
  44     (signers : List solana_pubkey.Pubkey) (before tentative : PhysicalAccountState)
  45     (body : Execution21) :
  46     AspisContracts.RuntimePoolNestedOutcome15 pool height top
  47       (.call ix accounts signers before tentative false body) := by
  48   intro _ _ _ _ impossible
  49   cases impossible
  50
  51 /-- Every purported raw-successful nested Pool invocation violates this row
  52 under the adopted height observations, even with an unchanged endpoint. -/
  53 theorem nested_outcome_violator15
  54     (pool : solana_pubkey.Pubkey) (height top : Usize)
  55     (stack : processor.runtime_stack_height_v1 = .ok height)
  56     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  57     (nested : height ≠ top)
  58     (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
  59     (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  60     (before tentative : PhysicalAccountState) (body : Execution21) :
  61     ¬ AspisContracts.RuntimePoolNestedOutcome15 pool height top
  62       (.call ix accounts signers before tentative true body) := by
  63   intro row
  64   exact nested_not_success15 pool accounts ix.data.slice height top stack constant nested
  65     (row program stack constant nested rfl)
  66
  67 /-- Conditional closure of the ONE nested frame: its effective whole-account
  68 endpoint is its entry, and none of its forwarded descendants contributes a
  69 committed-effect occurrence. No assertion that its raw body is empty. -/
  70 theorem nested_effective_identity15
  71     (pool : solana_pubkey.Pubkey) (height top : Usize)
  72     (stack : processor.runtime_stack_height_v1 = .ok height)
  73     (constant : solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top)
  74     (nested : height ≠ top)
  75     (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
  76     (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  77     (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
  78     (row : AspisContracts.RuntimePoolNestedOutcome15 pool height top
  79       (.call ix accounts signers before tentative success body))
  80     (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
  81     success = false ∧
  82       (Execution21.call ix accounts signers before tentative success body).post = before ∧
  83       occurrences6 path ancestors (.call ix accounts signers before tentative success body) = [] := by
  84   cases success with
  85   | false => exact ⟨rfl,rfl,rfl⟩
  86   | true => exact False.elim (nested_outcome_violator15 pool height top stack constant nested
  87       ix program accounts signers before tentative body row)
  88
  89 set_option pp.fullNames true
  90 set_option pp.piBinderNames true
  91 #check @nested_outcome_satisfier15
  92 #check @nested_outcome_violator15
  93 #check @nested_effective_identity15
  94 #print axioms nested_outcome_satisfier15
  95 #print axioms nested_outcome_violator15
  96 #print axioms nested_effective_identity15
  97 end AspisRefine.Pool.VaultCons.Hybrid15
  98 end
```

## docs/research/future-version/lean/refine/contracts/SdkTypeModels_poolPubkeyBytes.lean
SHA256 `a98ade98a3ab52373cf14753a8f7731dd7e43d3d0930c41419398aa91c632dbe`
```lean
   1 import AspisX2.Funs
   2
   3 /-! Pool SdkTypeModels, solana-pubkey 2.4.0: Pubkey is a 32-byte value;
   4 new_from_array constructs that value and to_bytes returns it (lib.rs).
   5 This is the inverse law for successful observations, not a PDA law. -/
   6 namespace AspisX2
   7 open Aeneas Aeneas.Std
   8
   9 def _root_.AspisContracts.SdkTypeModels.poolPubkeyBytes : Prop :=
  10   (∀ key bytes, solana_pubkey.Pubkey.to_bytes key = .ok bytes →
  11     solana_pubkey.Pubkey.new_from_array bytes = .ok key) ∧
  12   (∀ bytes, ∃ key, solana_pubkey.Pubkey.new_from_array bytes = .ok key ∧
  13     solana_pubkey.Pubkey.to_bytes key = .ok bytes)
  14
  15 #print axioms AspisContracts.SdkTypeModels.poolPubkeyBytes
  16 end AspisX2
```

## docs/research/future-version/lean/refine/contracts/SdkTypeModels_poolPubkeyEq.lean
SHA256 `92e569dcede36851cd15735448ef345f8a9a6ed9a16dd749b1fd3c97b0ffd572`
```lean
   1 import AspisX2.Funs
   2
   3 /-! Pool SdkTypeModels (HM-A), Pubkey PartialEq::eq. solana-pubkey 2.4.0
   4 src/lib.rs derives PartialEq for the 32-byte value. The same contract as the
   5 verifier item, resolved inside the Pool namespace for packaging stability. -/
   6 namespace AspisX2
   7 open Aeneas Aeneas.Std Classical
   8 noncomputable section
   9
  10 def _root_.AspisContracts.SdkTypeModels.poolPubkeyEq : Prop :=
  11   ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok (decide (p = q))
  12
  13 #print axioms AspisContracts.SdkTypeModels.poolPubkeyEq
  14 end
  15 end AspisX2
```

## docs/research/future-version/lean/refine/contracts/SPL_LEGACY_EXEC21_amountEffectAt.lean
SHA256 `ba31c7d1dbbd12df231ea99d9584a5b11a44b8ee73ce0601716eadc2972f5992`
```lean
   1 import contracts.RuntimeCpi_copyOccurrence1
   2 import AspisVaultAmountEffect3
   3
   4 /-! Re-encoding of SPL-LEGACY-EXEC21 (AspisVaultAmountEffect3:6-22).
   5 No new adoption. Success is the selected call constructor's flag; both
   6 physical states belong to that call. Source/list provenance is a caller duty. -/
   7 namespace AspisX2
   8 open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1
   9 open AspisRefine.Pool.VaultCons
  10
  11 def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt
  12     (token : solana_pubkey.Pubkey) (calls : List Execution21) (n : Nat)
  13     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  14     (root : Execution21) : Prop :=
  15   ReachedCall calls n ix infos root → ix.program_id = token →
  16   ∀ key, NonNative3 token (root.pre key) →
  17     ∃ op, instructionOp3 (ix,[]) = some op ∧ RawEffect3 op key (root.pre key) (root.post key)
  18 end AspisX2
```
