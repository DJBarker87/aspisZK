# Round 5 immutable statement inputs
Revision `4f1f1e0df84098e3ffe30abe55126ce2d6b7962e`. Read-only inspection; no unchanged compilation.

## docs/research/future-version/lean/refine/AspisVaultPhysicalStatement4.lean
SHA256 `cb837375f6f51b0af6ce28e68a1d17b973233bf3eeba24586b77d82c98ea278c`
```lean
   1  import AspisVaultSequenceSolvency17
   2
   3  /-! Round 4, A only. Physical Layer 2 statement, NOT a proved solvency theorem.
   4  The lead's Layer 1 / Layer 2 / join architecture is a proposal to the owner.
   5  No emitted external FUNCTION occurs in these definitions. The old amount
   6  observer, receipt decoder and D/W/U sums and their carriers are unchanged.
   7  The unconditional changing-transfer satisfier must precede any proof. -/
   8  noncomputable section
   9  namespace AspisRefine.BorrowFix4
  10  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  11  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  12  open AspisRefine.Pool.VaultCons.Sequence17
  13  open AspisRefine.Pool.VaultConfig.Sequence13
  14  attribute [local instance] Classical.propDecidable
  15
  16  /-- Selected vault data frames; atoms describe direct writes, not callees.
  17  Token calls are summarized once. Failed scopes suppress tentative descendants.
  18  A nested Pool scope is handled ONLY by Nested4, never by assuming its body safe. -/
  19  def Frames4 (pool token key : solana_pubkey.Pubkey)
  20      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  21    | .atom b a => (a key).copied_data = (b key).copied_data
  22    | .seq a b => Frames4 pool token key ancestors a ∧ Frames4 pool token key ancestors b
  23    | .call ix _ _ _ _ success body =>
  24        success = true → ix.program_id ≠ token →
  25        (ix.program_id = pool → ancestors = []) →
  26        Frames4 pool token key (ancestors ++ [ix.program_id]) body
  27
  28  /-- Physical endpoint linkage, independent of source functions and outcomes. -/
  29  def Endpoints4 (pool token : solana_pubkey.Pubkey)
  30      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  31    | .atom _ _ => True
  32    | .seq a b => a.post = b.pre ∧ Endpoints4 pool token ancestors a ∧ Endpoints4 pool token ancestors b
  33    | .call ix _ _ b a success body =>
  34        success = true → ix.program_id ≠ token →
  35        (ix.program_id = pool → ancestors = []) →
  36        body.pre = b ∧ body.post = a ∧ Endpoints4 pool token (ancestors ++ [ix.program_id]) body
  37
  38  /-- Direct physical nested rejection. No global stack-height observation.
  39  The actual tree path, including non-Pool ancestors, determines nesting. -/
  40  def Nested4 (pool token : solana_pubkey.Pubkey)
  41      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  42    | .atom _ _ => True
  43    | .seq a b => Nested4 pool token ancestors a ∧ Nested4 pool token ancestors b
  44    | .call ix _ _ _ _ success body =>
  45        (ix.program_id = pool → ancestors ≠ [] → success = false) ∧
  46        (success = true → ix.program_id ≠ token →
  47          Nested4 pool token (ancestors ++ [ix.program_id]) body)
  48
  49  /-- Selected successful Token occurrence, its own before and after.
  50  This is amountEffectAt's physical consequent specialized to the selected vault;
  51  there is no exec function, no source success equation and no alternate before.
  52  The post width excludes treating a closed account as a surviving zero. -/
  53  def TokenEffects4 (pool token key : solana_pubkey.Pubkey)
  54      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  55    | .atom _ _ => True
  56    | .seq a b => TokenEffects4 pool token key ancestors a ∧ TokenEffects4 pool token key ancestors b
  57    | .call ix _ _ b a success body =>
  58        (ix.program_id = token → success = true →
  59          NonNative3 token (b key) ∧ (a key).copied_data.deref.val.length = 165 ∧
  60          ∃ op, instructionOp3 (ix,ancestors) = some op ∧ RawEffect3 op key (b key) (a key)) ∧
  61        (success = true → ix.program_id ≠ token →
  62          (ix.program_id = pool → ancestors = []) →
  63          TokenEffects4 pool token key (ancestors ++ [ix.program_id]) body)
  64
  65  /-- Physical classification of this occurrence, before any summation.
  66  Pool instructions have source-allowed transfer/unchanged opcodes. A foreign
  67  Token occurrence has zero raw debit: this is the one-execution custody/signer
  68  exclusion obligation, NOT an assumed root or transaction balance equation. -/
  69  def Scope4 (pool token key : solana_pubkey.Pubkey)
  70      (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  71    | .atom _ _ => True
  72    | .seq a b => Scope4 pool token key ancestors a ∧ Scope4 pool token key ancestors b
  73    | .call ix _ _ _ _ success body =>
  74        (ix.program_id = token → success = true → ∀ op,
  75          instructionOp3 (ix,ancestors) = some op →
  76          (pool ∈ ancestors → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
  77          (pool ∉ ancestors → (movement3 key op).2 = 0)) ∧
  78        (success = true → ix.program_id ≠ token →
  79          (ix.program_id = pool → ancestors = []) →
  80          Scope4 pool token key (ancestors ++ [ix.program_id]) body)
  81
  82  /-- All premises are local physical statements. No invariant/conservation
  83  conclusion is stored. Failed transaction flow is empty, never its attempted log. -/
  84  def PhysicalTransaction4 (pool token key : solana_pubkey.Pubkey)
  85      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  86    (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  87    if t.1.committed then
  88      t.1.instructions = t.2.map Prod.fst ∧
  89      Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  90      rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
  91      ∀ r ∈ t.2, r.1.RootSuccess ∧ Endpoints4 pool token [] r.1 ∧
  92        Frames4 pool token key [] r.1 ∧ Nested4 pool token [] r.1 ∧
  93        TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  94    else rss = []
  95
  96  /-- Exactly the old physical solvency conclusion, with unchanged observers,
  97  sequenceSum17, deposits16 and debits16. Failed transactions may now occur. -/
  98  def SolvencyConclusion4 (pool token key : solana_pubkey.Pubkey)
  99      (observations : Observations1) (before after : PhysicalAccountState) : Prop :=
 100    ∃ aBase aEnd : Nat,
 101      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
 102      aBase + sequenceSum17 (deposits16 pool token key) observations ≤
 103        aEnd + sequenceSum17 (debits16 pool token key) observations
 104
 105  /-- A statement to be proved AFTER the unconditional joint satisfier and teeth.
 106  Initial width is the amount observer's physical post-initialization domain;
 107  canonicality/custody/entry reads are Layer 1 duties for deriving Scope4/frames,
 108  not opaque-function hypotheses on a sequence. -/
 109  def Layer2Statement4 : Prop :=
 110    ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
 111      (ts : List ObservedTransaction13) (observations : Observations1)
 112      (before after : PhysicalAccountState),
 113      initial.copied_data.deref.val.length = 165 →
 114      before key = initial → Transactions13 ts before after →
 115      List.Forall₂ (PhysicalTransaction4 pool token key) ts observations →
 116      SolvencyConclusion4 pool token key observations before after
 117
 118  #print Layer2Statement4
 119  #print PhysicalTransaction4
 120  #print axioms Layer2Statement4
 121  end AspisRefine.BorrowFix4
 122  end
```

## docs/research/future-version/lean/refine/AspisTransactionRealisation21.lean
SHA256 `68d5f381757e84b8b896c45b2f8124ee0d3272a419c7fffc6a74f501f276c1ed`
```lean
   1  import AspisPaymentExperiment19
   2  import AspisPaymentPhysicalEvent19
   3
   4  set_option autoImplicit false
   5  noncomputable section
   6  namespace AspisRefine.Payment
   7  open Aeneas Aeneas.Std AspisX2
   8
   9  /-- Ordered invocation tree. Atoms include direct account writes; calls include
  10  CPIs and their complete child execution. No disjoint-account premise. -/
  11  inductive Execution21 where
  12    | atom (before after : PhysicalAccountState)
  13    | call (ix : solana_instruction.Instruction)
  14        (accounts : Slice solana_account_info.AccountInfo)
  15        (signers : List solana_pubkey.Pubkey)
  16        (before tentative : PhysicalAccountState) (success : Bool) (body : Execution21)
  17    | seq (first second : Execution21)
  18
  19  def Execution21.pre : Execution21 → PhysicalAccountState
  20    | .atom b _ => b
  21    | .call _ _ _ b _ _ _ => b
  22    | .seq a _ => a.pre
  23
  24  def Execution21.post : Execution21 → PhysicalAccountState
  25    | .atom _ a => a
  26    | .call _ _ _ b a success _ => if success then a else b
  27    | .seq _ b => b.post
  28
  29  /-- `atom` and `invoke` are the separately open validator semantics, NOT an
  30  arbitrary permission to mutate state. Instantiating them with actual validator
  31  execution is CUSTODY-TRACE20. The invocation row sees the complete child tree. -/
  32  def Execution21.Valid
  33      (atom : PhysicalAccountState → PhysicalAccountState → Prop)
  34      (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
  35        List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
  36        Bool → Execution21 → Prop) : Execution21 → Prop
  37    | .atom b a => atom b a
  38    | .call ix accounts signers b a success body =>
  39        invoke ix accounts signers b a success body ∧ body.Valid atom invoke ∧
  40        body.pre = b ∧ body.post = a
  41    | .seq a b => a.Valid atom invoke ∧ b.Valid atom invoke ∧ a.post = b.pre
  42
  43  /-- Each transaction instruction is a root call. Failed CPIs may be caught;
  44  a failed root aborts the transaction. -/
  45  def Execution21.RootSuccess : Execution21 → Prop
  46    | .call _ _ _ _ _ success _ => success = true
  47    | _ => False
  48
  49  inductive Thread21 : List Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
  50    | nil (s) : Thread21 [] s s
  51    | cons (e es b a) : e.pre = b → Thread21 es e.post a → Thread21 (e :: es) b a
  52
  53  /-- Complete transaction endpoints. Entry includes validator preprocessing
  54  (fees); rolledBack retains the runtime-specified fee/nonce effects on failure.
  55  Neither is silently equated to the original pre-state. -/
  56  structure Transaction21 where
  57    instructions : List Execution21
  58    before : PhysicalAccountState
  59    entry : PhysicalAccountState
  60    tentative : PhysicalAccountState
  61    rolledBack : PhysicalAccountState
  62    committed : Bool
  63
  64  def Transaction21.after (t : Transaction21) : PhysicalAccountState :=
  65    if t.committed then t.tentative else t.rolledBack
  66
  67  /-- Exact selected-root identity and source outcome. This is an operational
  68  source/validator realization target, not a custody or field-agreement axiom.
  69  It covers rejection as well as success, and does not mention payouts. -/
  70  def SourceCall21 (r : PaymentRun19) : Execution21 → Prop
  71    | .call ix accounts _ _ _ success _ =>
  72        ix.program_id = r.program ∧ ix.data.slice = r.data ∧ accounts = r.accounts ∧
  73        ∃ result,
  74          pair_forest.process_pair_forest_terminal_v1
  75            processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
  76            r.program r.accounts r.data r.slot r.rent r.before = .ok (result,r.after) ∧
  77          success = (match result with | .Ok _ => true | .Err _ => false)
  78    | _ => False
  79
  80  /-- Full ordered transaction with one selected top-level Pool call. Other
  81  instructions may touch the SAME vault and destination. All physical endpoints
  82  are threaded, including child CPI endpoints and rollback. `SourceCall21` must
  83  be justified from validator/source execution, not manufactured from a payout. -/
  84  def TransactionRealisation21
  85      (atom : PhysicalAccountState → PhysicalAccountState → Prop)
  86      (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
  87        List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
  88        Bool → Execution21 → Prop)
  89      (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
  90        PhysicalAccountState → Prop)
  91      (r : PaymentRun19) (t : Transaction21) : Prop :=
  92    atom t.before t.entry ∧
  93    (t.committed = false → rollback t.before t.entry t.tentative t.rolledBack) ∧
  94    Thread21 t.instructions t.entry t.tentative ∧
  95    (∀ e ∈ t.instructions, e.Valid atom invoke) ∧
  96    (t.committed = true ↔ ∀ e ∈ t.instructions, e.RootSuccess) ∧
  97    ∃ e ∈ t.instructions, SourceCall21 r e
  98
  99   theorem committed_source_success21
 100      (atom : PhysicalAccountState → PhysicalAccountState → Prop)
 101      (invoke : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
 102        List solana_pubkey.Pubkey → PhysicalAccountState → PhysicalAccountState →
 103        Bool → Execution21 → Prop)
 104      (rollback : PhysicalAccountState → PhysicalAccountState → PhysicalAccountState →
 105        PhysicalAccountState → Prop)
 106      (r : PaymentRun19) (t : Transaction21)
 107      (realised : TransactionRealisation21 atom invoke rollback r t)
 108      (committed : t.committed = true) : HandlerSuccess19 r := by
 109    obtain ⟨_,_,_,_,hc,e,he,hs⟩ := realised
 110    have hok := hc.mp committed e he
 111    cases e with
 112    | atom b a => exact False.elim hs
 113    | seq a b => exact False.elim hs
 114    | call ix accounts signers b a success body =>
 115        obtain ⟨_,_,_,result,hr,hresult⟩ := hs
 116        cases result with
 117        | Ok v => cases v; exact hr
 118        | Err err => simp only [Execution21.RootSuccess] at hok; simp_all
 119
 120   theorem rollback21 (t : Transaction21) (h : t.committed = false) :
 121      t.after = t.rolledBack := by simp [Transaction21.after,h]
 122
 123  /-- Small exact arithmetic countermodel: two individually exact settlements
 124  produce a net transaction payout that is neither decoded instruction amount.
 125  This refutes aggregate-to-single-fields inference, not on-chain soundness. -/
 126  def ExactDelta21 (v0 d0 v1 d1 amount : Nat) : Prop :=
 127    v1 + amount = v0 ∧ d1 = d0 + amount
 128
 129   theorem two_settlements_not_one_amount21 :
 130      ExactDelta21 20 0 15 5 5 ∧ ExactDelta21 15 5 10 10 5 ∧
 131      ExactDelta21 20 0 10 10 10 ∧ (5 : Nat) ≠ 10 := by
 132    norm_num [ExactDelta21]
 133
 134   theorem net_delta_not_single_delta21 :
 135      ¬ (∀ v0 d0 v1 d1 v2 d2 a b total : Nat,
 136        ExactDelta21 v0 d0 v1 d1 a → ExactDelta21 v1 d1 v2 d2 b →
 137        ExactDelta21 v0 d0 v2 d2 total → a = total) := by
 138    intro h
 139    obtain ⟨ha,hb,ht,hne⟩ := two_settlements_not_one_amount21
 140    exact hne (h 20 0 15 5 10 10 5 5 10 ha hb ht)
 141
 142  set_option pp.fullNames true
 143  set_option pp.piBinderNames true
 144  #check @committed_source_success21
 145  #check @rollback21
 146  #check @two_settlements_not_one_amount21
 147  #check @net_delta_not_single_delta21
 148  #print axioms committed_source_success21
 149  #print axioms rollback21
 150  #print axioms two_settlements_not_one_amount21
 151  #print axioms net_delta_not_single_delta21
 152  end AspisRefine.Payment
 153  end
```

## docs/research/future-version/lean/refine/AspisVaultTransactionSequence13.lean
SHA256 `b66f3312df809b24daf39ea12024d92e69839b453bc554e5b5e38a303a14ed66`
```lean
   1  import AspisVaultCommittedRoots13
   2
   3  /-! Round 13. Conditional composition over actual transaction endpoints.
   4  EntryOwner (inside Root13) and RuntimeAtomic6 remain named and pending.
   5  Conservation and the deployment observation are out of scope. -/
   6  noncomputable section
   7  namespace AspisX2
   8  open Aeneas Aeneas.Std AspisRefine.Payment
   9
  10  /-- Raw fee/nonce preprocessing projection of RUNTIME-CUSTODY21's complete
  11  validator trace paragraph (quoted in AspisVaultFreezeGap10). Fees affect
  12  lamports; nonce advance may change System-owned data. This is a runtime
  13  CONTRACT hypothesis, not derived from the successful-root endpoint rows.
  14  It mentions neither custodyConfigurationBytes nor the vault state byte.
  15  Physical validator linkage remains required, including nonce owner checking. -/
  16  def _root_.AspisContracts.RUNTIME_CUSTODY21.preprocess13
  17      (system : solana_pubkey.Pubkey) (t : Transaction21) : Prop :=
  18    solana_sdk_ids.system_program.id = .ok system ∧
  19    ∀ key, (t.entry key).copied_owner = (t.before key).copied_owner ∧
  20      ((t.entry key).copied_data = (t.before key).copied_data ∨
  21        (t.before key).copied_owner = system)
  22  end AspisX2
  23
  24  namespace AspisRefine.Pool.VaultConfig.Sequence13
  25  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Split11 Handlers12 NonPool11
  26
  27  abbrev ObservedTransaction13 := Transaction21 × List ObservedRoot13
  28
  29  def transactionEvents13 (ts : List ObservedTransaction13) : List Step11 :=
  30    ts.flatMap (fun t => rootEvents13 t.2)
  31
  32  /-- Ordered physical endpoints, including empty transactions and empty runs. -/
  33  def Transactions13 : List ObservedTransaction13 → PhysicalAccountState → PhysicalAccountState → Prop
  34    | [], before, after => before = after
  35    | t :: ts, before, after => t.1.before = before ∧ Transactions13 ts t.1.after after
  36
  37  /-- Operational evidence only, expanded explicitly in the round-13 record.
  38  No custody, state-byte or mint-authority preservation field is stored. -/
  39  def CommittedTrace13 (pool system token mint pda key : solana_pubkey.Pubkey)
  40      (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  41    t.1.committed = true ∧
  42    t.1.instructions = t.2.map Prod.fst ∧
  43    Thread21 t.1.instructions t.1.entry t.1.tentative ∧
  44    (∀ r ∈ t.2, Root13 pool token mint pda key initial r.1 r.2 ∧ r.1.RootSuccess) ∧
  45    AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1
  46
  47  def TransactionResult13 (token mint key : solana_pubkey.Pubkey)
  48      (initial : account_write.AccountCopyV1) (t : ObservedTransaction13) : Prop :=
  49    custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial ∧
  50    custodyConfigurationBytes (t.1.entry key) = custodyConfigurationBytes initial ∧
  51    custodyConfigurationBytes (t.1.after key) = custodyConfigurationBytes initial ∧
  52    (stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
  53      ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e) ∧
  54    (∀ r ∈ t.2, RootResult13 token mint initial key r)
  55
  56  theorem preprocessing_split13 (system token key : solana_pubkey.Pubkey)
  57      (t : Transaction21) (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t)
  58      (distinct : token ≠ system) (owner : (t.before key).copied_owner = token) :
  59      custodyConfigurationBytes (t.entry key) = custodyConfigurationBytes (t.before key) ∧
  60      stateByte11 (t.entry key) = stateByte11 (t.before key) := by
  61    obtain ⟨own,bytes | nonce⟩ := preprocess.2 key
  62    · exact same_data_split12 _ _ (Prod.ext own bytes)
  63    · exact False.elim (distinct (owner.symm.trans nonce))
  64
  65  /-- Induction invariant. The final theorem below supplies its initial domain
  66  from round 1's physical post-initialisation image. -/
  67  theorem transactions_fold13 (pool system token mint pda key : solana_pubkey.Pubkey)
  68      (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
  69      (canonical : Canonical11 pool pda) (distinct : token ≠ system)
  70      (ts : List ObservedTransaction13)
  71      (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  72      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  73      (entry : custodyConfigurationBytes (before key) = custodyConfigurationBytes initial)
  74      (live : Live11 (before key)) :
  75      custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
  76      Live11 (after key) ∧
  77      (stateByte11 (after key) = stateByte11 (before key) ∨
  78        ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
  79      (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
  80    induction ts generalizing before after with
  81    | nil =>
  82      change before = after at thread
  83      subst after
  84      exact ⟨entry,live,Or.inl rfl,by simp⟩
  85    | cons t ts ih =>
  86      obtain ⟨first,tail⟩ := thread
  87      obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
  88      have base : custodyConfigurationBytes (t.1.before key) = custodyConfigurationBytes initial := by
  89        rw [first]; exact entry
  90      have owner : (t.1.before key).copied_owner = token := (congrArg Prod.fst base).trans initialization.1
  91      have pre := preprocessing_split13 system token key t.1 preprocess distinct owner
  92      have alive : Live11 (t.1.entry key) := by
  93        unfold Live11; rw [pre.2,first]; exact live
  94      rw [roots] at rootThread
  95      have result := committed_roots13 pool token mint pda key initial initialization canonical t.2
  96        (fun r mem => (evidence r mem).1) (fun r mem => (evidence r mem).2)
  97        t.1.entry t.1.tentative rootThread (pre.1.trans base) alive
  98      have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after,committed]
  99      rw [← endpoint] at result
 100      have localChange : stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∨
 101          ∃ e ∈ rootEvents13 t.2, FreezeInstruction11 token mint e := by
 102        rcases result.2.2.1 with same | freeze
 103        · exact Or.inl (same.trans pre.2)
 104        · exact Or.inr freeze
 105      have rest := ih (fun x mem => source x (List.mem_cons_of_mem _ mem))
 106        t.1.after after tail result.1 result.2.1
 107      refine ⟨rest.1,rest.2.1,?_,?_⟩
 108      · rcases rest.2.2.1 with same | ⟨e,mem,freeze⟩
 109        · rcases localChange with unchanged | ⟨e,mem,freeze⟩
 110          · exact Or.inl (same.trans (unchanged.trans (congrArg (fun st => stateByte11 (st key)) first)))
 111          · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append]; exact Or.inl mem,freeze⟩
 112        · exact Or.inr ⟨e,by simp only [transactionEvents13,List.flatMap_cons,List.mem_append] at *; exact Or.inr mem,freeze⟩
 113      · intro x mem
 114        rcases List.mem_cons.mp mem with eq | later
 115        · subst x
 116          exact ⟨base,pre.1.trans base,result.1,localChange,result.2.2.2⟩
 117        · exact rest.2.2.2 x later
 118
 119  /-- THE committed-sequence composition: custody at every transaction and root
 120  boundary is initial custody, and every changed root/transaction/final state
 121  has a mint-authorised Freeze/Thaw witness in that very interval. -/
 122  theorem committed_sequence13 (pool system token mint pda key : solana_pubkey.Pubkey)
 123      (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 124      (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 125      (ts : List ObservedTransaction13)
 126      (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 127      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 128      (postInitialization : before key = initial) :
 129      custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 130      Live11 (after key) ∧
 131      (stateByte11 (after key) = stateByte11 initial ∨
 132        ∃ e ∈ transactionEvents13 ts, FreezeInstruction11 token mint e) ∧
 133      (∀ t ∈ ts, TransactionResult13 token mint key initial t) := by
 134    have result := transactions_fold13 pool system token mint pda key initial initialization canonical distinct
 135      ts source before after thread (by rw [postInitialization])
 136      (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
 137    simpa only [postInitialization] using result
 138
 139  /-- Initial None is propagated through ONE complete matching-mint history,
 140  including Pool-root mint observations, by the unchanged SPL row from round 11.
 141  Neither per-root None nor per-transaction None is a hypothesis. -/
 142  theorem committed_sequence_initial_none13 (pool system token mint pda key : solana_pubkey.Pubkey)
 143      (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
 144      (canonical : Canonical11 pool pda) (distinct : token ≠ system)
 145      (ts : List ObservedTransaction13)
 146      (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
 147      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
 148      (postInitialization : before key = initial)
 149      (mintAfter : Step11 → Option solana_pubkey.Pubkey)
 150      (splMint : AspisContracts.SPL_LEGACY_EXEC21.freezeAuthorityNone11 (transactionEvents13 ts) mintAfter)
 151      (mintHistory : MintHistory11 mintAfter (transactionEvents13 ts) none) :
 152      custodyConfigurationBytes (after key) = custodyConfigurationBytes initial ∧
 153      stateByte11 (after key) = stateByte11 initial ∧
 154      (∀ t ∈ ts, TransactionResult13 token mint key initial t ∧
 155        stateByte11 (t.1.after key) = stateByte11 (t.1.before key) ∧
 156        ∀ r ∈ t.2, stateByte11 (r.1.post key) = stateByte11 (r.1.pre key)) := by
 157    have result := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
 158      ts source before after thread postInitialization
 159    have noneAt := mint_none_persists11 (transactionEvents13 ts) mintAfter splMint mintHistory
 160    have noFreeze : ∀ e ∈ transactionEvents13 ts, ¬ FreezeInstruction11 token mint e :=
 161      fun e mem => freeze_none11 token mint e (noneAt e mem)
 162    have member (t : ObservedTransaction13) (ht : t ∈ ts) (e : Step11) (he : e ∈ rootEvents13 t.2) :
 163        e ∈ transactionEvents13 ts := List.mem_flatMap.mpr ⟨t,ht,he⟩
 164    refine ⟨result.1,?_,?_⟩
 165    · rcases result.2.2.1 with same | ⟨e,mem,freeze⟩
 166      · exact same
 167      · exact False.elim (noFreeze e mem freeze)
 168    · intro t ht
 169      have tx := result.2.2.2 t ht
 170      refine ⟨tx,?_,?_⟩
 171      · rcases tx.2.2.2.1 with same | ⟨e,mem,freeze⟩
 172        · exact same
 173        · exact False.elim (noFreeze e (member t ht e mem) freeze)
 174      · intro r hr
 175        rcases (tx.2.2.2.2 r hr).2.2 with same | ⟨e,mem,freeze⟩
 176        · exact same
 177        · exact False.elim (noFreeze e (member t ht e (List.mem_flatMap.mpr ⟨r,hr,mem⟩)) freeze)
 178
 179  /-- Failed transactions have only the separate, named PENDING RuntimeAtomic6
 180  case. No successful-root row is used to infer rollback. -/
 181  theorem failed_transaction13 (t : Transaction21)
 182      (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false)
 183      (key : solana_pubkey.Pubkey) :
 184      custodyConfigurationBytes (t.after key) = custodyConfigurationBytes (t.before key) ∧
 185      stateByte11 (t.after key) = stateByte11 (t.before key) :=
 186    failed_custody_freeze12 t runtimeAtomic6 failed key
 187
 188  set_option pp.fullNames true
 189  set_option pp.piBinderNames true
 190  #check @committed_sequence13
 191  #check @committed_sequence_initial_none13
 192  #check @failed_transaction13
 193  #print axioms preprocessing_split13
 194  #print axioms transactions_fold13
 195  #print axioms committed_sequence13
 196  #print axioms committed_sequence_initial_none13
 197  #print axioms failed_transaction13
 198  end AspisRefine.Pool.VaultConfig.Sequence13
 199  end
```

## docs/research/future-version/lean/refine/AspisStateRuntime6.lean
SHA256 `d153482a5a3b0966392822cb855a152cb7411d227e72be710aeedcf31cd96b49`
```lean
   1  import AspisStateDispatcherLogs5
   2  import contracts.RuntimeFaithful31
   3
   4  /-! Status: target not yet established.
   5  RuntimeFaithfulPool6 and RuntimeAtomic6 instantiate the already-adopted runtime
   6  class (OWNER-DECISIONS-20261117 item 7), per STATE round 6. They are hypotheses,
   7  not new axioms. All four primitive interpretations are exactly Faithful31's.
   8  The original RuntimeFaithful31 is neither edited nor strengthened. -/
   9  noncomputable section
  10  namespace AspisRefine.State.Runtime6
  11  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
  12  open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
  13
  14  /-- Shared endpoint formula, indexed only by the computed successful logs.
  15  This definition is logical factoring, not a further runtime clause. -/
  16  def FaithfulLogs6 {R : Type} (successLogs : List (Entry R) → Prop)
  17      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  18      (verifier : InvocationPostState) (writePost : WriteDataPostState)
  19      (root : Execution21) : Prop :=
  20    root.RootSuccess → ∀ log, successLogs log →
  21      Endpoint unsigned signed verifier writePost log root
  22
  23  /-- Every committed successful emitted processor root: all keys and all
  24  AccountCopy fields equal the same ordered fold used by RuntimeFaithful31.
  25  The log is computed by round 5, never supplied as a preservation premise.
  26  As with RuntimeFaithful31, source/root occurrence identity is an application
  27  obligation; the row is universally parameterized by the selected occurrence. -/
  28  def _root_.AspisContracts.RuntimeFaithfulPool6
  29      (program : solana_pubkey.Pubkey)
  30      (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
  31      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  32      (verifier : InvocationPostState) (writePost : WriteDataPostState)
  33      (root : Execution21) : Prop :=
  34    FaithfulLogs6 (fun log => Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
  35      unsigned signed verifier writePost root
  36
  37  /-- Failed transaction atomicity over the Transaction21 BEFORE endpoint.
  38  This is literal whole-account equality, including lamports. It does not
  39  silently replace before with Transaction21.entry (the post-fee endpoint).
  40  It is recorded as the same adopted runtime class, as directed in round 6. -/
  41  def _root_.AspisContracts.RuntimeAtomic6 (transaction : Transaction21) : Prop :=
  42    transaction.committed = false → transaction.after = transaction.before
  43
  44  /-- The terminal instantiation of the shared formula is EXACTLY the existing
  45  RuntimeFaithful31, for arbitrary R and the original runtime instance. -/
  46  theorem terminal_instance_eq31 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
  47      (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  48      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : R)
  49      (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  50      (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21) :
  51      FaithfulLogs6 (fun log => ∃ after,
  52        run inst program accounts data slot rent runtime [] = .ok ((.Ok (),after),log))
  53        unsigned signed verifier writePost root ↔
  54      AspisContracts.RuntimeFaithful31 inst program accounts data slot rent runtime
  55        unsigned signed verifier writePost root := by
  56    constructor
  57    · intro row committed after log success
  58      exact row committed log ⟨after,success⟩
  59    · intro row committed log success
  60      obtain ⟨after,success⟩ := success
  61      exact row committed after log success
  62
  63  /-- All successful source roots have a computed log and its exact physical
  64  endpoint under the named general runtime hypothesis. No marker conclusion. -/
  65  theorem process_endpoint
  66      (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
  67      (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
  68      (verifier : InvocationPostState) (writePost : WriteDataPostState) (root : Execution21)
  69      (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 program accounts data
  70        unsigned signed verifier writePost root)
  71      (committed : root.RootSuccess)
  72      (success : processor.process_instruction program accounts data = .ok (.Ok ())) :
  73      ∃ log, Log5.processTrace5 program accounts data [] = .ok (.Ok (),log) ∧
  74        root.post = fold unsigned signed verifier writePost root.pre log := by
  75    obtain ⟨log,computed⟩ := Log5.process_success_logged program accounts data success
  76    exact ⟨log,computed,runtimeFaithfulPool6 committed log computed⟩
  77
  78  /-- Atomicity preserves every account, including accounts absent from all
  79  instruction account lists. No RootSuccess, marker type, or source assumption. -/
  80  theorem failed_transaction_unchanged (transaction : Transaction21)
  81      (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  82      (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
  83      transaction.after key = transaction.before key :=
  84    congrFun (runtimeAtomic6 failed) key
  85
  86  /-- Requested owner/length/data projection, in fact for EVERY account on a
  87  failed transaction. The committed-success marker case is a separate obligation. -/
  88  theorem failed_transaction_fields (transaction : Transaction21)
  89      (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
  90      (failed : transaction.committed = false) (key : solana_pubkey.Pubkey) :
  91      (transaction.after key).copied_owner = (transaction.before key).copied_owner ∧
  92      (transaction.after key).copied_data.deref.val.length =
  93        (transaction.before key).copied_data.deref.val.length ∧
  94      (transaction.after key).copied_data = (transaction.before key).copied_data := by
  95    rw [failed_transaction_unchanged transaction runtimeAtomic6 failed key]
  96    exact ⟨rfl,rfl,rfl⟩
  97
  98  /-- Structural satisfier for a supplied ACTUAL successful processor log.
  99  No validity of the primitive interpretations or synthetic root is asserted. -/
 100  theorem pool_satisfier
 101      (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 102      (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 103      (verifier : InvocationPostState) (writePost : WriteDataPostState)
 104      (entry : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
 105      (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
 106      (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log)) :
 107      AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
 108        (.call ix accounts signers entry (fold unsigned signed verifier writePost entry log)
 109          true (.atom entry (fold unsigned signed verifier writePost entry log))) := by
 110    intro _ other computed
 111    have he := Result.ok_injective (success.symm.trans computed)
 112    have hl := congrArg Prod.snd he
 113    dsimp only at hl
 114    subst other
 115    rfl
 116
 117  /-- A distinct endpoint violates the general row at the supplied actual log. -/
 118  theorem pool_endpoint_violator
 119      (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
 120      (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
 121      (verifier : InvocationPostState) (writePost : WriteDataPostState)
 122      (entry final : PhysicalAccountState) (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
 123      (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey) (body : Execution21)
 124      (success : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
 125      (different : final ≠ fold unsigned signed verifier writePost entry log) :
 126      ¬ AspisContracts.RuntimeFaithfulPool6 program accounts data unsigned signed verifier writePost
 127        (.call ix accounts signers entry final true body) := by
 128    intro row
 129    exact different (row rfl log success)
 130
 131  /-- The existing carrier leaves rollback open; this row rules out precisely
 132  nonidentity failed endpoints, without imposing any successful-transaction clause. -/
 133  theorem atomic_iff (transaction : Transaction21) (failed : transaction.committed = false) :
 134      AspisContracts.RuntimeAtomic6 transaction ↔ transaction.rolledBack = transaction.before := by
 135    simp only [AspisContracts.RuntimeAtomic6,Transaction21.after,failed,Bool.false_eq_true,
 136      ↓reduceIte,true_implies]
 137
 138  set_option pp.fullNames true
 139  set_option pp.piBinderNames true
 140  #print AspisContracts.RuntimeFaithfulPool6
 141  #print FaithfulLogs6
 142  #print AspisContracts.RuntimeAtomic6
 143  #check @terminal_instance_eq31
 144  #check @process_endpoint
 145  #check @failed_transaction_unchanged
 146  #check @failed_transaction_fields
 147  #check @pool_satisfier
 148  #check @pool_endpoint_violator
 149  #check @atomic_iff
 150  #print axioms AspisContracts.RuntimeFaithfulPool6
 151  #print axioms AspisContracts.RuntimeAtomic6
 152  #print axioms terminal_instance_eq31
 153  #print axioms process_endpoint
 154  #print axioms failed_transaction_unchanged
 155  #print axioms failed_transaction_fields
 156  #print axioms pool_satisfier
 157  #print axioms pool_endpoint_violator
 158  #print axioms atomic_iff
 159  end AspisRefine.State.Runtime6
 160  end
```

## docs/research/future-version/lean/refine/AspisVaultSequenceSolvency17.lean
SHA256 `8417a1599df439b80e4afdb1a0b1b8dffaacd263b0e7d56c5e5853253f9babaa`
```lean
   1  import AspisVaultTransactionAccounting16
   2
   3  /-! Round 17. Finite-sequence arithmetic on the accepted CONFIG domain.
   4  The positional root/transaction balances are retained alongside the sum.
   5  RuntimePoolNestedOutcome15 is an instance of the adopted compiler/translation
   6  class: see the classification in VAULT-CONS-20261117.md (AllocatorABICompilerSourceToELF,
   7  pin-record F1/F2). EntryOwner and RuntimeOwnerChange8 remain named pending.
   8  Failed transactions use only the separate named pending RuntimeAtomic6 theorem.
   9  Broader composition/composed security conservation, deployment, Frozen coverage,
  10  round-6 custody exclusion, NULLIFIER and double-spend are out of scope. -/
  11  noncomputable section
  12  namespace AspisRefine.Pool.VaultCons.Sequence17
  13  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  14  open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
  15  open AspisRefine.Pool.VaultConfig.Sequence13 Hybrid16
  16
  17  /-- Outer sum is over transaction positions; each flow's inner sum is over
  18  that transaction's ordered root receipt lists. The unchanged
  19  transactionBalances4 below retains the corresponding physical endpoints. -/
  20  def sequenceSum17 (flow : List Receipt1 → Nat) (observations : Observations1) : Nat :=
  21    (observations.map (fun rss => flow rss.flatten)).sum
  22
  23  /-- Pure telescoping of the round-16 conclusion, not a new runtime contract.
  24  The input balances here are DISCHARGED by per_committed_transaction16 in the
  25  principal theorem, never added as an execution hypothesis there. -/
  26  theorem telescope17 (pool token key : solana_pubkey.Pubkey)
  27      (ts : List ObservedTransaction13) (observations : Observations1)
  28      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  29      (balances : transactionBalances4 pool token key ts observations) :
  30      ledgerValue3 (after key) + sequenceSum17 (debits16 pool token key) observations =
  31        ledgerValue3 (before key) + sequenceSum17 (deposits16 pool token key) observations +
  32          sequenceSum17 (credits16 pool token key) observations := by
  33    induction ts generalizing observations before after with
  34    | nil =>
  35      cases observations with
  36      | nil =>
  37        change before = after at thread
  38        subst after
  39        simp [sequenceSum17]
  40      | cons rss rest => exact False.elim balances
  41    | cons t ts ih =>
  42      cases observations with
  43      | nil => exact False.elim balances
  44      | cons rss rest =>
  45        obtain ⟨first,tail⟩ := thread
  46        obtain ⟨_,_,one,later⟩ := balances
  47        have equation := balance_equation16 pool token key _ _ rss.flatten one
  48        have remaining := ih rest t.1.after after tail later
  49        have start := congrArg (fun st => ledgerValue3 (st key)) first
  50        simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
  51        omega
  52
  53  /-- Principal conditional source/runtime sequence theorem, for EVERY finite
  54  committed CONFIG sequence from round 1's physical base, including the empty
  55  sequence. Every operational hypothesis is identical to round 16. The result
  56  retains root and transaction attribution and genuine Some endpoint amounts. -/
  57  theorem committed_sequence_conservation17
  58      (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  59      (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  60      (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  61      (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  62      (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  63      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  64      (postInitialization : before key = initial) :
  65      (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
  66      transactionBalances4 pool token key ts observations ∧
  67      ∃ aBase aEnd : Nat,
  68        vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  69        aEnd + sequenceSum17 (debits16 pool token key) observations =
  70          aBase + sequenceSum17 (deposits16 pool token key) observations +
  71            sequenceSum17 (credits16 pool token key) observations := by
  72    have result := per_committed_transaction16 pool system token mint pda key initial initialization canonical distinct
  73      ts observations source evidence before after thread postInitialization
  74    have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
  75      ts source before after thread postInitialization
  76    refine ⟨result.1,result.2,ledgerValue3 (before key),ledgerValue3 (after key),?_,?_,
  77      telescope17 pool token key ts observations before after thread result.2⟩
  78    · exact custody_amount16 token mint pda initial _ initialization (by rw [postInitialization])
  79        (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  80    · exact custody_amount16 token mint pda initial _ initialization config.1 config.2.1
  81
  82  /-- Nat-safe solvency: recorded withdrawals plus final physical amount cover
  83  base plus recorded deposits. U consists of explicit nonnegative external
  84  credits, not a residual. Same hypotheses as conservation; no solvency premise. -/
  85  theorem committed_sequence_solvency17
  86      (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  87      (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
  88      (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
  89      (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
  90      (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
  91      (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
  92      (postInitialization : before key = initial) :
  93      ∃ aBase aEnd : Nat,
  94        vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
  95        aBase + sequenceSum17 (deposits16 pool token key) observations ≤
  96          aEnd + sequenceSum17 (debits16 pool token key) observations := by
  97    obtain ⟨_,_,a,b,base,finish,equation⟩ := committed_sequence_conservation17
  98      pool system token mint pda key initial initialization canonical distinct ts observations source evidence
  99      before after thread postInitialization
 100    exact ⟨a,b,base,finish,by omega⟩
 101
 102  /-- Separate failed-transaction case. ONLY named pending RuntimeAtomic6
 103  supplies rollback, including outer aborts without a returned source log.
 104  The empty EFFECTIVE flow is used, never an attempted instruction log. -/
 105  theorem failed_transaction_amount17 (pool token key : solana_pubkey.Pubkey) (t : Transaction21)
 106      (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
 107      vaultAmount1 (t.after key) = vaultAmount1 (t.before key) ∧
 108      (∀ a : Nat, vaultAmount1 (t.before key) = some a → Balance4 pool token key t.before t.after []) := by
 109    have endpoint := runtimeAtomic6 failed
 110    refine ⟨by rw [endpoint],?_⟩
 111    intro a observed
 112    exact ⟨a,a,observed,by rw [endpoint]; exact observed,by simp [totals4]⟩
 113
 114  set_option pp.fullNames true
 115  set_option pp.piBinderNames true
 116  #check @committed_sequence_conservation17
 117  #check @committed_sequence_solvency17
 118  #check @failed_transaction_amount17
 119  #print axioms telescope17
 120  #print axioms committed_sequence_conservation17
 121  #print axioms committed_sequence_solvency17
 122  #print axioms failed_transaction_amount17
 123  end AspisRefine.Pool.VaultCons.Sequence17
 124  end
```
