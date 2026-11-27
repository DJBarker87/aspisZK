# Round 6 exact source and statement appendix (last two files superseded/historical)
All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.

## docs/research/future-version/lean/refine/AspisVaultPhysicalCorrected6.lean
SHA256 f5f514e10bc62005afd22f7dee1f3f3a1658f895572c7eb20912330a1e7f72e8
```lean
   1  import AspisVaultPhysicalStatement4
   2
   3  /-! Corrected round-6 Layer 2 statement. No RuntimeAtomic6 application.
   4  Owner item 8 adopts the layered form; item 9 supplies error propagation. -/
   5  noncomputable section
   6  namespace AspisRefine.BorrowFix6Corrected
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   9  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  10  open AspisRefine.BorrowFix4
  11  attribute [local instance] Classical.propDecidable
  12
  13  def AllCallsSucceeded : Execution21 → Prop
  14    | .atom _ _ => True
  15    | .seq a b => AllCallsSucceeded a ∧ AllCallsSucceeded b
  16    | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded body
  17
  18  /-- Rollback relation projected on selected account DATA, permitting fee/nonce effects. -/
  19  def PhysicalTransaction (pool token key : solana_pubkey.Pubkey)
  20      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  21    PhysicalTransaction4 pool token key t rss ∧
  22    (t.1.committed = false →
  23      (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  24    (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
  25
  26  def Layer2Statement : Prop :=
  27    ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  28      (ts : List ObservedTransaction13) (observations : Observations1)
  29      (before after : PhysicalAccountState),
  30      initial.copied_data.deref.val.length = 165 →
  31      before key = initial → Transactions13 ts before after →
  32      List.Forall₂ (PhysicalTransaction pool token key) ts observations →
  33      SolvencyConclusion4 pool token key observations before after
  34
  35  #print PhysicalTransaction
  36  #print Layer2Statement
  37  #print axioms Layer2Statement
  38  end AspisRefine.BorrowFix6Corrected
  39  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalWitnessTools6.lean
SHA256 e7307008a578b09fac73c15bb3d980a621c0eeacf3cd4bc5aab3f443bcabbd3a
```lean
   1  import AspisVaultPhysicalCorrected6
   2  import AspisVaultPhysicalRollbackStop5
   3  import contracts.SdkTypeModels_poolPubkeyBytes
   4
   5  noncomputable section
   6  namespace AspisRefine.BorrowFix6Corrected
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   9  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  10  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  11  attribute [local instance] Classical.propDecidable
  12
  13  theorem rollback_excludes_round5 (pool token key : solana_pubkey.Pubkey) :
  14      ¬ PhysicalTransaction pool token key (failed5 token) [] := by
  15    intro h
  16    have amounts := congrArg (fun data => vaultAmount1 {account5 token 0#u8 with copied_data := data}) (h.2.1 rfl)
  17    change vaultAmount1 (account5 token 0#u8) = vaultAmount1 (account5 token 1#u8) at amounts
  18    rw [amount5 token (0#u8),amount5 token (1#u8)] at amounts
  19    cases amounts
  20
  21  /-- Distinct arrays give distinct keys by the successful to_bytes observations.
  22  This contract is used only in this carrier bridge and the satisfier. -/
  23  theorem keys_of_arrays6 {n : Nat} (bytes : Fin n → Array U8 32#usize)
  24      (distinct : Function.Injective bytes)
  25      (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
  26      ∃ keys : Fin n → solana_pubkey.Pubkey, Function.Injective keys ∧
  27        ∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i) := by
  28    choose keys constructed observed using fun i => sdk.2 (bytes i)
  29    refine ⟨keys,?_,observed⟩
  30    intro i j equal
  31    apply distinct
  32    have same := (observed i).symm.trans ((congrArg solana_pubkey.Pubkey.to_bytes equal).trans (observed j))
  33    exact Result.ok_injective same
  34
  35  def keyArrays6 (i : Fin 7) : Array U8 32#usize :=
  36    Array.make 32#usize (List.replicate 32 (U8.ofNatCore i.val (by have := i.isLt; change i.val < 256; omega)))
  37
  38  theorem key_arrays_distinct6 : Function.Injective keyArrays6 := by
  39    intro i j h
  40    have lists := congrArg (fun a : Array U8 32#usize => a.val) h
  41    have heads := congrArg List.head? lists
  42    simp only [keyArrays6,Array.make,Array.from_val,List.head?_replicate, Nat.reduceEqDiff,ite_false,
  43      Option.some.injEq] at heads
  44    have vals := congrArg (fun x : U8 => x.val) heads
  45    exact Fin.ext vals
  46
  47  /-- Only physical state images and wire instructions are constructed here.
  48  The irrelevant AccountInfo slices are empty; source/validator realization is
  49  not asserted by this shape witness. -/
  50  def emptyInfos6 : Slice solana_account_info.AccountInfo := Slice.from [] (by simp)
  51  def plainIx6 (program : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  52    ⟨program,⟨Slice.from [] (by simp)⟩,⟨Slice.from [] (by simp)⟩⟩
  53  def call6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  54      (body : Execution21) (success : Bool := true) : Execution21 :=
  55    .call (plainIx6 program) emptyInfos6 [] b a success body
  56
  57  def transfer6 (token src mint dst authority : solana_pubkey.Pubkey)
  58      (b a : PhysicalAccountState) : Execution21 :=
  59    .call (transferOne2 token src mint dst authority) emptyInfos6 [authority] b a true (.atom b a)
  60
  61  def wrap6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  62      (body : Execution21) : Execution21 := call6 program b a body
  63
  64  def committed6 (root : Execution21) : ObservedTransaction13 :=
  65    (⟨[root],root.pre,root.pre,root.post,root.pre,true⟩,[(root,[])])
  66
  67  def failed6 (pool foreign : solana_pubkey.Pubkey) (s : PhysicalAccountState) : ObservedTransaction13 :=
  68    let nested := call6 pool s s (.atom s s) false
  69    let outer := call6 foreign s s nested false
  70    (⟨[outer],s,s,s,s,false⟩,[(outer,[])])
  71
  72  /-- Generic one-unit transfer selected-key fact, discharged using actual byte
  73  images. The two balances are constants in the final witness, not hypotheses. -/
  74  theorem byte_transfer6 (token src dst key : solana_pubkey.Pubkey) (distinct : src ≠ dst)
  75      (b a : U8) (eqn : a.val + (movement3 key (.transfer src dst 1)).2 =
  76        b.val + (movement3 key (.transfer src dst 1)).1)
  77      (moves : movement3 key (.transfer src dst 1) ≠ (0,0)) :
  78      RawEffect3 (.transfer src dst 1) key (account5 token b) (account5 token a) := by
  79    have bound (x : U8) : x.val < 2^64 := by
  80      have := x.hmax
  81      norm_num [U8.max,U8.numBits] at this ⊢
  82      omega
  83    exact ⟨b.val,amount5 token b,bound b,a.val,amount5 token a,bound a,eqn,
  84      fun h => False.elim (moves h)⟩
  85
  86  theorem transfer_physical6 (pool token src mint dst authority key : solana_pubkey.Pubkey)
  87      (different : pool ≠ token) (b a : PhysicalAccountState)
  88      (domain : NonNative3 token (b key))
  89      (width : (a key).copied_data.deref.val.length = 165)
  90      (effect : RawEffect3 (.transfer src dst 1) key (b key) (a key)) :
  91      let root := wrap6 pool b a (transfer6 token src mint dst authority b a)
  92      PhysicalTransaction pool token key (committed6 root)
  93        [scopedReceipts16 token [] root] := by
  94    dsimp only
  95    have decode (anc : List solana_pubkey.Pubkey) :
  96        instructionOp3 (transferOne2 token src mint dst authority,anc) = some (.transfer src dst 1) :=
  97      transfer_one_decodes2 token src mint dst authority
  98    refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  99    · exact .cons _ _ _ _ rfl (.nil _)
 100    · intro r hr
 101      simp only [committed6,List.mem_singleton] at hr
 102      subst r
 103      refine ⟨rfl,?_,?_,?_,?_,?_⟩
 104      · simp [Endpoints4,wrap6,call6,transfer6,plainIx6,different,Execution21.pre,Execution21.post]
 105      · simp [Frames4,wrap6,call6,transfer6,plainIx6,transferOne2,different]
 106      · simp [Nested4,wrap6,call6,transfer6,plainIx6,transferOne2,different,Ne.symm different]
 107      · simp only [TokenEffects4,wrap6,call6,plainIx6,transfer6]
 108        refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
 109        intro h; exact False.elim (different h)
 110      · simp only [Scope4,wrap6,call6,plainIx6,transfer6]
 111        refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
 112        · intro h; exact False.elim (different h)
 113        · intro _ _ op decoded
 114          have same := Option.some.inj ((decode _).symm.trans decoded)
 115          subst op
 116          exact ⟨fun _ => Or.inl ⟨src,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩
 117    · simp [committed6]
 118    · intro _ e he
 119      simp only [committed6,List.mem_singleton] at he
 120      subst e
 121      exact ⟨rfl,rfl,True.intro⟩
 122
 123  theorem quiet_physical6 (pool token program key : solana_pubkey.Pubkey)
 124      (np : program ≠ pool) (nt : program ≠ token) (s : PhysicalAccountState) :
 125      let root := wrap6 program s s (.atom s s)
 126      PhysicalTransaction pool token key (committed6 root) [[]] := by
 127    dsimp only
 128    refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),?_,?_⟩,?_,?_⟩
 129    · simp [committed6,wrap6,call6,scopedReceipts16,plainIx6,nt]
 130    · intro r hr
 131      simp only [committed6,List.mem_singleton] at hr
 132      subst r
 133      simp [wrap6,call6,plainIx6,Execution21.RootSuccess,Endpoints4,Frames4,Nested4,
 134        TokenEffects4,Scope4,nt,np,Execution21.pre,Execution21.post]
 135    · simp [committed6]
 136    · intro _ e he
 137      simp only [committed6,List.mem_singleton] at he
 138      subst e
 139      exact ⟨rfl,True.intro⟩
 140
 141  theorem failed_physical6 (pool token foreign key : solana_pubkey.Pubkey)
 142      (s : PhysicalAccountState) : PhysicalTransaction pool token key (failed6 pool foreign s) [] :=
 143    ⟨⟨rfl,rfl⟩,fun _ => rfl,by simp [failed6]⟩
 144
 145  /-- Necessary carrier subcase of a five-AccountInfo TransferChecked call.
 146  No SDK outcome or arithmetic fact is included in this shape predicate. -/
 147  def FiveInfos6 : Prop :=
 148    ∃ infos : Slice solana_account_info.AccountInfo, infos.val.length = 5
 149
 150  theorem five_infos_require_cells6 (shape : FiveInfos6) :
 151      Nonempty (alloc.rc.Rc (core.cell.RefCell U64)) ∧
 152        Nonempty (alloc.rc.Rc (core.cell.RefCell (Slice U8))) := by
 153    obtain ⟨infos,width⟩ := shape
 154    have nonempty : infos.val ≠ [] := by
 155      intro empty
 156      rw [empty] at width
 157      contradiction
 158    cases h : infos.val with
 159    | nil => exact False.elim (nonempty h)
 160    | cons a rest => exact ⟨⟨a.lamports⟩,⟨a.data⟩⟩
 161
 162  /-- Diagnostic empty-type interpretation, NOT a claim about real SDK cells.
 163  The Pubkey bytes contract contains no cell-type or inhabitation clause. -/
 164  theorem empty_cells_stop6
 165      (empty : ∀ x : alloc.rc.Rc (core.cell.RefCell U64), False) :
 166      ¬ FiveInfos6 := by
 167    intro shape
 168    obtain ⟨⟨cell⟩,_⟩ := five_infos_require_cells6 shape
 169    exact empty cell
 170
 171  /-- Carrier result only: no account cells, source successes, or effects assumed. -/
 172  theorem seven_keys6 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
 173      ∃ keys : Fin 7 → solana_pubkey.Pubkey, Function.Injective keys := by
 174    obtain ⟨keys,distinct,_⟩ := keys_of_arrays6 keyArrays6 key_arrays_distinct6 sdk
 175    exact ⟨keys,distinct⟩
 176
 177  /-- Fee payer is System-owned; only its lamports differ between these states. -/
 178  def feeState6 (token system payer : solana_pubkey.Pubkey) (feeBalance : U64) :
 179      PhysicalAccountState := fun k =>
 180    if k = payer then ⟨system,feeBalance,⟨Slice.from [] (by simp)⟩⟩ else account5 token 1#u8
 181
 182  def feeFailure6 (pool token system foreign payer : solana_pubkey.Pubkey) : ObservedTransaction13 :=
 183    let b := feeState6 token system payer 2#u64
 184    let a := feeState6 token system payer 1#u64
 185    let nested := call6 pool a a (.atom a a) false
 186    let outer := call6 foreign a a nested false
 187    (⟨[outer],b,a,a,a,false⟩,[(outer,[])])
 188
 189  /-- Corrected rollback accepts fee charging; whole-state equality rejects it.
 190  This is the rollback subcase, not the complete B satisfier. -/
 191  theorem fee_failure_satisfies6 (pool token system foreign key payer : solana_pubkey.Pubkey)
 192      (different : key ≠ payer) :
 193      let t := feeFailure6 pool token system foreign payer
 194      PhysicalTransaction pool token key t [] ∧
 195      (t.1.before payer).copied_owner = system ∧
 196      (t.1.rolledBack payer).copied_lamports.val + 1 = (t.1.before payer).copied_lamports.val ∧
 197      (∀ k, k ≠ payer → t.1.rolledBack k = t.1.before k) ∧
 198      t.1.rolledBack ≠ t.1.before := by
 199    dsimp only
 200    have data (k : solana_pubkey.Pubkey) :
 201        (feeState6 token system payer 1#u64 k).copied_data =
 202        (feeState6 token system payer 2#u64 k).copied_data := by
 203      by_cases h : k = payer <;> simp [feeState6,h]
 204    refine ⟨⟨⟨data key,rfl⟩,fun _ => data key,by simp [feeFailure6]⟩,?_,?_,?_,?_⟩
 205    · simp [feeFailure6,feeState6]
 206    · simp [feeFailure6,feeState6]
 207    · intro k h; simp [feeFailure6,feeState6,h]
 208    · intro equal
 209      have impossible := congrArg (fun state => (state payer).copied_lamports.val) equal
 210      simp [feeFailure6,feeState6] at impossible
 211
 212  #print axioms seven_keys6
 213  #print axioms fee_failure_satisfies6
 214  #print axioms FiveInfos6
 215  #print axioms five_infos_require_cells6
 216  #print axioms empty_cells_stop6
 217  #print axioms rollback_excludes_round5
 218  #print axioms keys_of_arrays6
 219  #print axioms key_arrays_distinct6
 220  #print axioms byte_transfer6
 221  #print axioms transfer_physical6
 222  #print axioms quiet_physical6
 223  #print axioms failed_physical6
 224  end AspisRefine.BorrowFix6Corrected
 225  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalStatement6.lean
SHA256 f9636d3bd9ed518418398a1f45305592ac7ebca323633fc00745a36da1866f91
```lean
   1  import AspisVaultPhysicalStatement4
   2
   3  /-! Corrected physical Layer 2 interface. Owner decisions 3, 8 and 9.
   4  No emitted opaque function is a premise. Old round-4/5 sources are immutable. -/
   5  noncomputable section
   6  namespace AspisRefine.BorrowFix6
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   9  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  10  open AspisRefine.BorrowFix4
  11  attribute [local instance] Classical.propDecidable
  12
  13  /-- RuntimeErrorAborts, committed branch: every called program succeeded.
  14  Includes Token implementation bodies, although Layer 2 summarizes their effect. -/
  15  def AllCallsSucceeded6 : Execution21 → Prop
  16    | .atom _ _ => True
  17    | .seq a b => AllCallsSucceeded6 a ∧ AllCallsSucceeded6 b
  18    | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded6 body
  19
  20  /-- RuntimeAtomic6: "a failed transaction changes no account" (owner item 3).
  21  The complete rolledBack state is equated, not just its amount projection. -/
  22  def PhysicalTransaction6 (pool token key : solana_pubkey.Pubkey)
  23      (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  24    PhysicalTransaction4 pool token key t rss ∧
  25    (t.1.committed = false → t.1.rolledBack = t.1.before) ∧
  26    (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded6 e)
  27
  28  def Layer2Statement6 : Prop :=
  29    ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
  30      (ts : List ObservedTransaction13) (observations : Observations1)
  31      (before after : PhysicalAccountState),
  32      initial.copied_data.deref.val.length = 165 →
  33      before key = initial → Transactions13 ts before after →
  34      List.Forall₂ (PhysicalTransaction6 pool token key) ts observations →
  35      SolvencyConclusion4 pool token key observations before after
  36
  37  #print PhysicalTransaction6
  38  #print Layer2Statement6
  39  #print axioms Layer2Statement6
  40  end AspisRefine.BorrowFix6
  41  end
```

## docs/research/future-version/lean/refine/AspisVaultPhysicalFixtures6.lean
SHA256 5e1d9eedd6d2546d5cc2700c2ed33044a804346a0eae9b8e46644aa74f60ecb9
```lean
   1  import AspisVaultPhysicalStatement6
   2  import AspisVaultPhysicalRollbackStop5
   3  import contracts.SdkTypeModels_poolPubkeyBytes
   4
   5  noncomputable section
   6  namespace AspisRefine.BorrowFix6
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   9  open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
  10  open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
  11  attribute [local instance] Classical.propDecidable
  12
  13  theorem rollback_excludes_round5 (pool token key : solana_pubkey.Pubkey) :
  14      ¬ PhysicalTransaction6 pool token key (failed5 token) [] := by
  15    intro h
  16    have states := h.2.1 rfl
  17    have amounts := congrArg (fun s => vaultAmount1 (s key)) states
  18    have zero := amount5 token (0#u8)
  19    have one := amount5 token (1#u8)
  20    change vaultAmount1 (account5 token 0#u8) = vaultAmount1 (account5 token 1#u8) at amounts
  21    rw [zero,one] at amounts
  22    cases amounts
  23
  24  /-- Distinct arrays give distinct keys by the successful to_bytes observations.
  25  This contract is used only in this carrier bridge and the satisfier. -/
  26  theorem keys_of_arrays6 {n : Nat} (bytes : Fin n → Array U8 32#usize)
  27      (distinct : Function.Injective bytes)
  28      (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
  29      ∃ keys : Fin n → solana_pubkey.Pubkey, Function.Injective keys ∧
  30        ∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i) := by
  31    choose keys constructed observed using fun i => sdk.2 (bytes i)
  32    refine ⟨keys,?_,observed⟩
  33    intro i j equal
  34    apply distinct
  35    have same := (observed i).symm.trans ((congrArg solana_pubkey.Pubkey.to_bytes equal).trans (observed j))
  36    exact Result.ok_injective same
  37
  38  def keyArrays6 (i : Fin 7) : Array U8 32#usize :=
  39    Array.make 32#usize (List.replicate 32 (U8.ofNatCore i.val (by have := i.isLt; change i.val < 256; omega)))
  40
  41  theorem key_arrays_distinct6 : Function.Injective keyArrays6 := by
  42    intro i j h
  43    have lists := congrArg (fun a : Array U8 32#usize => a.val) h
  44    have heads := congrArg List.head? lists
  45    simp only [keyArrays6,Array.make,Array.from_val,List.head?_replicate, Nat.reduceEqDiff,ite_false,
  46      Option.some.injEq] at heads
  47    have vals := congrArg (fun x : U8 => x.val) heads
  48    exact Fin.ext vals
  49
  50  theorem seven_keys6 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
  51      ∃ keys : Fin 7 → solana_pubkey.Pubkey, Function.Injective keys ∧
  52        ∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (keyArrays6 i) :=
  53    keys_of_arrays6 keyArrays6 key_arrays_distinct6 sdk
  54
  55  /-- Only physical state images and wire instructions are constructed here.
  56  The irrelevant AccountInfo slices are empty; source/validator realization is
  57  not asserted by this shape witness. -/
  58  def emptyInfos6 : Slice solana_account_info.AccountInfo := Slice.from [] (by simp)
  59  def plainIx6 (program : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  60    ⟨program,⟨Slice.from [] (by simp)⟩,⟨Slice.from [] (by simp)⟩⟩
  61  def call6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  62      (body : Execution21) (success : Bool := true) : Execution21 :=
  63    .call (plainIx6 program) emptyInfos6 [] b a success body
  64
  65  def transfer6 (token src mint dst authority : solana_pubkey.Pubkey)
  66      (b a : PhysicalAccountState) : Execution21 :=
  67    .call (transferOne2 token src mint dst authority) emptyInfos6 [authority] b a true (.atom b a)
  68
  69  def wrap6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
  70      (body : Execution21) : Execution21 := call6 program b a body
  71
  72  def committed6 (root : Execution21) : ObservedTransaction13 :=
  73    (⟨[root],root.pre,root.pre,root.post,root.pre,true⟩,[(root,[])])
  74
  75  def failed6 (pool foreign : solana_pubkey.Pubkey) (s : PhysicalAccountState) : ObservedTransaction13 :=
  76    let nested := call6 pool s s (.atom s s) false
  77    let outer := call6 foreign s s nested false
  78    (⟨[outer],s,s,s,s,false⟩,[(outer,[])])
  79
  80  /-- Generic one-unit transfer selected-key fact, discharged using actual byte
  81  images. The two balances are constants in the final witness, not hypotheses. -/
  82  theorem byte_transfer6 (token src dst key : solana_pubkey.Pubkey) (distinct : src ≠ dst)
  83      (b a : U8) (eqn : a.val + (movement3 key (.transfer src dst 1)).2 =
  84        b.val + (movement3 key (.transfer src dst 1)).1)
  85      (moves : movement3 key (.transfer src dst 1) ≠ (0,0)) :
  86      RawEffect3 (.transfer src dst 1) key (account5 token b) (account5 token a) := by
  87    have bound (x : U8) : x.val < 2^64 := by
  88      have := x.hmax
  89      norm_num [U8.max,U8.numBits] at this ⊢
  90      omega
  91    exact ⟨b.val,amount5 token b,bound b,a.val,amount5 token a,bound a,eqn,
  92      fun h => False.elim (moves h)⟩
  93
  94  theorem transfer_physical6 (pool token src mint dst authority key : solana_pubkey.Pubkey)
  95      (different : pool ≠ token) (b a : PhysicalAccountState)
  96      (domain : NonNative3 token (b key))
  97      (width : (a key).copied_data.deref.val.length = 165)
  98      (effect : RawEffect3 (.transfer src dst 1) key (b key) (a key)) :
  99      let root := wrap6 pool b a (transfer6 token src mint dst authority b a)
 100      PhysicalTransaction6 pool token key (committed6 root)
 101        [scopedReceipts16 token [] root] := by
 102    dsimp only
 103    have decode (anc : List solana_pubkey.Pubkey) :
 104        instructionOp3 (transferOne2 token src mint dst authority,anc) = some (.transfer src dst 1) :=
 105      transfer_one_decodes2 token src mint dst authority
 106    refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
 107    · exact .cons _ _ _ _ rfl (.nil _)
 108    · intro r hr
 109      simp only [committed6,List.mem_singleton] at hr
 110      subst r
 111      refine ⟨rfl,?_,?_,?_,?_,?_⟩
 112      · simp [Endpoints4,wrap6,call6,transfer6,plainIx6,different,Execution21.pre,Execution21.post]
 113      · simp [Frames4,wrap6,call6,transfer6,plainIx6,transferOne2,different]
 114      · simp [Nested4,wrap6,call6,transfer6,plainIx6,transferOne2,different,Ne.symm different]
 115      · simp only [TokenEffects4,wrap6,call6,plainIx6,transfer6]
 116        refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
 117        intro h; exact False.elim (different h)
 118      · simp only [Scope4,wrap6,call6,plainIx6,transfer6]
 119        refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
 120        · intro h; exact False.elim (different h)
 121        · intro _ _ op decoded
 122          have same := Option.some.inj ((decode _).symm.trans decoded)
 123          subst op
 124          exact ⟨fun _ => Or.inl ⟨src,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩
 125    · simp [committed6]
 126    · intro _ e he
 127      simp only [committed6,List.mem_singleton] at he
 128      subst e
 129      exact ⟨rfl,rfl,True.intro⟩
 130
 131  theorem quiet_physical6 (pool token program key : solana_pubkey.Pubkey)
 132      (np : program ≠ pool) (nt : program ≠ token) (s : PhysicalAccountState) :
 133      let root := wrap6 program s s (.atom s s)
 134      PhysicalTransaction6 pool token key (committed6 root) [[]] := by
 135    dsimp only
 136    refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),?_,?_⟩,?_,?_⟩
 137    · simp [committed6,wrap6,call6,scopedReceipts16,plainIx6,nt]
 138    · intro r hr
 139      simp only [committed6,List.mem_singleton] at hr
 140      subst r
 141      simp [wrap6,call6,plainIx6,Execution21.RootSuccess,Endpoints4,Frames4,Nested4,
 142        TokenEffects4,Scope4,nt,np,Execution21.pre,Execution21.post]
 143    · simp [committed6]
 144    · intro _ e he
 145      simp only [committed6,List.mem_singleton] at he
 146      subst e
 147      exact ⟨rfl,True.intro⟩
 148
 149  theorem failed_physical6 (pool token foreign key : solana_pubkey.Pubkey)
 150      (s : PhysicalAccountState) : PhysicalTransaction6 pool token key (failed6 pool foreign s) [] :=
 151    ⟨⟨rfl,rfl⟩,fun _ => rfl,by simp [failed6]⟩
 152
 153  /-- Necessary carrier subcase of a five-AccountInfo TransferChecked call.
 154  No SDK outcome or arithmetic fact is included in this shape predicate. -/
 155  def FiveInfos6 : Prop :=
 156    ∃ infos : Slice solana_account_info.AccountInfo, infos.val.length = 5
 157
 158  theorem five_infos_require_cells6 (shape : FiveInfos6) :
 159      Nonempty (alloc.rc.Rc (core.cell.RefCell U64)) ∧
 160        Nonempty (alloc.rc.Rc (core.cell.RefCell (Slice U8))) := by
 161    obtain ⟨infos,width⟩ := shape
 162    have nonempty : infos.val ≠ [] := by
 163      intro empty
 164      rw [empty] at width
 165      contradiction
 166    cases h : infos.val with
 167    | nil => exact False.elim (nonempty h)
 168    | cons a rest => exact ⟨⟨a.lamports⟩,⟨a.data⟩⟩
 169
 170  /-- Diagnostic empty-type interpretation, NOT a claim about real SDK cells.
 171  The Pubkey bytes contract contains no cell-type or inhabitation clause. -/
 172  theorem empty_cells_stop6
 173      (empty : ∀ x : alloc.rc.Rc (core.cell.RefCell U64), False) :
 174      ¬ FiveInfos6 := by
 175    intro shape
 176    obtain ⟨⟨cell⟩,_⟩ := five_infos_require_cells6 shape
 177    exact empty cell
 178
 179  #print axioms FiveInfos6
 180  #print axioms five_infos_require_cells6
 181  #print axioms empty_cells_stop6
 182  #print axioms rollback_excludes_round5
 183  #print axioms keys_of_arrays6
 184  #print axioms key_arrays_distinct6
 185  #print axioms seven_keys6
 186  #print axioms byte_transfer6
 187  #print axioms transfer_physical6
 188  #print axioms quiet_physical6
 189  #print axioms failed_physical6
 190  end AspisRefine.BorrowFix6
 191  end
```
