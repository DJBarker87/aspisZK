# Round 3 exact source and statement appendix
All paths below are additions. Line numbers belong to the source bytes hashed here. Full statements include every binder and definition used to interpret the local interface. No complete runtime refinement is claimed.

## docs/research/future-version/lean/refine/AspisStackHeightOccurrenceCheck3.lean
SHA256 e52973921d0b36e2f739b0667e5a479d6214f3a763f6b42269bd0d5dbb3bf36a
```lean
   1  import AspisStateRawForeign10
   2  
   3  /-! Round 3: kernel check of class H, before installing a replacement. -/
   4  namespace AspisRefine.BorrowFix3
   5  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   6  open AspisRefine.State.RawForeign10 AspisRefine.Pool.VaultCons.Hybrid15
   7  
   8  theorem rules_top_success_stop3
   9      (pool current : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
  10      (infos topInfos : Slice solana_account_info.AccountInfo) (data : Slice U8)
  11      (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
  12      (success : Bool) (body : Execution21) (program : ix.program_id = pool)
  13      (rules : Rules10 pool current (.call ix infos signers before after success body))
  14      (topSuccess : processor.process_instruction pool topInfos data = .ok (.Ok ())) : False := by
  15    obtain ⟨height,top,stack,constant,nested,_⟩ := rules.1 program
  16    exact nested_not_success15 pool topInfos data height top stack constant nested topSuccess
  17  
  18  #print axioms rules_top_success_stop3
  19  end AspisRefine.BorrowFix3
```

## docs/research/future-version/lean/refine/AspisAmountOccurrenceFixtures3.lean
SHA256 893cab87ebb1bd760057e417c105df690ec1813e5bdf69fb2b272c91c12164a2
```lean
   1  import contracts.SPL_LEGACY_EXEC21_amountEffectAt
   2  import AspisVaultOccurrencePreflightStop2
   3  
   4  noncomputable section
   5  namespace AspisRefine.BorrowFix3
   6  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix1
   7  open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
   8  open AspisRefine.BorrowFix2 AspisContracts.SPL_LEGACY_EXEC21
   9  attribute [local instance] Classical.propDecidable
  10  
  11  /-- Small byte fixtures, never a generated large recurrence. -/
  12  def tokenByte3 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) (n : U8) :
  13      account_write.AccountCopyV1 :=
  14    {base with copied_owner := token, copied_data := ⟨Slice.from
  15      (List.replicate 64 (0#u8) ++ [n] ++ List.replicate 43 (0#u8) ++
  16        [1#u8] ++ List.replicate 56 (0#u8)) (by
  17          simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  18          scalar_tac)⟩}
  19  
  20  theorem token_byte_amount3 (base : account_write.AccountCopyV1)
  21      (token : solana_pubkey.Pubkey) (n : U8) :
  22      NonNative3 token (tokenByte3 base token n) ∧
  23        vaultAmount1 (tokenByte3 base token n) = some n.val := by
  24    have bytes : (tokenByte3 base token n).copied_data.deref.val =
  25        List.replicate 64 (0#u8) ++ [n] ++ List.replicate 43 (0#u8) ++
  26          [1#u8] ++ List.replicate 56 (0#u8) := by
  27      simp only [tokenByte3,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val]
  28    have size : (tokenByte3 base token n).copied_data.deref.val.length = 165 := by
  29      rw [bytes]
  30      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  31    have amount : ((tokenByte3 base token n).copied_data.deref.val.drop 64).take 8 =
  32        n :: List.replicate 7 (0#u8) := by
  33      rw [bytes]
  34      simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
  35        List.length_cons,List.length_nil,List.take_append,List.take_replicate,
  36        Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.take_zero,List.nil_append,List.append_nil]
  37      rfl
  38    have native : ((tokenByte3 base token n).copied_data.deref.val.drop 109).take 4 =
  39        List.replicate 4 (0#u8) := by
  40      rw [bytes]
  41      simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
  42        List.length_cons,List.length_nil,List.take_append,List.take_replicate,
  43        Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.drop_cons,
  44        List.drop_nil,List.replicate_zero,List.nil_append,List.take_nil]
  45      rfl
  46    have state : (tokenByte3 base token n).copied_data.deref.val[108]? = some (1#u8) := by
  47      rw [bytes]
  48      simp only [List.getElem?_append,List.length_append,List.length_replicate,
  49        List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,ite_true,ite_false,
  50        Nat.reduceSub,List.getElem?_cons_zero]
  51    exact ⟨⟨rfl,size,state,native⟩,by
  52      simp only [vaultAmount1,size,ite_true,amount,littleEndian1,little_endian_zero2,
  53        Nat.mul_zero,Nat.add_zero]⟩
  54  
  55  theorem byte_three_val3 : (3#u8).val = 3 := by decide
  56  theorem byte_two_val3 : (2#u8).val = 2 := by decide
  57  
  58  /-- Three successive states: (source,destination) = (3,0),(2,1),(1,2). -/
  59  def balanceState3 (base : account_write.AccountCopyV1) (token src dst : solana_pubkey.Pubkey)
  60      (s d : U8) : PhysicalAccountState := fun key =>
  61    tokenByte3 base token (if key = src then s else if key = dst then d else 0#u8)
  62  
  63  def transferCall3 (ix : solana_instruction.Instruction)
  64      (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState) : Execution21 :=
  65    .call ix infos [] before after true (.atom before after)
  66  
  67  theorem small_transfer_effect3 (base : account_write.AccountCopyV1)
  68      (token src dst : solana_pubkey.Pubkey) (different : src ≠ dst)
  69      (s d s' d' : U8) (debit : s'.val + 1 = s.val) (credit : d'.val = d.val + 1) :
  70      ∀ key, RawEffect3 (.transfer src dst 1) key
  71        (balanceState3 base token src dst s d key)
  72        (balanceState3 base token src dst s' d' key) := by
  73    intro key
  74    have bound (n : U8) : n.val < 2^64 := by have := n.hmax; norm_num [U8.max, U8.numBits] at this ⊢; omega
  75    by_cases hs : key = src
  76    · subst key
  77      simp only [balanceState3,ite_true,byte_three_val3,byte_two_val3]
  78      refine ⟨s.val,(token_byte_amount3 base token s).2,bound s,
  79        s'.val,(token_byte_amount3 base token s').2,bound s',?_,?_⟩
  80      · simpa [movement3,different,Ne.symm different] using debit
  81      · simp [movement3,different,Ne.symm different]
  82    · by_cases hd : key = dst
  83      · subst key
  84        simp only [balanceState3,hs,ite_false,ite_true]
  85        refine ⟨d.val,(token_byte_amount3 base token d).2,bound d,
  86          d'.val,(token_byte_amount3 base token d').2,bound d',?_,?_⟩
  87        · simpa [movement3,different,Ne.symm different] using credit
  88        · simp [movement3,different,Ne.symm different]
  89      · simp only [balanceState3,hs,hd,ite_false]
  90        refine ⟨0,(token_byte_amount3 base token (0#u8)).2,by norm_num,
  91          0,(token_byte_amount3 base token (0#u8)).2,by norm_num,?_,?_⟩
  92        · simp [movement3,different,Ne.symm hs,Ne.symm hd]
  93        · intro _; rfl
  94  
  95  theorem reached_transfer3 (calls : List Execution21) (n : Nat)
  96      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  97      (b a : PhysicalAccountState) (member : calls[n]? = some (transferCall3 ix infos b a)) :
  98      ReachedCall calls n ix infos (transferCall3 ix infos b a) :=
  99    ⟨member,[],b,a,.atom b a,rfl⟩
 100  
 101  theorem successive_pair3 (ix : solana_instruction.Instruction)
 102      (infos : Slice solana_account_info.AccountInfo) (b m a : PhysicalAccountState) :
 103      SuccessiveCalls [transferCall3 ix infos b m,transferCall3 ix infos m a] := by
 104    intro n x y hx hy
 105    cases n with
 106    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
 107              simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hy
 108              subst x; subst y; rfl
 109    | succ n => cases n <;> simp at hy
 110  
 111  theorem two_transfers_satisfier3 (base : account_write.AccountCopyV1)
 112      (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
 113      (infos : Slice solana_account_info.AccountInfo) :
 114      let ix := transferOne2 token src mint dst authority
 115      let b := balanceState3 base token src dst 3#u8 0#u8
 116      let m := balanceState3 base token src dst 2#u8 1#u8
 117      let a := balanceState3 base token src dst 1#u8 2#u8
 118      let first := transferCall3 ix infos b m
 119      let second := transferCall3 ix infos m a
 120      let calls := [first,second]
 121      SuccessiveCalls calls ∧ ReachedCall calls 0 ix infos first ∧
 122        ReachedCall calls 1 ix infos second ∧
 123        amountEffectAt token calls 0 ix infos first ∧
 124        amountEffectAt token calls 1 ix infos second ∧
 125        vaultAmount1 (first.pre src) = some 3 ∧
 126        vaultAmount1 (second.pre src) = some 2 ∧
 127        first.post = second.pre := by
 128    dsimp only
 129    refine ⟨successive_pair3 _ _ _ _ _,reached_transfer3 _ _ _ _ _ _ rfl,
 130      reached_transfer3 _ _ _ _ _ _ rfl,?_,?_,?_,?_,rfl⟩
 131    · intro _ _ key _
 132      exact ⟨_,transfer_one_decodes2 token src mint dst authority,
 133        small_transfer_effect3 base token src dst different 3#u8 0#u8 2#u8 1#u8 (by decide) (by decide) key⟩
 134    · intro _ _ key _
 135      exact ⟨_,transfer_one_decodes2 token src mint dst authority,
 136        small_transfer_effect3 base token src dst different 2#u8 1#u8 1#u8 2#u8 (by decide) (by decide) key⟩
 137    · simpa only [transferCall3,Execution21.pre,balanceState3,ite_true,byte_three_val3,byte_two_val3] using
 138        (token_byte_amount3 base token (3#u8)).2
 139    · simpa only [transferCall3,Execution21.pre,balanceState3,ite_true,byte_three_val3,byte_two_val3] using
 140        (token_byte_amount3 base token (2#u8)).2
 141  
 142  /-- Both executions can return Unit success at equal arguments; the pure
 143  invoke contains no account post-state. Linking outcome does NOT freeze it. -/
 144  def InvokeSuccessAt3 (ix : solana_instruction.Instruction)
 145      (infos : Slice solana_account_info.AccountInfo) (success : Bool) : Prop :=
 146    success = true ↔ solana_program.program.invoke ix infos = .ok (.Ok ())
 147  
 148  theorem equal_arguments_outcomes3 (ix : solana_instruction.Instruction)
 149      (infos : Slice solana_account_info.AccountInfo) (a b : Bool)
 150      (first : InvokeSuccessAt3 ix infos a) (second : InvokeSuccessAt3 ix infos b) : a = b := by
 151    cases a <;> cases b <;> simp_all [InvokeSuccessAt3]
 152  
 153  /-- Caller obligation identifying this exact call and its success outcome. -/
 154  def EmittedInvokeAt3 (calls : List Execution21) (n : Nat)
 155      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 156      (root : Execution21) : Prop :=
 157    calls[n]? = some root ∧ ∃ signers before after success body,
 158      root = .call ix infos signers before after success body ∧ InvokeSuccessAt3 ix infos success
 159  
 160  theorem emitted_success_reached3 (calls : List Execution21) (n : Nat)
 161      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 162      (root : Execution21) (link : EmittedInvokeAt3 calls n ix infos root)
 163      (success : solana_program.program.invoke ix infos = .ok (.Ok ())) :
 164      ReachedCall calls n ix infos root := by
 165    obtain ⟨member,signers,b,a,flag,body,equal,outcome⟩ := link
 166    have good : flag = true := outcome.mpr success
 167    subst flag
 168    exact ⟨member,signers,b,a,body,equal⟩
 169  
 170  theorem reached_emitted_link3 (calls : List Execution21) (n : Nat)
 171      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
 172      (root : Execution21) (reach : ReachedCall calls n ix infos root)
 173      (success : solana_program.program.invoke ix infos = .ok (.Ok ())) :
 174      EmittedInvokeAt3 calls n ix infos root := by
 175    obtain ⟨member,signers,b,a,body,equal⟩ := reach
 176    exact ⟨member,signers,b,a,true,body,equal,⟨fun _ => success,fun _ => rfl⟩⟩
 177  
 178  theorem old_refuted_new_holds3 (base : account_write.AccountCopyV1)
 179      (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
 180      (infos : Slice solana_account_info.AccountInfo)
 181      (u : InvocationPostState) (s : SignedInvocationPostState)
 182      (success : solana_program.program.invoke (transferOne2 token src mint dst authority) infos = .ok (.Ok ())) :
 183      let ix := transferOne2 token src mint dst authority
 184      let b := balanceState3 base token src dst 3#u8 0#u8
 185      let m := balanceState3 base token src dst 2#u8 1#u8
 186      let a := balanceState3 base token src dst 1#u8 2#u8
 187      let first := transferCall3 ix infos b m
 188      let second := transferCall3 ix infos m a
 189      amountEffectAt token [first,second] 0 ix infos first ∧
 190        amountEffectAt token [first,second] 1 ix infos second ∧
 191        InvokeSuccessAt3 ix infos true ∧
 192        EmittedInvokeAt3 [first,second] 0 ix infos first ∧
 193        EmittedInvokeAt3 [first,second] 1 ix infos second ∧ ¬ PoolArithmetic16 token u s := by
 194    dsimp only
 195    refine ⟨(two_transfers_satisfier3 base token src mint dst authority different infos).2.2.2.1,
 196      (two_transfers_satisfier3 base token src mint dst authority different infos).2.2.2.2.1,
 197      ?_,?_,?_,?_⟩
 198    · exact ⟨fun _ => success,fun _ => rfl⟩
 199    · exact reached_emitted_link3 _ _ _ _ _
 200        (two_transfers_satisfier3 base token src mint dst authority different infos).2.1 success
 201    · exact reached_emitted_link3 _ _ _ _ _
 202        (two_transfers_satisfier3 base token src mint dst authority different infos).2.2.1 success
 203    · intro old
 204      exact unsigned_arithmetic_positive_stop2 token src dst 1 u s old base _ infos rfl
 205        (transfer_one_decodes2 token src mint dst authority) different (by omega) success
 206  
 207  /-- A successful occurrence that omits its positive source debit is rejected. -/
 208  theorem no_debit_violator3 (base : account_write.AccountCopyV1)
 209      (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
 210      (infos : Slice solana_account_info.AccountInfo) :
 211      let ix := transferOne2 token src mint dst authority
 212      let b := balanceState3 base token src dst 3#u8 0#u8
 213      let root := transferCall3 ix infos b b
 214      ¬ amountEffectAt token [root] 0 ix infos root := by
 215    dsimp only
 216    intro row
 217    obtain ⟨op,decoded,effect⟩ := row (reached_transfer3 _ _ _ _ _ _ rfl) rfl src
 218      (by simpa only [transferCall3,Execution21.pre,balanceState3,ite_true,byte_three_val3,byte_two_val3] using
 219        (token_byte_amount3 base token (3#u8)).1)
 220    have same := Option.some.inj (decoded.symm.trans (transfer_one_decodes2 token src mint dst authority))
 221    subst op
 222    obtain ⟨a,ha,_,b,hb,_,eq,_⟩ := effect
 223    have h3 : vaultAmount1 (balanceState3 base token src dst 3#u8 0#u8 src) = some 3 := by
 224      simpa only [balanceState3,ite_true,byte_three_val3,byte_two_val3] using (token_byte_amount3 base token (3#u8)).2
 225    have aa := Option.some.inj (ha.symm.trans h3)
 226    have bb := Option.some.inj (hb.symm.trans h3)
 227    simp [movement3,different,Ne.symm different,aa,bb] at eq
 228  
 229  theorem insufficient_violator3 (base : account_write.AccountCopyV1)
 230      (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
 231      (infos : Slice solana_account_info.AccountInfo) (after : PhysicalAccountState) :
 232      let ix := transferOne2 token src mint dst authority
 233      let b : PhysicalAccountState := fun _ => zeroToken2 base token
 234      let root := transferCall3 ix infos b after
 235      ¬ amountEffectAt token [root] 0 ix infos root := by
 236    dsimp only
 237    intro row
 238    obtain ⟨op,decoded,effect⟩ := row (reached_transfer3 _ _ _ _ _ _ rfl) rfl src (zero_token_domain2 base token).1
 239    have same := Option.some.inj (decoded.symm.trans (transfer_one_decodes2 token src mint dst authority))
 240    subst op
 241    exact raw_positive_transfer_zero_stop2 src dst 1 different (by omega) _ _
 242      (zero_token_domain2 base token).2 effect
 243  
 244  #print axioms byte_three_val3
 245  #print axioms byte_two_val3
 246  #print axioms reached_transfer3
 247  #print axioms successive_pair3
 248  #print axioms emitted_success_reached3
 249  #print axioms reached_emitted_link3
 250  #print axioms token_byte_amount3
 251  #print axioms small_transfer_effect3
 252  #print axioms two_transfers_satisfier3
 253  #print axioms equal_arguments_outcomes3
 254  #print axioms old_refuted_new_holds3
 255  #print axioms no_debit_violator3
 256  #print axioms insufficient_violator3
 257  end AspisRefine.BorrowFix3
 258  end
```

## docs/research/future-version/lean/refine/AspisStackHeightOccurrenceFixtures3.lean
SHA256 2d9a0ce991958572f36c3a7b2d28b39e7f2e39ad51de9ff5ac61680315ab7e0f
```lean
   1  import contracts.RuntimeStackHeight_stackHeightAt
   2  import AspisStackHeightOccurrenceCheck3
   3  
   4  namespace AspisRefine.BorrowFix3
   5  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   6  open AspisContracts.RuntimeStackHeight
   7  
   8  /-- Structural tree fixture: the outer successful invocation catches a failed
   9  nested Pool attempt. No opaque processor success or compiler fidelity assumed. -/
  10  theorem top_nested_satisfier3
  11      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  12      (state : PhysicalAccountState) (top nested : Usize) (different : top ≠ nested) :
  13      let child := Execution21.call ix infos [] state state false (.atom state state)
  14      let root := Execution21.call ix infos [] state state true child
  15      let calls := [root,child]
  16      let observe := fun n => Result.ok (if n = 0 then top else nested)
  17      ReachedInvocation calls 0 ix infos root ∧
  18        ReachedInvocation calls 1 ix infos child ∧ root.RootSuccess ∧
  19        child.post = child.pre ∧
  20        stackHeightAt observe calls 0 ix infos root top ∧
  21        stackHeightAt observe calls 1 ix infos child nested ∧ observe 0 ≠ observe 1 := by
  22    refine ⟨⟨rfl,⟨[],state,state,true,_,rfl⟩⟩,
  23      ⟨rfl,⟨[],state,state,false,_,rfl⟩⟩,rfl,rfl,?_,?_,?_⟩
  24    · intro _; rfl
  25    · intro _; rfl
  26    · simpa using different
  27  
  28  theorem height_violator3
  29      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  30      (state : PhysicalAccountState) (top nested : Usize) (different : top ≠ nested) :
  31      let root := Execution21.call ix infos [] state state false (.atom state state)
  32      ¬ stackHeightAt (fun _ => .ok top) [root] 0 ix infos root nested := by
  33    dsimp only
  34    intro row
  35    exact different (Result.ok_injective (row ⟨rfl,⟨[],state,state,false,_,rfl⟩⟩))
  36  
  37  /-- Caller/source obligation; NOT the runtime height row. Applying this to
  38  both top and nested observations of one pure emission is impossible. -/
  39  def EmittedHeightAt3 (observe : Nat → Result Usize) (n : Nat) : Prop :=
  40    observe n = processor.runtime_stack_height_v1
  41  
  42  theorem equal_pure_heights3 (observe : Nat → Result Usize) (n m : Nat)
  43      (first : EmittedHeightAt3 observe n) (second : EmittedHeightAt3 observe m) :
  44      observe n = observe m := first.trans second.symm
  45  
  46  theorem height_pure_link_stop3 (observe : Nat → Result Usize)
  47      (calls : List Execution21) (n m : Nat) (a b : Execution21)
  48      (ix iy : solana_instruction.Instruction)
  49      (infos others : Slice solana_account_info.AccountInfo) (top nested : Usize)
  50      (different : top ≠ nested)
  51      (first : stackHeightAt observe calls n ix infos a top)
  52      (second : stackHeightAt observe calls m iy others b nested)
  53      (reachFirst : ReachedInvocation calls n ix infos a)
  54      (reachSecond : ReachedInvocation calls m iy others b)
  55      (linkFirst : EmittedHeightAt3 observe n) (linkSecond : EmittedHeightAt3 observe m) : False := by
  56    exact different (Result.ok_injective
  57      ((first reachFirst).symm.trans ((equal_pure_heights3 observe n m linkFirst linkSecond).trans
  58        (second reachSecond))))
  59  
  60  #print axioms top_nested_satisfier3
  61  #print axioms height_violator3
  62  #print axioms equal_pure_heights3
  63  #print axioms height_pure_link_stop3
  64  end AspisRefine.BorrowFix3
```

## docs/research/future-version/lean/refine/contracts/SPL_LEGACY_EXEC21_amountEffectAt.lean
SHA256 ba31c7d1dbbd12df231ea99d9584a5b11a44b8ee73ce0601716eadc2972f5992
```lean
   1  import contracts.RuntimeCpi_copyOccurrence1
   2  import AspisVaultAmountEffect3
   3  
   4  /-! Re-encoding of SPL-LEGACY-EXEC21 (AspisVaultAmountEffect3:6-22).
   5  No new adoption. Success is the selected call constructor's flag; both
   6  physical states belong to that call. Source/list provenance is a caller duty. -/
   7  namespace AspisX2
   8  open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1
   9  open AspisRefine.Pool.VaultCons
  10  
  11  def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt
  12      (token : solana_pubkey.Pubkey) (calls : List Execution21) (n : Nat)
  13      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  14      (root : Execution21) : Prop :=
  15    ReachedCall calls n ix infos root → ix.program_id = token →
  16    ∀ key, NonNative3 token (root.pre key) →
  17      ∃ op, instructionOp3 (ix,[]) = some op ∧ RawEffect3 op key (root.pre key) (root.post key)
  18  end AspisX2
```

## docs/research/future-version/lean/refine/contracts/RuntimeStackHeight_stackHeightAt.lean
SHA256 69f37a6dceb4481ea0376bdd993dd7a8b5340604c435b507acaa0d86b126199e
```lean
   1  import contracts.RuntimeCpi_copyOccurrence1
   2  
   3  /-! RuntimeStackHeight: observed invocation depth at one selected invocation.
   4  The reached list includes rejected calls. The invocation's path/depth and
   5  source observation provenance are caller obligations, not supplied by Nat. -/
   6  namespace AspisRefine.BorrowFix3
   7  open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
   8  
   9  def ReachedInvocation (calls : List Execution21) (n : Nat)
  10      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  11      (root : Execution21) : Prop :=
  12    calls[n]? = some root ∧ ∃ signers before after success body,
  13      root = .call ix infos signers before after success body
  14  end AspisRefine.BorrowFix3
  15  namespace AspisX2
  16  open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix3
  17  
  18  def _root_.AspisContracts.RuntimeStackHeight.stackHeightAt
  19      (observe : Nat → Result Usize) (calls : List Execution21) (n : Nat)
  20      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  21      (root : Execution21) (depth : Usize) : Prop :=
  22    ReachedInvocation calls n ix infos root → observe n = .ok depth
  23  end AspisX2
```
