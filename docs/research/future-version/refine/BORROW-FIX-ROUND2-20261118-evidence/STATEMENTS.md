# Round 2 exact statements and source bytes

All three modules are diagnostics/local interface lemmas. None is a replacement sequence theorem. Each final source has an exit-0 X21 receipt; unsuccessful earlier bytes are only diagnostics in COMPILES.json.

## AspisVaultOccurrenceArithmeticStop2.lean

SHA256 `bd3b2d4e6b29222dcdb5b9a3246a03ed51a4453c0ed877e7605b4355847afe5c`; clean receipt: BFIX2-arithmetic-06.

```lean
   1 import AspisVaultPoolArithmetic16
   2 
   3 /-! Round 2 premise preflight. The retained arithmetic projection turns one
   4 pure invoke success into a success at EVERY physical predecessor. A positive
   5 transfer to a distinct key then fails at the zero-balance predecessor below.
   6 This is a contract-encoding obstruction, not a counterexample to SPL Token. -/
   7 noncomputable section
   8 namespace AspisRefine.BorrowFix2
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  11 attribute [local instance] Classical.propDecidable
  12 
  13 /-- Initialized non-native legacy image with zero amount. No opaque SDK call. -/
  14 def zeroToken2 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) :
  15     account_write.AccountCopyV1 :=
  16   {base with copied_owner := token, copied_data := ⟨Slice.from
  17     (List.replicate 108 (0#u8) ++ [1#u8] ++ List.replicate 56 (0#u8)) (by
  18       simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  19       scalar_tac)⟩}
  20 
  21 theorem little_endian_zero2 (n : Nat) : littleEndian1 (List.replicate n (0#u8)) = 0 := by
  22   induction n with
  23   | zero => rfl
  24   | succ n ih => simp [List.replicate_succ,littleEndian1,ih]
  25 
  26 theorem zero_token_domain2 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) :
  27     NonNative3 token (zeroToken2 base token) ∧ vaultAmount1 (zeroToken2 base token) = some 0 := by
  28   have bytes : (zeroToken2 base token).copied_data.deref.val =
  29       List.replicate 108 (0#u8) ++ [1#u8] ++ List.replicate 56 (0#u8) := by
  30     simp only [zeroToken2,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val]
  31   have size : (zeroToken2 base token).copied_data.deref.val.length = 165 := by
  32     rw [bytes]
  33     simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  34   have amount : ((zeroToken2 base token).copied_data.deref.val.drop 64).take 8 =
  35       List.replicate 8 (0#u8) := by
  36     rw [bytes]
  37     simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
  38       List.length_cons,List.length_nil,List.take_append,List.take_replicate,
  39       Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.take_zero,List.nil_append,List.append_nil]
  40     rfl
  41   have native : ((zeroToken2 base token).copied_data.deref.val.drop 109).take 4 =
  42       List.replicate 4 (0#u8) := by
  43     rw [bytes]
  44     simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
  45       List.length_cons,List.length_nil,List.take_append,List.take_replicate,
  46       Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.drop_cons,
  47       List.drop_nil,List.replicate_zero,List.nil_append,List.take_nil]
  48     rfl
  49   have state : (zeroToken2 base token).copied_data.deref.val[108]? = some (1#u8) := by
  50     rw [bytes]
  51     simp only [List.getElem?_append,List.length_append,List.length_replicate,
  52       List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,ite_true,ite_false,
  53       Nat.reduceSub,List.getElem?_cons_zero]
  54   exact ⟨⟨rfl,size,state,native⟩,by simp only [vaultAmount1,size,ite_true,amount,little_endian_zero2]⟩
  55 
  56 /-- General zero-source obstruction, independent of any chosen invocation model. -/
  57 theorem raw_positive_transfer_zero_stop2
  58     (src dst : solana_pubkey.Pubkey) (n : Nat) (different : src ≠ dst) (positive : 0 < n)
  59     (before after : account_write.AccountCopyV1) (zero : vaultAmount1 before = some 0) :
  60     ¬ RawEffect3 (.transfer src dst n) src before after := by
  61   rintro ⟨a,amount,_,b,_,_,equation,_⟩
  62   have az : a = 0 := Option.some.inj (amount.symm.trans zero)
  63   simp [movement3,different,Ne.symm different,az] at equation
  64   omega
  65 
  66 /-- This is the premise of AmountEvidence16.pool, retained unchanged from round
  67 16. The counterfactual state is NOT an actual root or part of the call list. -/
  68 theorem unsigned_arithmetic_positive_stop2
  69     (token src dst : solana_pubkey.Pubkey) (n : Nat)
  70     (u : InvocationPostState) (s : SignedInvocationPostState)
  71     (arithmetic : PoolArithmetic16 token u s)
  72     (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  73     (infos : Slice solana_account_info.AccountInfo)
  74     (program : ix.program_id = token)
  75     (decoded : instructionOp3 (ix,[]) = some (.transfer src dst n))
  76     (different : src ≠ dst) (positive : 0 < n)
  77     (success : solana_program.program.invoke ix infos = .ok (.Ok ())) : False := by
  78   let before : PhysicalAccountState := fun _ => zeroToken2 base token
  79   have domain := (zero_token_domain2 base token).1
  80   obtain ⟨op,decode,effect⟩ := arithmetic.1 infos (ix,[]) before (u ix infos before) src
  81     program domain (by simp [unsignedExec16,success])
  82   have same : op = .transfer src dst n := Option.some.inj (decode.symm.trans decoded)
  83   subst op
  84   exact raw_positive_transfer_zero_stop2 src dst n different positive _ _
  85     (zero_token_domain2 base token).2 effect
  86 
  87 theorem signed_arithmetic_positive_stop2
  88     (token src dst : solana_pubkey.Pubkey) (n : Nat)
  89     (u : InvocationPostState) (s : SignedInvocationPostState)
  90     (arithmetic : PoolArithmetic16 token u s)
  91     (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
  92     (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
  93     (program : ix.program_id = token)
  94     (decoded : instructionOp3 (ix,[]) = some (.transfer src dst n))
  95     (different : src ≠ dst) (positive : 0 < n)
  96     (success : solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) : False := by
  97   let before : PhysicalAccountState := fun _ => zeroToken2 base token
  98   have domain := (zero_token_domain2 base token).1
  99   obtain ⟨op,decode,effect⟩ := arithmetic.2 infos seeds (ix,[]) before (s ix infos seeds before) src
 100     program domain (by simp [signedExec16,success])
 101   have same : op = .transfer src dst n := Option.some.inj (decode.symm.trans decoded)
 102   subst op
 103   exact raw_positive_transfer_zero_stop2 src dst n different positive _ _
 104     (zero_token_domain2 base token).2 effect
 105 
 106 #print axioms little_endian_zero2
 107 #print axioms zero_token_domain2
 108 #print axioms raw_positive_transfer_zero_stop2
 109 #print axioms unsigned_arithmetic_positive_stop2
 110 #print axioms signed_arithmetic_positive_stop2
 111 end AspisRefine.BorrowFix2
 112 end
```

## AspisVaultOccurrenceBoundary2.lean

SHA256 `fc25298dad0c720300df58989f4d2a8345520a3a8aa649ea8186a74a384712ee`; clean receipt: BFIX2-boundary-01.

```lean
   1 import AspisBorrowCarriedRead1
   2 import contracts.EntryLamports
   3 import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt
   4 import contracts.RuntimeCpi_S2TrustedSdkBorrow_copyTwoDataAt
   5 import contracts.RuntimeCpi_S2TrustedSdkBorrow_ownerCopyStateAt
   6 
   7 /-! Round 2 interface diagnostics. No sequence applicability is asserted.
   8 The full emitted arguments, not just a transaction position, determine a pure
   9 copy result. EntryData with one cell interpretation similarly fixes a carried
  10 handle's bytes. These are consequences, not additional trust assumptions. -/
  11 namespace AspisRefine.BorrowFix2
  12 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix1
  13 open AspisContracts.RuntimeCpi_S2TrustedSdkBorrow
  14 
  15 /-- Explicit caller/source link at one reached copy boundary. -/
  16 def EmittedOneAt2 (execute : Nat → SignedCopyOneSemantics) (n : Nat)
  17     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  18     (seeds : Slice (Slice (Slice U8))) (index : Usize) : Prop :=
  19   execute n ix infos seeds index = account_write.invoke_signed_copy_v1 ix infos seeds index
  20 
  21 def EmittedTwoAt2 (execute : Nat → SignedCopyTwoSemantics) (n : Nat)
  22     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  23     (seeds : Slice (Slice (Slice U8))) (first second : Usize) : Prop :=
  24   execute n ix infos seeds first second =
  25     account_write.invoke_signed_copy_two_v1 ix infos seeds first second
  26 
  27 def EmittedOwnerAt2 (execute : Nat → OwnerCopySemantics1) (n : Nat)
  28     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  29     (seeds : Slice (Slice (Slice U8))) (ownerIndex index : Usize) : Prop :=
  30   execute n ix infos seeds ownerIndex index =
  31     account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds ownerIndex index
  32 
  33 /-- Equal complete arguments at two linked occurrences force equal results. -/
  34 theorem equal_arguments_one2 (execute : Nat → SignedCopyOneSemantics) (n m : Nat)
  35     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  36     (seeds : Slice (Slice (Slice U8))) (index : Usize)
  37     (linkN : EmittedOneAt2 execute n ix infos seeds index)
  38     (linkM : EmittedOneAt2 execute m ix infos seeds index) :
  39     execute n ix infos seeds index = execute m ix infos seeds index := linkN.trans linkM.symm
  40 
  41 theorem equal_arguments_two2 (execute : Nat → SignedCopyTwoSemantics) (n m : Nat)
  42     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  43     (seeds : Slice (Slice (Slice U8))) (first second : Usize)
  44     (linkN : EmittedTwoAt2 execute n ix infos seeds first second)
  45     (linkM : EmittedTwoAt2 execute m ix infos seeds first second) :
  46     execute n ix infos seeds first second = execute m ix infos seeds first second := linkN.trans linkM.symm
  47 
  48 theorem equal_arguments_owner2 (execute : Nat → OwnerCopySemantics1) (n m : Nat)
  49     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  50     (seeds : Slice (Slice (Slice U8))) (ownerIndex index : Usize)
  51     (linkN : EmittedOwnerAt2 execute n ix infos seeds ownerIndex index)
  52     (linkM : EmittedOwnerAt2 execute m ix infos seeds ownerIndex index) :
  53     execute n ix infos seeds ownerIndex index = execute m ix infos seeds ownerIndex index :=
  54   linkN.trans linkM.symm
  55 
  56 /-- C1 plus the source link freezes just the selected equal-argument copies,
  57 not all physical states. Successful source read-back is an explicit premise. -/
  58 theorem equal_arguments_selected_posts2 (execute : Nat → SignedCopyOneSemantics)
  59     (calls : List Execution21) (n m : Nat) (rN rM : Execution21)
  60     (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
  61     (seeds : Slice (Slice (Slice U8))) (index : Usize)
  62     (linkN : EmittedOneAt2 execute n ix infos seeds index)
  63     (linkM : EmittedOneAt2 execute m ix infos seeds index)
  64     (rowN : copyOneStateAt execute calls n ix infos seeds index rN)
  65     (rowM : copyOneStateAt execute calls m ix infos seeds index rM)
  66     (reachN : ReachedCall calls n ix infos rN) (reachM : ReachedCall calls m ix infos rM)
  67     (a : solana_account_info.AccountInfo) (member : Slice.index_usize infos index = .ok a)
  68     (copy : account_write.AccountCopyV1)
  69     (success : execute n ix infos seeds index = .ok (.Ok copy)) :
  70     rN.post a.key = rM.post a.key := by
  71   have successM : execute m ix infos seeds index = .ok (.Ok copy) :=
  72     (equal_arguments_one2 execute n m ix infos seeds index linkN linkM).symm.trans success
  73   exact (rowN reachN copy a success member).trans (rowM reachM copy a successM member).symm
  74 
  75 /-- One cellBytes fixes entry bytes whenever the same carried data cell recurs.
  76 S2-ENTRY's fresh nonduplicate cells justify fresh entry reconstruction; it does
  77 not identify Rc equality with account-key equality across occurrences. -/
  78 theorem repeated_handle_entry_data2 (cellBytes : PoolCellBytes)
  79     (accounts0 accounts1 : Slice solana_account_info.AccountInfo) (r0 r1 : Execution21)
  80     (entry0 : AspisContracts.EntryData cellBytes accounts0 r0)
  81     (entry1 : AspisContracts.EntryData cellBytes accounts1 r1)
  82     (i0 i1 : Usize) (a0 a1 : solana_account_info.AccountInfo)
  83     (member0 : Slice.index_usize accounts0 i0 = .ok a0)
  84     (member1 : Slice.index_usize accounts1 i1 = .ok a1) (same : a0.data = a1.data) :
  85     (r0.pre a0.key).copied_data.deref = (r1.pre a1.key).copied_data.deref :=
  86   (entry0 i0 a0 member0).symm.trans ((congrArg cellBytes same).trans (entry1 i1 a1 member1))
  87 
  88 theorem changing_entries_fresh_cells2 (cellBytes : PoolCellBytes)
  89     (accounts0 accounts1 : Slice solana_account_info.AccountInfo) (r0 r1 : Execution21)
  90     (entry0 : AspisContracts.EntryData cellBytes accounts0 r0)
  91     (entry1 : AspisContracts.EntryData cellBytes accounts1 r1)
  92     (i : Usize) (a0 a1 : solana_account_info.AccountInfo)
  93     (member0 : Slice.index_usize accounts0 i = .ok a0)
  94     (member1 : Slice.index_usize accounts1 i = .ok a1)
  95     (changed : (r0.pre a0.key).copied_data.deref ≠ (r1.pre a1.key).copied_data.deref) :
  96     a0.data ≠ a1.data ∧ a0 ≠ a1 ∧ accounts0 ≠ accounts1 := by
  97   have cells : a0.data ≠ a1.data := fun same => changed
  98     (repeated_handle_entry_data2 cellBytes accounts0 accounts1 r0 r1 entry0 entry1 i i a0 a1 member0 member1 same)
  99   have handles : a0 ≠ a1 := fun same => cells (congrArg (fun a => a.data) same)
 100   refine ⟨cells,handles,?_⟩
 101   intro same
 102   subst accounts1
 103   exact handles (Result.ok_injective (member0.symm.trans member1))
 104 
 105 #print axioms equal_arguments_one2
 106 #print axioms equal_arguments_two2
 107 #print axioms equal_arguments_owner2
 108 #print axioms equal_arguments_selected_posts2
 109 #print axioms repeated_handle_entry_data2
 110 #print axioms changing_entries_fresh_cells2
 111 end AspisRefine.BorrowFix2
```

## AspisVaultOccurrencePreflightStop2.lean

SHA256 `9665717e838eaf7a3c5d2ca4b958acfa16866d346f16b07aeb5f8f98c46836db`; clean receipt: BFIX2-preflight-02.

```lean
   1 import AspisVaultOccurrenceArithmeticStop2
   2 import AspisVaultPoolSource16
   3 
   4 /-! Failed joint-premise preflight at the emitted settlement boundary.
   5 No complete handler fixture is asserted: the required arithmetic row already
   6 contradicts its positive five-account CPI subcase. This is the round-2 STOP. -/
   7 noncomputable section
   8 namespace AspisRefine.BorrowFix2
   9 open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
  10 open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
  11 
  12 /-- Real TransferChecked wire shape: four metas and ten instruction bytes.
  13 The account-info slice at the handler's CPI boundary has FIVE entries. -/
  14 def transferOne2 (token src mint dst authority : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  15   { program_id := token
  16     accounts := ⟨Array.to_slice (Array.make 4#usize
  17       [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])⟩
  18     data := ⟨Array.to_slice (Array.make 10#usize
  19       [12#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])⟩ }
  20 
  21 theorem transfer_one_decodes2 (token src mint dst authority : solana_pubkey.Pubkey) :
  22     instructionOp3 (transferOne2 token src mint dst authority,[]) = some (.transfer src dst 1) := by
  23   simp [instructionOp3,decodedFlow1,transferOne2,metaKey1,Array.to_slice,Array.make,
  24     alloc.vec.Vec.val,littleEndian1]
  25 
  26 /-- Emitted AspisX2/Funs.lean:19439, settle_deposit_transfer_v1:
  27 invoke_copy_two_v1 ... 0 2, on the five transfer account infos. The retained
  28 unsignedCopySuccess16 row is enough to expose the arithmetic contradiction.
  29 No EntryData or corrected copy interpretation can repair this conjunction. -/
  30 theorem positive_deposit_copy_preflight_stop2
  31     (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
  32     (u : InvocationPostState) (s : SignedInvocationPostState)
  33     (base : account_write.AccountCopyV1)
  34     (infos : Array solana_account_info.AccountInfo 5#usize)
  35     (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
  36     (arithmetic : PoolArithmetic16 token u s)
  37     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
  38     (sourceSuccess : account_write.invoke_copy_two_v1
  39       (transferOne2 token src mint dst authority) (Array.to_slice infos) 0#usize 2#usize = .ok (.Ok copies)) : False := by
  40   exact unsigned_arithmetic_positive_stop2 token src dst 1 u s arithmetic base
  41     (transferOne2 token src mint dst authority) (Array.to_slice infos) rfl
  42     (transfer_one_decodes2 token src mint dst authority) different (by omega)
  43     (copySuccess _ _ _ _ _ sourceSuccess)
  44 
  45 /-- Emitted AspisX2/Funs.lean:25730, settle_terminal_withdrawal_v1:
  46 invoke_signed_copy_two_v1 ... 0 2, also five infos. A transfer followed by a
  47 positive withdrawal fails this same mandatory preflight at the withdrawal. -/
  48 theorem positive_withdrawal_copy_preflight_stop2
  49     (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
  50     (u : InvocationPostState) (s : SignedInvocationPostState)
  51     (base : account_write.AccountCopyV1)
  52     (infos : Array solana_account_info.AccountInfo 5#usize)
  53     (seeds : Slice (Slice (Slice U8)))
  54     (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
  55     (arithmetic : PoolArithmetic16 token u s)
  56     (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
  57     (sourceSuccess : account_write.invoke_signed_copy_two_v1
  58       (transferOne2 token src mint dst authority) (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok copies)) : False := by
  59   exact signed_arithmetic_positive_stop2 token src dst 1 u s arithmetic base
  60     (transferOne2 token src mint dst authority) (Array.to_slice infos) seeds rfl
  61     (transfer_one_decodes2 token src mint dst authority) different (by omega)
  62     (copySuccess.2 _ _ _ _ _ _ sourceSuccess)
  63 
  64 #print axioms transfer_one_decodes2
  65 #print axioms positive_deposit_copy_preflight_stop2
  66 #print axioms positive_withdrawal_copy_preflight_stop2
  67 end AspisRefine.BorrowFix2
  68 end
```
