import AspisVaultPoolArithmetic16

/-! Round 2 premise preflight. The retained arithmetic projection turns one
pure invoke success into a success at EVERY physical predecessor. A positive
transfer to a distinct key then fails at the zero-balance predecessor below.
This is a contract-encoding obstruction, not a counterexample to SPL Token. -/
noncomputable section
namespace AspisRefine.BorrowFix2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable

/-- Initialized non-native legacy image with zero amount. No opaque SDK call. -/
def zeroToken2 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) :
    account_write.AccountCopyV1 :=
  {base with copied_owner := token, copied_data := ⟨Slice.from
    (List.replicate 108 (0#u8) ++ [1#u8] ++ List.replicate 56 (0#u8)) (by
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      scalar_tac)⟩}

theorem little_endian_zero2 (n : Nat) : littleEndian1 (List.replicate n (0#u8)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,littleEndian1,ih]

theorem zero_token_domain2 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) :
    NonNative3 token (zeroToken2 base token) ∧ vaultAmount1 (zeroToken2 base token) = some 0 := by
  have bytes : (zeroToken2 base token).copied_data.deref.val =
      List.replicate 108 (0#u8) ++ [1#u8] ++ List.replicate 56 (0#u8) := by
    simp only [zeroToken2,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val]
  have size : (zeroToken2 base token).copied_data.deref.val.length = 165 := by
    rw [bytes]
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  have amount : ((zeroToken2 base token).copied_data.deref.val.drop 64).take 8 =
      List.replicate 8 (0#u8) := by
    rw [bytes]
    simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,List.take_append,List.take_replicate,
      Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.take_zero,List.nil_append,List.append_nil]
    rfl
  have native : ((zeroToken2 base token).copied_data.deref.val.drop 109).take 4 =
      List.replicate 4 (0#u8) := by
    rw [bytes]
    simp only [List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,List.take_append,List.take_replicate,
      Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.drop_cons,
      List.drop_nil,List.replicate_zero,List.nil_append,List.take_nil]
    rfl
  have state : (zeroToken2 base token).copied_data.deref.val[108]? = some (1#u8) := by
    rw [bytes]
    simp only [List.getElem?_append,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,ite_true,ite_false,
      Nat.reduceSub,List.getElem?_cons_zero]
  exact ⟨⟨rfl,size,state,native⟩,by simp only [vaultAmount1,size,ite_true,amount,little_endian_zero2]⟩

/-- General zero-source obstruction, independent of any chosen invocation model. -/
theorem raw_positive_transfer_zero_stop2
    (src dst : solana_pubkey.Pubkey) (n : Nat) (different : src ≠ dst) (positive : 0 < n)
    (before after : account_write.AccountCopyV1) (zero : vaultAmount1 before = some 0) :
    ¬ RawEffect3 (.transfer src dst n) src before after := by
  rintro ⟨a,amount,_,b,_,_,equation,_⟩
  have az : a = 0 := Option.some.inj (amount.symm.trans zero)
  simp [movement3,different,Ne.symm different,az] at equation
  omega

/-- This is the premise of AmountEvidence16.pool, retained unchanged from round
16. The counterfactual state is NOT an actual root or part of the call list. -/
theorem unsigned_arithmetic_positive_stop2
    (token src dst : solana_pubkey.Pubkey) (n : Nat)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (arithmetic : PoolArithmetic16 token u s)
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (program : ix.program_id = token)
    (decoded : instructionOp3 (ix,[]) = some (.transfer src dst n))
    (different : src ≠ dst) (positive : 0 < n)
    (success : solana_program.program.invoke ix infos = .ok (.Ok ())) : False := by
  let before : PhysicalAccountState := fun _ => zeroToken2 base token
  have domain := (zero_token_domain2 base token).1
  obtain ⟨op,decode,effect⟩ := arithmetic.1 infos (ix,[]) before (u ix infos before) src
    program domain (by simp [unsignedExec16,success])
  have same : op = .transfer src dst n := Option.some.inj (decode.symm.trans decoded)
  subst op
  exact raw_positive_transfer_zero_stop2 src dst n different positive _ _
    (zero_token_domain2 base token).2 effect

theorem signed_arithmetic_positive_stop2
    (token src dst : solana_pubkey.Pubkey) (n : Nat)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (arithmetic : PoolArithmetic16 token u s)
    (base : account_write.AccountCopyV1) (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (seeds : Slice (Slice (Slice U8)))
    (program : ix.program_id = token)
    (decoded : instructionOp3 (ix,[]) = some (.transfer src dst n))
    (different : src ≠ dst) (positive : 0 < n)
    (success : solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) : False := by
  let before : PhysicalAccountState := fun _ => zeroToken2 base token
  have domain := (zero_token_domain2 base token).1
  obtain ⟨op,decode,effect⟩ := arithmetic.2 infos seeds (ix,[]) before (s ix infos seeds before) src
    program domain (by simp [signedExec16,success])
  have same : op = .transfer src dst n := Option.some.inj (decode.symm.trans decoded)
  subst op
  exact raw_positive_transfer_zero_stop2 src dst n different positive _ _
    (zero_token_domain2 base token).2 effect

#print axioms little_endian_zero2
#print axioms zero_token_domain2
#print axioms raw_positive_transfer_zero_stop2
#print axioms unsigned_arithmetic_positive_stop2
#print axioms signed_arithmetic_positive_stop2
end AspisRefine.BorrowFix2
end
