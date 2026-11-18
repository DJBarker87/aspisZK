import contracts.SPL_LEGACY_EXEC21_amountEffectAt
import AspisVaultOccurrencePreflightStop2

noncomputable section
namespace AspisRefine.BorrowFix3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix2 AspisContracts.SPL_LEGACY_EXEC21
attribute [local instance] Classical.propDecidable

/-- Small byte fixtures, never a generated large recurrence. -/
def tokenByte3 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) (n : U8) :
    account_write.AccountCopyV1 :=
  {base with copied_owner := token, copied_data := ⟨Slice.from
    (List.replicate 64 (0#u8) ++ [n] ++ List.replicate 43 (0#u8) ++
      [1#u8] ++ List.replicate 56 (0#u8)) (by
        simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        scalar_tac)⟩}

theorem token_byte_amount3 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (n : U8) :
    NonNative3 token (tokenByte3 base token n) ∧
      vaultAmount1 (tokenByte3 base token n) = some n.val := by
  simp [NonNative3,tokenByte3,vaultAmount1,alloc.vec.Vec.deref,alloc.vec.Vec.val,
    Slice.from_val,List.drop_append,List.take_append,littleEndian1]

/-- Three successive states: (source,destination) = (3,0),(2,1),(1,2). -/
def balanceState3 (base : account_write.AccountCopyV1) (token src dst : solana_pubkey.Pubkey)
    (s d : U8) : PhysicalAccountState := fun key =>
  tokenByte3 base token (if key = src then s else if key = dst then d else 0#u8)

def transferCall3 (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (before after : PhysicalAccountState) : Execution21 :=
  .call ix infos [] before after true (.atom before after)

theorem small_transfer_effect3 (base : account_write.AccountCopyV1)
    (token src dst : solana_pubkey.Pubkey) (different : src ≠ dst)
    (s d s' d' : U8) (debit : s'.val + 1 = s.val) (credit : d'.val = d.val + 1) :
    ∀ key, RawEffect3 (.transfer src dst 1) key
      (balanceState3 base token src dst s d key)
      (balanceState3 base token src dst s' d' key) := by
  intro key
  have bound (n : U8) : n.val < 2^64 := by have := n.hmax; norm_num [U8.max, U8.numBits] at this ⊢; omega
  by_cases hs : key = src
  · subst key
    simp only [balanceState3,ite_true]
    refine ⟨s.val,(token_byte_amount3 base token s).2,bound s,
      s'.val,(token_byte_amount3 base token s').2,bound s',?_,?_⟩
    · simpa [movement3,different,Ne.symm different] using debit
    · simp [movement3,different,Ne.symm different]
  · by_cases hd : key = dst
    · subst key
      simp only [balanceState3,hs,ite_false,ite_true]
      refine ⟨d.val,(token_byte_amount3 base token d).2,bound d,
        d'.val,(token_byte_amount3 base token d').2,bound d',?_,?_⟩
      · simpa [movement3,different,Ne.symm different] using credit
      · simp [movement3,different,Ne.symm different]
    · simp only [balanceState3,hs,hd,ite_false]
      refine ⟨0,(token_byte_amount3 base token (0#u8)).2,by norm_num,
        0,(token_byte_amount3 base token (0#u8)).2,by norm_num,?_,?_⟩
      · simp [movement3,different,Ne.symm hs,Ne.symm hd]
      · intro _; rfl

theorem two_transfers_satisfier3 (base : account_write.AccountCopyV1)
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (infos : Slice solana_account_info.AccountInfo) :
    let ix := transferOne2 token src mint dst authority
    let b := balanceState3 base token src dst 3#u8 0#u8
    let m := balanceState3 base token src dst 2#u8 1#u8
    let a := balanceState3 base token src dst 1#u8 2#u8
    let first := transferCall3 ix infos b m
    let second := transferCall3 ix infos m a
    let calls := [first,second]
    SuccessiveCalls calls ∧ ReachedCall calls 0 ix infos first ∧
      ReachedCall calls 1 ix infos second ∧
      amountEffectAt token calls 0 ix infos first ∧
      amountEffectAt token calls 1 ix infos second ∧
      vaultAmount1 (first.pre src) = some 3 ∧
      vaultAmount1 (second.pre src) = some 2 ∧
      first.post = second.pre := by
  dsimp only
  refine ⟨?_,⟨rfl,⟨[],_,_,_,rfl⟩⟩,⟨rfl,⟨[],_,_,_,rfl⟩⟩,?_,?_,?_,?_,rfl⟩
  · intro n x y hx hy
    cases n with
    | zero => simp at hx hy; subst x; subst y; rfl
    | succ n => cases n <;> simp at hy
  · intro _ _ key _
    exact ⟨_,transfer_one_decodes2 token src mint dst authority,
      small_transfer_effect3 base token src dst different 3#u8 0#u8 2#u8 1#u8 (by decide) (by decide) key⟩
  · intro _ _ key _
    exact ⟨_,transfer_one_decodes2 token src mint dst authority,
      small_transfer_effect3 base token src dst different 2#u8 1#u8 1#u8 2#u8 (by decide) (by decide) key⟩
  · exact (token_byte_amount3 base token (3#u8)).2
  · exact (token_byte_amount3 base token (2#u8)).2

/-- Both executions can return Unit success at equal arguments; the pure
invoke contains no account post-state. Linking outcome does NOT freeze it. -/
def InvokeSuccessAt3 (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (success : Bool) : Prop :=
  success = true ↔ solana_program.program.invoke ix infos = .ok (.Ok ())

theorem equal_arguments_outcomes3 (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (a b : Bool)
    (first : InvokeSuccessAt3 ix infos a) (second : InvokeSuccessAt3 ix infos b) : a = b := by
  cases a <;> cases b <;> simp_all [InvokeSuccessAt3]

theorem old_refuted_new_holds3 (base : account_write.AccountCopyV1)
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (infos : Slice solana_account_info.AccountInfo)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (success : solana_program.program.invoke (transferOne2 token src mint dst authority) infos = .ok (.Ok ())) :
    let ix := transferOne2 token src mint dst authority
    let b := balanceState3 base token src dst 3#u8 0#u8
    let m := balanceState3 base token src dst 2#u8 1#u8
    let a := balanceState3 base token src dst 1#u8 2#u8
    let first := transferCall3 ix infos b m
    let second := transferCall3 ix infos m a
    amountEffectAt token [first,second] 0 ix infos first ∧
      amountEffectAt token [first,second] 1 ix infos second ∧
      InvokeSuccessAt3 ix infos true ∧ ¬ PoolArithmetic16 token u s := by
  refine ⟨(two_transfers_satisfier3 base token src mint dst authority different infos).2.2.2.1,
    (two_transfers_satisfier3 base token src mint dst authority different infos).2.2.2.2.1,
    ?_,?_⟩
  · exact ⟨fun _ => success,fun _ => rfl⟩
  · intro old
    exact unsigned_arithmetic_positive_stop2 token src dst 1 u s old base _ infos rfl
      (transfer_one_decodes2 token src mint dst authority) different (by omega) success

/-- A successful occurrence that omits its positive source debit is rejected. -/
theorem no_debit_violator3 (base : account_write.AccountCopyV1)
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (infos : Slice solana_account_info.AccountInfo) :
    let ix := transferOne2 token src mint dst authority
    let b := balanceState3 base token src dst 3#u8 0#u8
    let root := transferCall3 ix infos b b
    ¬ amountEffectAt token [root] 0 ix infos root := by
  intro row
  obtain ⟨op,decoded,effect⟩ := row ⟨rfl,⟨[],_,_,_,rfl⟩⟩ rfl src
    (token_byte_amount3 base token (3#u8)).1
  have same := Option.some.inj (decoded.symm.trans (transfer_one_decodes2 token src mint dst authority))
  subst op
  obtain ⟨a,ha,_,b,hb,_,eq,_⟩ := effect
  have h3 : vaultAmount1 (balanceState3 base token src dst 3#u8 0#u8 src) = some 3 :=
    (token_byte_amount3 base token (3#u8)).2
  have aa := Option.some.inj (ha.symm.trans h3)
  have bb := Option.some.inj (hb.symm.trans h3)
  simp [movement3,different,Ne.symm different,aa,bb] at eq

theorem insufficient_violator3 (base : account_write.AccountCopyV1)
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (infos : Slice solana_account_info.AccountInfo) (after : PhysicalAccountState) :
    let ix := transferOne2 token src mint dst authority
    let b : PhysicalAccountState := fun _ => zeroToken2 base token
    let root := transferCall3 ix infos b after
    ¬ amountEffectAt token [root] 0 ix infos root := by
  intro row
  obtain ⟨op,decoded,effect⟩ := row ⟨rfl,⟨[],_,_,_,rfl⟩⟩ rfl src (zero_token_domain2 base token).1
  have same := Option.some.inj (decoded.symm.trans (transfer_one_decodes2 token src mint dst authority))
  subst op
  exact raw_positive_transfer_zero_stop2 src dst 1 different (by omega) _ _
    (zero_token_domain2 base token).2 effect

#print axioms token_byte_amount3
#print axioms small_transfer_effect3
#print axioms two_transfers_satisfier3
#print axioms equal_arguments_outcomes3
#print axioms old_refuted_new_holds3
#print axioms no_debit_violator3
#print axioms insufficient_violator3
end AspisRefine.BorrowFix3
end
