import AspisJoinSatisfier55

/-! Round 55, part 1f. The premise `cross` of `history54` (and of `history55`) against an account that the deposit and the withdrawal both name.

`cross` says that any key equality between a deposit account and a withdrawal account is one of the six shared pairs. Two natural executions violate it: a user withdraws to the
token account the deposit drew from (the deposit's account 4 is the withdrawal's account 13), or the depositor's wallet (the deposit's account 5) appears among the withdrawal's accounts.
This file shows that for the first one the two witnesses cannot be joined as they are built, so the premise is a real restriction of the execution, not an organisational one.

The deposit's post image of the source account is `TokenImage10 base token (Head14 mint b5) 0` where `b5` is the key bytes of the depositor's wallet (`KeyRoles14`: role 4 is the key of
account 5); the withdrawal witness's entry image of its destination account is `TokenImage10 base token (Head14 mint b13) 0` where `b13` is the key bytes of that account
(`PrefixImages21`, index 13). If the two accounts are the same account, `b13` is the key bytes of the deposit's account 4, and the two images are different data unless the wallet and the token
account have the same key (`source_destination_obstruction55`). The world agreement cannot then hold at that key, whatever the lamports are.
What would change it: a withdrawal witness whose destination image takes the head's owner field as a parameter instead of the account's own key bytes (a re-statement of `PrefixImages21` index 13
and of every module that unfolds it); that was not done in this round. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix55
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix54
attribute [local instance] Classical.propDecidable

theorem head_owner_ne55 (mint b5 b4 : Array U8 32#usize) (hne : b5 ≠ b4) :
    Head14 mint b5 ≠ Head14 mint b4 := by
  intro h
  apply hne
  have this := congrArg (fun x : Array U8 64#usize => x.val) h
  simp [Head14,Aeneas.Std.Array.make] at this
  exact Aeneas.Std.Array.ext _ _ this

theorem token_image_head_ne55 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey)
    (h1 h2 : Array U8 64#usize) (n : U8) (hne : h1 ≠ h2) :
    (TokenImage10 base token h1 n).copied_data ≠ (TokenImage10 base token h2 n).copied_data := by
  intro h
  apply hne
  have this := congrArg (fun v : alloc.vec.Vec U8 => v.deref.val) h
  simp [TokenImage10,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at this
  exact Aeneas.Std.Array.ext _ _ this

/-- The deposit's post image of its source account and the withdrawal's entry image of its destination account differ when the two are the same account. -/
theorem source_destination_obstruction55 (row : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (base : account_write.AccountCopyV1) (token wallet account : solana_pubkey.Pubkey) (mint b5 b4 : Array U8 32#usize)
    (h5 : solana_pubkey.Pubkey.to_bytes wallet = .ok b5) (h4 : solana_pubkey.Pubkey.to_bytes account = .ok b4)
    (distinct : wallet ≠ account) :
    (TokenImage10 base token (Head14 mint b5) 0#u8).copied_data ≠ (TokenImage10 base token (Head14 mint b4) 0#u8).copied_data := by
  apply token_image_head_ne55
  apply head_owner_ne55
  intro e
  subst e
  have w := row.1 _ _ h5
  have a := row.1 _ _ h4
  exact distinct (Result.ok_injective (w.symm.trans a))

#print axioms head_owner_ne55
#print axioms token_image_head_ne55
#print axioms source_destination_obstruction55
end AspisRefine.BorrowFix55
end
