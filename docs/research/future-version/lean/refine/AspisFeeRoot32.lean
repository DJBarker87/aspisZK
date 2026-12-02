import AspisFeeWorld32
import AspisWithdrawTokenFrame21
import AspisDepositSatisfier10

/-! Round 10, step 4 (part). One Token child of the fee withdrawal's root, generically.

The withdrawal transfer (vault 12 to destination 13, balances 2 to 1 and 0 to 1) and the fee
transfer (vault 12 to payout 16, balances 1 to 0 and 0 to 1) are both one-unit TransferChecked calls
from the vault. `transfer_obs32` is `transfer_one_observations10` for any pair of balances (n+1, m)
to (n, m+1) below 2^64. `child32` assembles, for one such child call of the root, the four site
clauses of `AtSuccessfulSites19`: the unpassed frame, the signed copy-two observation, the amount
effect and (new in round 8) `domainKeptAt30`. The call's post state is the pre state with the two
copied accounts replaced by the SDK's returned copies, whose data are non-native token images. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.BorrowFix10 AspisRefine.BorrowFix18
open AspisRefine.Fee27 AspisRefine.Fee28 AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable

/-- The state after a Token call that replaced the source and destination copies. -/
def Post32 (srcKey dstKey : solana_pubkey.Pubkey) (before : PhysicalAccountState)
    (v d : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if key = srcKey then v else if key = dstKey then d else before key

theorem transfer_obs32 (token src dst : solana_pubkey.Pubkey) (different : src ≠ dst)
    (b c : PhysicalAccountState) (n m : Nat) (bn : n + 1 < 2^64) (bm : m + 1 < 2^64)
    (beforeSource : vaultAmount1 (b src) = some (n+1)) (beforeDest : vaultAmount1 (b dst) = some m)
    (afterSource : vaultAmount1 (c src) = some n) (afterDest : vaultAmount1 (c dst) = some (m+1))
    (frame : ∀ key, key ≠ src → key ≠ dst → c key = b key) :
    ∀ key, NonNative3 token (b key) → RawEffect3 (.transfer src dst 1) key (b key) (c key) := by
  intro key domain
  by_cases hs : key = src
  · subst key
    refine ⟨n+1,beforeSource,bn,n,afterSource,by omega,?_,?_⟩
    · simp [movement3,different,Ne.symm different]
    · simp [movement3,different,Ne.symm different]
  · by_cases hd : key = dst
    · subst key
      refine ⟨m,beforeDest,by omega,m+1,afterDest,bm,?_,?_⟩
      · simp [movement3,different,Ne.symm different]
      · simp [movement3,different,Ne.symm different]
    · rw [frame key hs hd]
      exact unchanged_transfer10 token src dst key 1 different hs hd (b key) domain

theorem child32 (token : solana_pubkey.Pubkey) (S : Slice solana_account_info.AccountInfo)
    (src dst : solana_account_info.AccountInfo)
    (hs0 : Slice.index_usize S 0#usize = .ok src) (hs2 : Slice.index_usize S 2#usize = .ok dst)
    (mintK authK : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (hix : ix = AspisRefine.BorrowFix2.transferOne2 token src.key mintK dst.key authK)
    (different : src.key ≠ dst.key) (signers : List solana_pubkey.Pubkey)
    (before : PhysicalAccountState) (v d : account_write.AccountCopyV1)
    (seeds : Slice (Slice (Slice U8)))
    (sdk : account_write.invoke_signed_copy_two_v1 ix S seeds 0#usize 2#usize = .ok (.Ok (v,d)))
    (n m : Nat) (bn : n + 1 < 2^64) (bm : m + 1 < 2^64)
    (preS : vaultAmount1 (before src.key) = some (n+1)) (preD : vaultAmount1 (before dst.key) = some m)
    (postS : vaultAmount1 v = some n) (postD : vaultAmount1 d = some (m+1))
    (vDomain : NonNative3 token v) (dDomain : NonNative3 token d) :
    let after := Post32 src.key dst.key before v d
    let child := Execution21.call ix S signers before after true (.atom before after)
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 ix S child ∧
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
      (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
      [child] 0 ix S seeds 0#usize 2#usize child ∧
    AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 ix S child ∧
    AspisContracts.SPL_LEGACY_EXEC21.domainKeptAt30 token [child] 0 ix S child := by
  dsimp only
  have differentD : dst.key ≠ src.key := Ne.symm different
  have postSrc : Post32 src.key dst.key before v d src.key = v := by simp [Post32]
  have postDst : Post32 src.key dst.key before v d dst.key = d := by simp [Post32,differentD]
  refine ⟨?_,?_,?_,?_⟩
  · intro reached key unpassed
    have vaultMeta : (⟨src.key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈ ix.accounts.val := by
      rw [hix]
      simp [AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
        alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
    have destinationMeta : (⟨dst.key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈ ix.accounts.val := by
      rw [hix]
      simp [AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
        alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
    have differentV : key ≠ src.key := Ne.symm (unpassed _ vaultMeta)
    have differentDst : key ≠ dst.key := Ne.symm (unpassed _ destinationMeta)
    change Post32 src.key dst.key before v d key = before key
    simp only [Post32,if_neg differentV,if_neg differentDst]
  · intro reached v' d' a' b' observed srcAt dstAt
    have copies := core.result.Result.Ok.inj (Result.ok_injective (sdk.symm.trans observed))
    have vEq : v = v' := congrArg Prod.fst copies
    have dEq : d = d' := congrArg Prod.snd copies
    subst v'; subst d'
    have srcEq : a' = src := (Result.ok_injective (srcAt.symm.trans hs0))
    have dstEq : b' = dst := (Result.ok_injective (dstAt.symm.trans hs2))
    subst a'; subst b'
    change v.copied_data.deref = (Post32 src.key dst.key before v d src.key).copied_data.deref ∧
      d.copied_data.deref = (Post32 src.key dst.key before v d dst.key).copied_data.deref
    rw [postSrc,postDst]
    exact ⟨rfl,rfl⟩
  · intro reached _ key domain
    have transfer : instructionOp3 (ix,[]) = some (.transfer src.key dst.key 1) := by
      rw [hix]
      exact AspisRefine.BorrowFix2.transfer_one_decodes2 token src.key mintK dst.key authK
    refine ⟨_,transfer,?_⟩
    apply transfer_obs32 token src.key dst.key different before _ n m bn bm preS preD
    · change vaultAmount1 (Post32 src.key dst.key before v d src.key) = some n
      rw [postSrc]; exact postS
    · change vaultAmount1 (Post32 src.key dst.key before v d dst.key) = some (m+1)
      rw [postDst]; exact postD
    · intro k kv kd
      change Post32 src.key dst.key before v d k = before k
      simp [Post32,kv,kd]
    · exact domain
  · intro reached _ srcK dstK amount _ key domain
    change NonNative3 token (Post32 src.key dst.key before v d key)
    by_cases hs : key = src.key
    · rw [hs,postSrc]; exact vDomain
    · by_cases hd : key = dst.key
      · rw [hd,postDst]; exact dDomain
      · simp only [Post32,if_neg hs,if_neg hd]; exact domain

#print axioms transfer_obs32
#print axioms child32
end AspisRefine.Fee32
end
