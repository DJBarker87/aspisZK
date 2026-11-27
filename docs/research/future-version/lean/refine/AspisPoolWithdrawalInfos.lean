import AspisPoolDispatchPlan
import contracts.S2TrustedSdkBorrow_poolAccountInfoClone

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Successful CPI info construction preserves the shared AccountInfo values
and permutes [mint,vault,destination,authority,program] to
[vault,mint,destination,authority,program]. -/
theorem withdrawal_infos_order
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (accounts : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_withdrawal_transfer_account_infos_v1 accounts = .ok (.Ok infos,back)) :
    ∃ mint vaultAccount destination authority program,
      Slice.index_usize accounts 0#usize = .ok mint ∧
      Slice.index_usize accounts 1#usize = .ok vaultAccount ∧
      Slice.index_usize accounts 2#usize = .ok destination ∧
      Slice.index_usize accounts 3#usize = .ok authority ∧
      Slice.index_usize accounts 4#usize = .ok program ∧
      infos = Array.make 5#usize [vaultAccount,mint,destination,authority,program] := by
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at h
  obtain ⟨⟨res,bk⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨v',bv⟩,hcv,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone v v' bv hcv
    obtain ⟨m,hm,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨m',bm⟩,hcm,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone m m' bm hcm
    obtain ⟨d,hd,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨d',bd⟩,hcd,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone d d' bd hcd
    obtain ⟨a,ha,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨a',ba⟩,hca,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone a a' ba hca
    obtain ⟨t,ht,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨t',bt⟩,hct,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases clone t t' bt hct
    have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
    exact ⟨m,v,d,a,t,hm,hv,hd,ha,ht,he.symm⟩

#print axioms withdrawal_infos_order
end AspisRefine.Pool
