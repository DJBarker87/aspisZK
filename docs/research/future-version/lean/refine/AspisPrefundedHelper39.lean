import AspisRolloverHelper31

/-! Round 39. Two facts about the emitted helper `create_or_allocate_pda_copy_v1` that hold
for every run, from the emitted definition of `fresh_account_creation_amounts_v1`.

* `amounts_lamports39`: when `fresh_account_creation_amounts_v1` succeeds with the pair
  `(req, accl)`, its second component is the value the emitted `AccountInfo.lamports` returns
  on the account (Funs.lean, the final branch of `processor.fresh_account_creation_amounts_v1`).
* `helperInstrs_len39`: if every successful amounts pair has a nonzero second component, the
  instruction list of `HelperInstrs31` has at least two elements (the second and third
  disjuncts of `HelperInstrs31` build three, resp. two, System instructions; only the first
  builds one). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
attribute [local instance] Classical.propDecidable

theorem amounts_lamports39 {payer account sysacct : solana_account_info.AccountInfo}
    {po : solana_pubkey.Pubkey} {exact : Usize} {rent : solana_rent.Rent} {req accl : U64}
    (h : processor.fresh_account_creation_amounts_v1 payer po account sysacct exact rent =
      .ok (.Ok (req,accl))) :
    solana_account_info.AccountInfo.impl.lamports account = .ok accl := by
  unfold processor.fresh_account_creation_amounts_v1 at h
  obtain ⟨r,hr,h1⟩ := bind_ok_inv _ _ _ h
  obtain ⟨cf,hcf,h2⟩ := bind_ok_inv _ _ _ h1
  rcases cf_inv31 _ hcf with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · dsimp only at h2
    obtain ⟨p,hp,h3⟩ := bind_ok_inv _ _ _ h2
    obtain ⟨b,hb,h4⟩ := bind_ok_inv _ _ _ h3
    rcases ite_ok_inv31 h4 with ⟨c,h5⟩ | ⟨c,h5⟩
    · obtain ⟨pe,hpe,h6⟩ := bind_ok_inv _ _ _ h5
      have h7 := Result.ok_injective h6
      cases h7
    · obtain ⟨b1,hb1,h6⟩ := bind_ok_inv _ _ _ h5
      rcases ite_ok_inv31 h6 with ⟨c1,h7⟩ | ⟨c1,h7⟩
      · obtain ⟨i,hi,h8⟩ := bind_ok_inv _ _ _ h7
        obtain ⟨i1,hi1,h9⟩ := bind_ok_inv _ _ _ h8
        obtain ⟨i2,hi2,h10⟩ := bind_ok_inv _ _ _ h9
        have h11 := core.result.Result.Ok.inj (Result.ok_injective h10)
        obtain ⟨-,h12⟩ := Prod.mk.inj h11
        rw [← h12]
        exact hi2
      · obtain ⟨pe,hpe,h8⟩ := bind_ok_inv _ _ _ h7
        have h9 := Result.ok_injective h8
        cases h9
  · dsimp only at h2
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h2

theorem helperInstrs_len39 {payer account sysacct : solana_account_info.AccountInfo} {exact : Usize}
    {owner : solana_pubkey.Pubkey} {is : List solana_instruction.Instruction}
    (hi : HelperInstrs31 payer account sysacct exact owner is)
    (nonzero : ∀ (rentVal : solana_rent.Rent) (req accl : U64),
      processor.fresh_account_creation_amounts_v1 payer payer.owner account sysacct exact rentVal =
        .ok (.Ok (req,accl)) → accl ≠ 0#u64) :
    2 ≤ is.length := by
  obtain ⟨rentVal,req,accl,-,hamt,cases⟩ := hi
  have nz := nonzero rentVal req accl hamt
  rcases cases with ⟨z,-⟩ | ⟨-,-,i1,i2,i3,-,-,-,rfl⟩ | ⟨-,-,i2,i3,-,-,rfl⟩
  · exact absurd z nz
  · simp
  · simp

#print axioms amounts_lamports39
#print axioms helperInstrs_len39
end AspisRefine.BorrowFix31
end
