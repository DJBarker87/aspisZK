import AspisVaultWriteLoads6

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ProofLayout

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

private theorem wrappingSmall (a b : Usize) (bound : a.val + b.val ≤ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have size : 32 < Usize.size := by scalar_tac
  exact Nat.mod_eq_of_lt (by simpa using (show a.val + b.val < Usize.size by omega))

private theorem custody_le (withdrawal hasFee native : Bool) (custody : Usize)
    (read : pair_forest.spend_layout_custody_count_v1 withdrawal hasFee native = .ok custody) :
    custody.val ≤ 6 := by
  cases withdrawal <;> cases hasFee <;> cases native <;>
    simp only [pair_forest.spend_layout_custody_count_v1, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
      show core.convert.num.FromUsizeBool.from true = 1#usize from rfl,
      show core.convert.num.FromUsizeBool.from false = 0#usize from rfl] at read <;>
    have eq := Result.ok_injective read <;> subst custody <;>
    first | decide | (rw [wrappingSmall] <;> decide)

private theorem count_value (accounts : Slice solana_account_info.AccountInfo) (n : Usize) (ret : Unit)
    (count : pair_forest.require_exact_account_count accounts n = .ok (.Ok ret)) :
    accounts.val.length = n.val := by
  by_cases same : accounts.len = n
  · exact congrArg UScalar.val same
  · have different : (accounts.len != n) = true := bne_iff_ne.mpr same
    unfold pair_forest.require_exact_account_count at count
    simp only [different, ite_true] at count
    split at count <;> cases Result.ok_injective count

private theorem proof_bound_from_count
    (accounts : Slice solana_account_info.AccountInfo) (withdrawal hasFee native : Bool)
    (marker custody last : Usize) (returned : Unit)
    (small : marker.val ≤ 5)
    (custodyRead : pair_forest.spend_layout_custody_count_v1 withdrawal hasFee native = .ok custody)
    (checked : Usize.checked_add (Usize.wrapping_add marker 7#usize) custody = some last)
    (count : pair_forest.require_exact_account_count accounts
      ((last.wrapping_add (core.convert.num.FromUsizeBool.from (core.option.Option.is_some (some last)))).wrapping_add
        1#usize) = .ok (.Ok returned)) :
    (Usize.wrapping_add marker 6#usize).val < accounts.val.length := by
  have hCustody := custody_le withdrawal hasFee native custody custodyRead
  have endVal := Usize.checked_add_bv_spec (Usize.wrapping_add marker 7#usize) custody
  rw [checked] at endVal
  have sum : last.val = (Usize.wrapping_add marker 7#usize).val + custody.val := by
    simpa using endVal.2.1
  have tokenBound : marker.val + (7#usize).val ≤ 32 := by
    change marker.val + 7 ≤ 32
    omega
  rw [wrappingSmall marker 7#usize tokenBound] at sum
  change last.val = marker.val + 7 + custody.val at sum
  have size := count_value accounts _ returned count
  change accounts.val.length = ((last.wrapping_add 1#usize).wrapping_add 1#usize).val at size
  have first : last.val + (1#usize).val ≤ 32 := by
    change last.val + 1 ≤ 32
    omega
  have second : (last.wrapping_add 1#usize).val + (1#usize).val ≤ 32 := by
    rw [wrappingSmall last 1#usize first]
    change last.val + 1 + 1 ≤ 32
    omega
  rw [wrappingSmall _ _ second, wrappingSmall _ _ first] at size
  have proofBound : marker.val + (6#usize).val ≤ 32 := by
    change marker.val + 6 ≤ 32
    omega
  rw [wrappingSmall _ _ proofBound]
  change accounts.val.length = last.val + 1 + 1 at size
  change marker.val + 6 < accounts.val.length
  omega

theorem spend_layout_proof_index
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (withdrawal hasFee native : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane
      withdrawal hasFee native hints = .ok (.Ok layout)) :
    layout.proof_index.val < accounts.val.length := by
  unfold pair_forest.plan_pair_forest_spend_layout_v1 at success
  simp only [lift, bind_ok] at success
  layout_steps success
  all_goals
    repeat' restore_continue6
    have exactLayout := core.result.Result.Ok.inj (Result.ok_injective success)
    cases exactLayout
  all_goals
    apply proof_bound_from_count accounts withdrawal hasFee native
    · decide
    · assumption
    · assumption
    · assumption

theorem spend_layout_proof_read
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : PoolV1PairForestLaneStateV1) (withdrawal hasFee native : Bool)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane
      withdrawal hasFee native hints = .ok (.Ok layout)) :
    ∃ account, Slice.index_usize accounts layout.proof_index = .ok account ∧
      accounts.val[layout.proof_index.val]? = some account := by
  have bound := spend_layout_proof_index program accounts lane withdrawal hasFee native hints layout success
  have found : accounts.val[layout.proof_index.val]? =
      some (accounts.val[layout.proof_index.val]'bound) := List.getElem?_eq_getElem bound
  refine ⟨_, ?_, found⟩
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, found]

#print axioms spend_layout_proof_index
#print axioms spend_layout_proof_read
end AspisE2E.PortH.G1.ProofLayout
