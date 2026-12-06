import AspisWithdrawFeeToken28

/-! Round 8, task 1. The fee settlement stage on 19 accounts.

`settle_terminal_fee_v1` clones the five accounts [mint 11, vault 12, fee payout 16, authority 14,
token program 15] and runs the exact withdrawal-style settlement at relative start 0 on them.
`fee_settle28` identifies that slice with `Fee19 a`. `fee_settle_frame28` is
`fee_settlement_prefix_frame` (AspisFeeFold33) read on `Entry19 a`: the fee call leaves every
account before index 11 unchanged in the fold. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
attribute [local instance] Classical.propDecidable

theorem fee_settle28 {R : Type} (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : processor.PoolCpiRuntimeV1 R) (pool : solana_pubkey.Pubkey) (runtime runtimeOut : R)
    (a : Fin 19 → solana_account_info.AccountInfo) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_fee_v1 inst runtime (Entry19 a) (a 0) 11#usize true (.Spl p) =
      .ok (.Ok (),runtimeOut)) :
    pair_forest.settle_terminal_withdrawal_v1 inst runtime (Fee19 a) (a 0) 0#usize (some (.Spl p)) =
      .ok (.Ok (),runtimeOut) := by
  have b1 : core.convert.num.FromUsizeBool.from true = 1#usize := by rfl
  have w1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (11#usize) (4#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (11#usize) (2#usize) = 13#usize := usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (11#usize) (3#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have v13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have e11 : Slice.index_usize (Entry19 a) 11#usize = .ok (a 11) := by simp [Entry19,Slice.index_usize]
  have e12 : Slice.index_usize (Entry19 a) 12#usize = .ok (a 12) := by simp [Entry19,Slice.index_usize]
  have e14 : Slice.index_usize (Entry19 a) 14#usize = .ok (a 14) := by simp [Entry19,Slice.index_usize]
  have e15 : Slice.index_usize (Entry19 a) 15#usize = .ok (a 15) := by simp [Entry19,Slice.index_usize]
  have e16 : Slice.index_usize (Entry19 a) 16#usize = .ok (a 16) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.settle_terminal_fee_v1 pair_forest.terminal_fee_account_indices_v1 at h
  simp only [Aeneas.Std.lift, bind_ok, b1, w1, w4, w2, w3, v15, v13, v14] at h
  obtain ⟨i0,i1,i2,i3,i4⟩ := AspisRefine.State.MarkerFold33.FeeV3.idx5 (11#usize) (12#usize) (16#usize)
    (14#usize) (15#usize)
  rw [i0,i1,i2,i3,i4] at h
  simp only [bind_ok, e11, e12, e14, e15, e16] at h
  obtain ⟨⟨c1,d1⟩,hc1,h2⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨c3,d3⟩,hc3,h4⟩ := bind_ok_inv _ _ _ h2
  obtain ⟨⟨c5,d5⟩,hc5,h6⟩ := bind_ok_inv _ _ _ h4
  obtain ⟨⟨c7,d7⟩,hc7,h8⟩ := bind_ok_inv _ _ _ h6
  obtain ⟨⟨c9,d9⟩,hc9,h10⟩ := bind_ok_inv _ _ _ h8
  have q1 := clone _ _ _ hc1
  have q3 := clone _ _ _ hc3
  have q5 := clone _ _ _ hc5
  have q7 := clone _ _ _ hc7
  have q9 := clone _ _ _ hc9
  subst q1 q3 q5 q7 q9
  simp only [Fee19]
  exact h10

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The fee call writes only the vault and the fee payout token account: every account of the
tuple strictly before the token section (index < 11) reads back unchanged in the fold. -/
theorem fee_settle_frame28
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (plan raw : vault.LegacyWithdrawalTransferPlanV1)
    (unique : processor.require_unique_accounts (Entry19 a) = .ok (.Ok ()))
    (planned : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master
      inputs.request 11#usize inputs.hints true false rent = .ok (.Ok (.Spl raw)))
    (hins : plan.instruction = raw.instruction) (hvault : plan.vault = raw.vault)
    (hdest : plan.destination = raw.destination)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_fee_v1 (logged solana) (r,[]) (Entry19 a) (a 0) 11#usize
      true (.Spl plan) = .ok (.Ok (),(after,calls))) :
    ∀ j : Fin 19, j.val < 11 →
      fold u s v w before (calls.map Entry.pool) (a j).key = before (a j).key := by
  intro j hj
  have at_j : Slice.index_usize (Entry19 a) (Usize.ofNat j.val (by scalar_tac)) = .ok (a j) := by
    fin_cases j <;> simp [Entry19,Slice.index_usize,Usize.ofNat]
  exact AspisRefine.State.MarkerFold33.FeeV3.fee_settlement_prefix_frame eqRow metas clone execute
    boundary u s v w frame before r after pool (Entry19 a) inputs (a 0) (a 0) 11#usize true rent plan raw
    unique (by decide) planned hins hvault hdest calls h _ (a j) (by simpa using hj) at_j

#print axioms fee_settle28
#print axioms fee_settle_frame28
end AspisRefine.Fee28
end
