import AspisGenesisPrepare28

/-! Round 28, items (d) and (f). Transfer plan and settlement over the
ten-account slice. The emitted `plan_deposit_transfer_v1` reads the whole slice
only through the exact-count check and the pairwise-unique scan, and otherwise
only the master and the token window [3,8); `settle_deposit_transfer_v1` reads
only the token window. Both are equated with the eight-account results of
round 14 on the eight-account view, so rounds 13/14 are reused, not copied. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix28
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Account separation of the ten supplied accounts, as in Antecedent26. -/
def Distinct28 (a : Nat → solana_account_info.AccountInfo) : Prop :=
  ∀ i j, i < 10 → j < 10 → (a i).key = (a j).key → i = j

theorem distinct28_iff (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (i j : Nat) (hi : i < 10) (hj : j < 10) : (a i).key = (a j).key ↔ i = j :=
  ⟨d i j hi hj,fun h => by rw [h]⟩

theorem distinct28_view8 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a) :
    Function.Injective (fun i : Fin 8 => (View8 a i).key) := by
  intro i j h
  apply Fin.ext
  exact d i.val j.val (by omega) (by omega) h

/-- The emitted pairwise-unique scan over the ten supplied keys (45 comparisons,
below the emitted maximum of 18 accounts), as `unique_eight14`. -/
theorem unique_ten28 (a : Nat → solana_account_info.AccountInfo) (d : Distinct28 a)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    processor.require_unique_accounts (Entry28 a) = .ok (.Ok ()) := by
  obtain ⟨zero,ctor,_⟩ := bytesRow.2 (Array.repeat 32#usize (0#u8))
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have iff := distinct28_iff a d
  have w0 : Usize.wrapping_add (0#usize) (1#usize) = 1#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w1 : Usize.wrapping_add (1#usize) (1#usize) = 2#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (3#usize) (1#usize) = 4#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w5 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w6 : Usize.wrapping_add (6#usize) (1#usize) = 7#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w7 : Usize.wrapping_add (7#usize) (1#usize) = 8#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w8 : Usize.wrapping_add (8#usize) (1#usize) = 9#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  have w9 : Usize.wrapping_add (9#usize) (1#usize) = 10#usize := AspisRefine.Pool.usize_add_eq _ _ _ (by decide)
  simp [processor.require_unique_accounts,processor.UNIQUE_ACCOUNTS_MAX,
    processor.account_key_or_zero,Entry28,Slice.len,Slice.index_usize,ctor]
  unfold processor.keys_repeat processor.keys_repeat_loop
  repeat (rw [loop]; simp [processor.keys_repeat_loop.body,eqRow,
    iff,lift,bind_tc_eq,Array.index_usize,Array.make_val,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9])

theorem plan_reduce28 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rent : solana_rent.Rent)
    (scan : processor.require_unique_accounts (Entry28 a) = .ok (.Ok ()))
    (scan8 : processor.require_unique_accounts (EntrySlice10 (View8 a)) = .ok (.Ok ())) :
    pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false rent =
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 (View8 a)) inputs 3#usize 8#usize false rent := by
  have count10 : pair_forest.require_exact_account_count (Entry28 a) 10#usize = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,Entry28,Slice.len]
  have count8 : pair_forest.require_exact_account_count (EntrySlice10 (View8 a)) 8#usize = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,EntrySlice10,Slice.len]
  have masterAt8 : Slice.index_usize (EntrySlice10 (View8 a)) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX =
      .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX,View8]
  unfold pair_forest.plan_deposit_transfer_v1
  simp only [Bool.false_eq_true,ite_false,count10,count8,scan,scan8,try_ok10,bind_ok,uncurry_apply_pair,lift,token_end10,
    token_suffix28,token_suffix10,entry28_master,masterAt8]

theorem settle_reduce28 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (runtime : R)
    (a : Nat → solana_account_info.AccountInfo) (plan : vault.LegacyDepositTransferPlanV1) :
    pair_forest.settle_deposit_transfer_v1 inst pool runtime (Entry28 a) 3#usize (.Spl plan) =
      pair_forest.settle_deposit_transfer_v1 inst pool runtime (EntrySlice10 (View8 a)) 3#usize (.Spl plan) := by
  unfold pair_forest.settle_deposit_transfer_v1
  simp only [lift,bind_ok,uncurry_apply_pair,token_end10,token_suffix28,token_suffix10]

#print axioms distinct28_view8
#print axioms unique_ten28
#print axioms plan_reduce28
#print axioms settle_reduce28
end AspisRefine.BorrowFix28
end
