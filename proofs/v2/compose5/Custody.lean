import compose5.Plan
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open vault V2.Funds5P.InitState
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


theorem custody {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (e : Environment s h) (w : TokenCalls s h) (rent : solana_rent.Rent) :
    plan_custody_transfers_w24 (pk s program) (inputs s h) (a 0) master terminal 11#usize
      ⟨254#u8,253#u8⟩ false rent = .ok (.Ok ((withdrawal (keys s)).withdrawal,(withdrawal (keys s)).fee)) := by
  have add (x y z : Usize) (p : x.val+y.val=z.val) :
      Usize.wrapping_add x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,p,Nat.mod_eq_of_lt (UScalar.hSize _)]
  obtain ⟨first,fee⟩ := bothPlans s h sdk e.ops w
  unfold hints at first fee
  have part1 := (parts s h e.ops.spl.copies).1
  unfold five at part1
  have program1 : Slice.index_usize (legAccounts s h 13).to_slice 4#usize = .ok (a 15) := rfl
  have token := programToken s h sdk.pubkeyEq e
  have indices : fee_account_indices_w24 11#usize true =
      .ok (Array.make 5#usize [11#usize,12#usize,16#usize,14#usize,15#usize]) := by
    unfold fee_account_indices_w24
    simp only [lift,bind_ok,show core.convert.num.FromUsizeBool.from true = 1#usize from rfl,
      add 11#usize 1#usize 12#usize rfl,
      add 11#usize 4#usize 15#usize rfl,
      add 15#usize 1#usize 16#usize rfl,
      add 11#usize 2#usize 13#usize rfl,
      add 11#usize 3#usize 14#usize rfl,
      add 13#usize 1#usize 14#usize rfl,
      add 14#usize 1#usize 15#usize rfl]
  unfold plan_custody_transfers_w24
  simp only [is_withdrawal_24,show terminal.payment = .Withdrawal payment from rfl,PaymentPublic24.fee_amount,
    PaymentPublic24.fee_payout_token_account,show payment.destination_token_account = pk_dest from rfl,
    show payment.fee_payout_token_account = pk_payout from rfl,show payment.amount = 250#u32 from rfl,
    show payment.fee_amount = 37#u32 from rfl,bind_ok,Bool.false_eq_true,↓reduceIte,
    lift,part1,program1,token,try_branch_ok,mk s,first,show 37#u32 > 0#u32 by decide,indices]
  nextCall (array_index_usize_eq _ 0#usize 11#usize rfl)
  nextCall (position s h 11 _ rfl)
  nextCall (e.ops.spl.copies 11 (by decide) (by decide)).choose_spec
  nextCall (array_index_usize_eq _ 1#usize 12#usize rfl)
  nextCall (position s h 12 _ rfl)
  nextCall (e.ops.spl.copies 12 (by decide) (by decide)).choose_spec
  nextCall (array_index_usize_eq _ 2#usize 16#usize rfl)
  nextCall (position s h 16 _ rfl)
  nextCall (e.ops.spl.copies 16 (by decide) (by decide)).choose_spec
  nextCall (array_index_usize_eq _ 3#usize 14#usize rfl)
  nextCall (position s h 14 _ rfl)
  nextCall (e.ops.spl.copies 14 (by decide) (by decide)).choose_spec
  nextCall (array_index_usize_eq _ 4#usize 15#usize rfl)
  nextCall (position s h 15 _ rfl)
  nextCall (e.ops.spl.copies 15 (by decide) (by decide)).choose_spec
  nextCall (array_index_usize_eq _ 4#usize (a 15) rfl)
  nextCall token
  nextCall (try_branch_ok _)
  nextCall fee
  nextCall (try_branch_ok _)
  have debit : U64.checked_sub (firstPlan (keys s)).vault_after (feeAtEntry (keys s)).amount =
      some 683000#u64 := by
    change U64.checked_sub 720000#u64 37000#u64 = _
    rfl
  simp only [debit,bind_ok,core.option.Option.ok_or,try_branch_ok]
  rfl
#print axioms custody
end V2.Compose.Step3.Capture
