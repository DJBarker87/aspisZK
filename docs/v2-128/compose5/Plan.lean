import compose5.Mint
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


def feeAtEntry (k : V2.Funds10.Sample.Keys) :=
  V2.Compose.Step3.spl k k.payout 37000#u64 970000#u64 933000#u64 54000#u64 91000#u64

theorem legacy {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (o : Operations s h) (w : TokenCalls s h)
    (i : Slot) (hi : i = 13 ∨ i = 16)
    (rd : readable (a i)) (n : U32) (pos : n ≠ 0#u32) (db : U64)
    (dst : parse_legacy_token_account_v1 (contents i) =
      .ok (.Ok (parsed (pk s pk_mint) (pk s recipientOwner) db)))
    (plan : LegacyWithdrawalTransferPlanV1)
    (done : withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a i).key (a 14).key n
      970000#u64 db 6#u8 254#u8 = .ok (.Ok plan)) :
    plan_legacy_withdrawal_transfer_from_identity_v1 (pk s program) (a 0).key master.identity
      (legAccounts s h i).to_slice (a i).key n hints = .ok (.Ok plan) := by
  obtain ⟨_,_,mi,md⟩ := readBytes s h sdk.borrowCarried 11 w.mintRead
  obtain ⟨_,_,vi,vd⟩ := readBytes s h sdk.borrowCarried 12 w.vaultRead
  obtain ⟨_,_,di,dd⟩ := readBytes s h sdk.borrowCarried i rd
  have token : require_token_owned_account (a i) true = .ok (.Ok ()) := by
    rcases hi with rfl|rfl <;> exact tokenOwner s h sdk.pubkeyEq o _ _ rfl rfl rfl rfl
  have pv : parse_legacy_token_account_v1 (contents 12) =
      .ok (.Ok (parsed (pk s pk_mint) (a 14).key 970000#u64)) := parse_before_vault s
  have t : core.cmp.PartialEq.ne.trait_default AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      (a 15).key (pk s pk_token) = .ok false := same sdk.pubkeyEq _
  have m : core.cmp.PartialEq.ne.trait_default AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
      (a 11).key (pk s pk_mint) = .ok false := same sdk.pubkeyEq _
  unfold plan_legacy_withdrawal_transfer_from_identity_v1 legAccounts
  simp only [five_ok sdk.pubkeyEq (distinctLeg s h i hi),bind_ok,Aeneas.Std.uncurry,
    array_index_usize_eq (group (a 11) (a 12) (a i) (a 14) (a 15)) 0#usize (a 11) rfl,
    array_index_usize_eq (group (a 11) (a 12) (a i) (a 14) (a 15)) 1#usize (a 12) rfl,
    array_index_usize_eq (group (a 11) (a 12) (a i) (a 14) (a 15)) 2#usize (a i) rfl,
    array_index_usize_eq (group (a 11) (a 12) (a i) (a 14) (a 15)) 3#usize (a 14) rfl,
    array_index_usize_eq (group (a 11) (a 12) (a i) (a 14) (a 15)) 4#usize (a 15) rfl,
    pos,↓reduceIte,o.spl.token,view s,show master.identity.token_program = pk_token from rfl,
    equal32,Bool.false_eq_true,t,show (a 15).executable = true from rfl,
    show (a 15).is_signer = false from rfl,show (a 15).is_writable = false from rfl,
    show master.identity.asset_mint = pk_mint from rfl,mk s,m,
    tokenOwner s h sdk.pubkeyEq o 11 false rfl rfl rfl rfl,try_branch_ok,mi,md,mint,
    tokenOwner s h sdk.pubkeyEq o 12 true rfl rfl rfl rfl,token,w.empty,authKey s h sdk o w,
    same sdk.pubkeyEq,vi,vd,pv,di,dd,dst,vaultKey s h sdk.pubkeyEq o w,parsed,bne_self_eq_false,done]

theorem bothPlans {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (o : Operations s h) (w : TokenCalls s h) :
    plan_legacy_withdrawal_transfer_from_identity_v1 (pk s program) (a 0).key master.identity
      (legAccounts s h 13).to_slice (pk s pk_dest) 250#u32 hints = .ok (.Ok (firstPlan (keys s))) ∧
    plan_legacy_withdrawal_transfer_from_identity_v1 (pk s program) (a 0).key master.identity
      (legAccounts s h 16).to_slice (pk s pk_payout) 37#u32 hints = .ok (.Ok (feeAtEntry (keys s))) := by
  exact ⟨legacy s h sdk o w 13 (.inl rfl) w.recipientRead _ (by decide) _ (parse_before_dest s) _
    (plans o.recipient o.payout).1,
    legacy s h sdk o w 16 (.inr rfl) w.payoutRead _ (by decide) _ (parse_before_payout s) _
      (V2.Compose.Step3.checked o.payout 37#u32 37000#u64 970000#u64 933000#u64 54000#u64 91000#u64 rfl rfl rfl)⟩
#print axioms bothPlans
end V2.Compose.Step3.Capture
