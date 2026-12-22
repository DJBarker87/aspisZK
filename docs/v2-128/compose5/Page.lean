import compose5.Unique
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
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


theorem capacity : ROOT_PAGE_24_CAPACITY = .ok 128#usize := by
  unfold ROOT_PAGE_24_CAPACITY ROOT_PAGE_24_CAPACITY_LOG2
  change UScalar.shiftLeft 1#usize 7 = _
  unfold UScalar.shiftLeft
  rw [ite_eq_left (by rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> simp [*])]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (7 : Nat)).toNat = 128
  rw [BitVec.toNat_shiftLeft,UScalar.bv_toNat,UScalar.ofNatCore_val_eq]
  rw [Nat.mod_eq_of_lt (by rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> simp [*])]
  rfl

theorem loc1 : root_history_location_24 1#u64 = .ok ⟨0#u64,1#u16⟩ := by
  unfold root_history_location_24
  rw [capacity,bind_ok,show UScalar.cast .U64 128#usize = 128#u64 by apply UScalar.val_eq_imp; simp]
  simp only [lift,bind_ok,
    show (1#u64 / 128#u64 : Result U64) = .ok 0#u64 from by rfl,
    show (1#u64 % 128#u64 : Result U64) = .ok 1#u64 from by rfl,
    show UScalar.cast .U16 1#u64 = 1#u16 by apply UScalar.val_eq_imp; simp]
theorem loc2 : root_history_location_24 2#u64 = .ok ⟨0#u64,2#u16⟩ := by
  unfold root_history_location_24
  rw [capacity,bind_ok,show UScalar.cast .U64 128#usize = 128#u64 by apply UScalar.val_eq_imp; simp]
  simp only [lift,bind_ok,
    show (2#u64 / 128#u64 : Result U64) = .ok 0#u64 from by rfl,
    show (2#u64 % 128#u64 : Result U64) = .ok 2#u64 from by rfl,
    show UScalar.cast .U16 2#u64 = 2#u16 by apply UScalar.val_eq_imp; simp]

def pageSeeds := (Array.make 4#usize [aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED,
  (address 2).to_slice,(core.num.U64.to_le_bytes 0#u64).to_slice,bump 255#u8]).to_slice

structure Page : Prop where
  asRef : AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (a 2).key =
    .ok (address 2).to_slice
  addressOk : derived s h 3 pageSeeds
  bytes : validate_root_page_24_bytes (contents 3) (a 2).key 0#u64 1#u64 lane.tree.root =
    .ok (.Ok (pageHeader s))

theorem current {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (p : Page s h) (o : Operations s h) :
    validate_lane_current_page_24 (pk s program) (a 2) (a 3) lane true 255#u8 =
      .ok (.Ok (pageHeader s)) := by
  obtain ⟨_,_,br,dr⟩ := readBytes s h sdk.borrowCarried 3 o.page
  have derived3 := derivedKey s h sdk.pubkeyEq 3 _ p.addressOk
  unfold pageSeeds bump at derived3
  have ac : history.require_program_account (a 3) (pk s program) true = .ok (.Ok ()) :=
    programAccount s h sdk.pubkeyEq 3 rfl rfl
  unfold validate_lane_current_page_24 history.require_root_page_address_with_bump
  simp only [show lane.tree.next_leaf_index = 1#u64 from rfl,loc1,ac,bind_ok,try_branch_ok,
    show (a 3).is_signer = false from rfl,Bool.false_eq_true,↓reduceIte,lift,p.asRef,derived3,
    br,dr,Aeneas.Std.uncurry,p.bytes]

theorem checked : Usize.checked_add 11#usize 6#usize = some 17#usize := by
  unfold Usize.checked_add core.num.checked_add_UScalar
  rw [usize_add_eq_ok 11#usize 6#usize 17#usize rfl]; rfl

theorem layoutOk {rb} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (p : Page s h) (o : Operations s h) :
    plan_spend_layout_w24 (pk s program) (inputs s h) lane true true false 255#u8 0#u8 =
      .ok (.Ok (layout s)) := by
  have cap : PAIR_CAPACITY_24 = .ok 1048576#u64 := by unfold PAIR_CAPACITY_24 TREE_DEPTH_24; rfl
  have add (x y z : Usize) (e : x.val + y.val = z.val) : Usize.wrapping_add x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize _)]
  have six : spend_layout_custody_count_w24 true true false = .ok 6#usize := by
    unfold spend_layout_custody_count_w24
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,lift]
    apply congrArg Result.ok
    apply add
    simp [core.convert.num.FromUsizeBool.from]
  have count : require_exact_account_count (inputs s h) 19#usize = .ok (.Ok ()) := by
    unfold require_exact_account_count
    simp only [inputSize,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  unfold plan_spend_layout_w24
  simp only [cap,bind_ok,show lane.tree.next_leaf_index = 1#u64 from rfl,
    show ¬(1#u64 ≥ 1048576#u64) by decide,inputSize,show ¬ (19#usize ≤ 3#usize) by decide,
    ↓reduceIte,position s h 2 2#usize rfl,position s h 3 3#usize rfl,loc1,lift,
    show U64.wrapping_add 1#u64 1#u64 = 2#u64 from rfl,loc2,show 1#u64 ≠ 0#u64 by decide,
    current s h sdk p o,try_branch_ok,bne_self_eq_false,Bool.false_eq_true,
    add 4#usize 1#usize 5#usize rfl,
    add 4#usize 2#usize 6#usize rfl,
    add 4#usize 3#usize 7#usize rfl,
    add 4#usize 5#usize 9#usize rfl,
    add 4#usize 6#usize 10#usize rfl,
    add 4#usize 7#usize 11#usize rfl,
    add 17#usize 1#usize 18#usize rfl,
    add 18#usize 1#usize 19#usize rfl,
    six,
    checked,core.option.Option.ok_or,count,uniqueAccounts s h sdk.pubkeyEq]
  rfl
#print axioms layoutOk
end V2.Compose.Step3.Capture
