import AspisDepositReceipts16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Caller-side numeric guards of AccountWriteBoundary at a physical site. -/
def WriteBounds16 (info : solana_account_info.AccountInfo) (start stop : Usize)
    (bytes : Slice U8) (before : PhysicalAccountState) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
    stop.val ≤ (before info.key).copied_data.deref.val.length

/-- The missing source-to-physical admission target. It asserts only the
three numeric write guards, not a vault frame or any LocalPhysical10 clause. -/
def WritePhysicalAdmission16 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (data : Slice U8) (root : Execution21) : Prop :=
  ∀ inputs header plan append, SourceSites10 pool a data inputs header plan append →
  ∀ b c w1 w2 w3 body signers ix,
    root = .call ix (EntrySlice10 a) [] b w3 true
      (Body10 plan.instruction (SettlementSlice10 a) signers b c w1 w2 w3 body) →
    WriteBounds16 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) c ∧
    WriteBounds16 (a 2) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 ∧
    WriteBounds16 (a 2) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2

theorem small_mod16 (n : Nat) (h : n < 2^32) : n % UScalar.size .Usize = n := by
  apply Nat.mod_eq_of_lt
  have lower : 2^32 ≤ UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.numBits, *]
  omega

theorem append_ends_positive16 (header : history.RootPageHeaderV1)
    (root : Array aspis_core.field.M31 8#usize) (append : history.RootPageAppendOneV1)
    (success : history.root_page_append_one_v1 header root = .ok append) :
    0 < append.root_end.val ∧ 0 < append.filled_end.val := by
  let f := core.convert.num.FromUsizeU16.from header.filled
  have fv : f.val = header.filled.val := by simp [f,core.convert.num.FromUsizeU16.from_val_eq]
  have fb : header.filled.val ≤ 65535 := by
    have bound := header.filled.hmax
    norm_num [U16.max,U16.numBits] at bound
    omega
  have mul : (Usize.wrapping_mul f (32#usize)).val = header.filled.val * 32 := by
    rw [Usize.wrapping_mul_val_eq,fv]
    simp only [UScalar.ofNatCore_val_eq]
    apply small_mod16; omega
  have start : (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))).val =
      64 + header.filled.val * 32 := by
    rw [Usize.wrapping_add_val_eq,mul]
    simp only [history.PAGE_ROOTS_OFFSET,UScalar.ofNatCore_val_eq]
    apply small_mod16; omega
  have stop : (Usize.wrapping_add
      (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))) (32#usize)).val =
      96 + header.filled.val * 32 := by
    rw [Usize.wrapping_add_val_eq,start]
    simp only [UScalar.ofNatCore_val_eq]
    rw [small_mod16 _ (by omega)]
    omega
  unfold history.root_page_append_one_v1 at success
  simp only [lift,bind_ok] at success
  obtain ⟨encoded,encoding,success⟩ := bind_ok_inv _ _ _ success
  have same := Result.ok_injective success
  subst append
  change 0 < (Usize.wrapping_add
    (Usize.wrapping_add history.PAGE_ROOTS_OFFSET (Usize.wrapping_mul f (32#usize))) (32#usize)).val ∧ 0 < (58#usize).val
  rw [stop]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem write_successes16 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header inputs.append.root = .ok append)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
    account_write.write_account_data_v1 (a 2) append.root_start append.root_end
      (Array.to_slice append.root_bytes) = .ok (.Ok ()) ∧
    account_write.write_account_data_v1 (a 2) append.filled_start append.filled_end
      (Array.to_slice append.filled_bytes) = .ok (.Ok ()) := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) 2#usize = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,appended,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12] at success
  accepted_steps success
  all_goals
    refine ⟨by assumption,?_⟩
    unfold pair_forest.write_root_page_v1 at success
    simp only [lift,bind_ok] at success
    accepted_steps success
    all_goals exact ⟨by assumption,success⟩

#print axioms small_mod16
#print axioms append_ends_positive16
#print axioms write_successes16
end AspisRefine.BorrowFix16
end
