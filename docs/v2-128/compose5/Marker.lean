import compose5.Creation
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
open V2.Funds2.MarkerUniqueness24 V2.Compose.Step3.Linked.Withdrawal
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


theorem sliceEqual (x : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x x = .ok true := by
  unfold core.slice.cmp.PartialEqSlice.eq
  rw [ite_eq_left rfl]
  have go : ∀ xs : List U8, (List.zip xs xs).allM (fun p => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      Result.ok (decide (¬ b = true))) = Result.ok true := by
    intro xs
    induction xs with
    | nil => simp [Pure.pure]
    | cons y ys ih =>
      simp [List.allM_cons,Bind.bind] at ih ⊢
      exact ih
  exact go _

theorem blankMarker : history.page_bytes_are_zero (zeroData 48#usize) = .ok true := by
  have e : core.slice.Slice.is_empty (zeroData 48#usize) = .ok false := by
    unfold core.slice.Slice.is_empty
    simp [zeroData]
  have sub : Usize.wrapping_sub 48#usize 1#usize = 47#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_sub_val_eq]
    simp
    have h : 47 < Usize.size := by simpa using UScalar.hSize 47#usize
    rw [show 48 + (Usize.size - 1) = 47 + Usize.size by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]
  have first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (zeroData 48#usize) {«end» := 47#usize} = .ok (zeroData 47#usize) := rfl
  have last : rest (zeroData 48#usize) 1#usize = .ok (zeroData 47#usize) := rfl
  unfold rest at last
  unfold history.page_bytes_are_zero
  simp only [e,bind_ok,Bool.false_eq_true,↓reduceIte,
    show (zeroData 48#usize).index_usize 0#usize = .ok 0#u8 from rfl,
    show (zeroData 48#usize).len = 48#usize from sizeOfArray _,lift,sub,first,last,sliceEqual]

theorem emptyMarker {rb rent seed} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (c : Creation s h rent seed) :
    classify_marker_24 (pk s program) (a 4) = .ok (.Ok .CreateOrAllocateSystemOwned) := by
  have diff := different sdk.pubkeyEq sdk.hPoolNeSys.symm
  obtain ⟨_,r,i⟩ := sdk.pubkeyEq (keyAt s 6) (keyAt s 6)
  rw [i.mpr rfl] at r
  unfold classify_marker_24
  simp only [show (a 4).executable = false from rfl,show (a 4).is_signer = false from rfl,
    show (a 4).is_writable = true from rfl,show (a 4).owner = keyAt s 6 from rfl,diff,
    sdk.systemId,r,c.empty,bind_ok,Bool.false_eq_true,↓reduceIte]

theorem createdLen : (prepared s 4).copied_data.len = 48#usize := by
  apply UScalar.val_eq_imp
  rfl

theorem createdMarker (eq : PoolPubkeyEqRow) :
    classify_marker_copy_24 (pk s program) (a 4) (prepared s 4) =
      .ok (.Ok .PopulateProgramOwnedZeroed) := by
  obtain ⟨_,r,i⟩ := eq (pk s program) (pk s program)
  rw [i.mpr rfl] at r
  have data : (prepared s 4).copied_data.deref = zeroData 48#usize := deref _
  unfold classify_marker_copy_24
  simp only [show (a 4).executable = false from rfl,show (a 4).is_signer = false from rfl,
    show (a 4).is_writable = true from rfl,show (prepared s 4).copied_owner = pk s program from rfl,
    bind_ok,Bool.false_eq_true,↓reduceIte,r,nullifier_marker_24_bytes_eq_48,createdLen,bne_self_eq_false,
    data,blankMarker]

structure SeedData : Prop where
  decode : AspisV2Pool.aspis_statement.poseidon24.decode_digest24_canonical serialBytes = .ok (.Ok nf)
  packed : pool_v1_pair_forest_marker_seed_24 (a 0).key serialBytes = .ok markerSeed

theorem prepare {rb rent seed} (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (env : Environment s h) (c : Creation s h rent seed) (d : SeedData s h) :
    prepare_marker_account_24 rt () (pk s program) (a 0) pk_mint 254#u8 serialBytes (a 5)
      (a 4) (a 6) rent = .ok (.Ok (some 48#usize),()) := by
  have text : AspisV2Pool.nullifier.pool_v1_pair_forest_marker_seed_str_v1 markerSeed =
      .ok (.Ok seed) := by
    unfold AspisV2Pool.nullifier.pool_v1_pair_forest_marker_seed_str_v1
    simp only [lift,bind_ok,c.text,core.result.Result.map_err]
  have create := created s h sdk env c
  unfold seeds0 bump at create
  have diff : (a 4).key ≠ (a 0).key := (injective s).ne (by decide)
  have self : MarkerPrep24.Insts.CoreCmpPartialEqMarkerPrep24.eq .CreateOrAllocateSystemOwned
      .CreateOrAllocateSystemOwned = .ok true := by
    simp [MarkerPrep24.Insts.CoreCmpPartialEqMarkerPrep24.eq]
  have ne : core.cmp.PartialEq.ne.trait_default MarkerPrep24.Insts.CoreCmpPartialEqMarkerPrep24
      .PopulateProgramOwnedZeroed .PopulateProgramOwnedZeroed = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      MarkerPrep24.Insts.CoreCmpPartialEqMarkerPrep24.eq,Bind.bind]
  unfold prepare_marker_account_24 pool_v1_pair_forest_nullifier_marker_24_address
  simp only [d.decode,d.packed,text,c.key,bind_ok,core.result.Result.map_err,try_branch_ok,
    same sdk.pubkeyEq,Bool.false_eq_true,↓reduceIte,different sdk.pubkeyEq diff,
    emptyMarker s h sdk c,self,lift,nullifier_marker_24_bytes_eq_48,create,Aeneas.Std.uncurry,
    createdMarker s h sdk.pubkeyEq,ne,show (prepared s 4).copied_lamports = 1224960#u64 from rfl,
    c.exempt,createdLen]

#print axioms prepare
end V2.Compose.Step3.Capture
