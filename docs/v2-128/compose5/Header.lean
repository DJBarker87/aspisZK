import compose5.Unused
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
open core.slice.index AspisV2Pool.aspis_statement.poseidon24

private theorem sameArray {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]



theorem pageSize : ROOT_PAGE_24_ACCOUNT_BYTES = .ok 5184#usize := by
  unfold ROOT_PAGE_24_ACCOUNT_BYTES ROOT_PAGE_24_HEADER_BYTES POSEIDON24_DIGEST_BYTES
  rw [capacity,bind_ok,V2.Refine.usize_mul_result 40#usize 128#usize 5120#usize rfl,
    bind_ok,usize_add_eq_ok 64#usize 5120#usize 5184#usize rfl]

def twoBytes := Array.make 2#usize [2#u8,0#u8]
theorem pageChecked (s : PoolPubkeyBytesRow) (eq : PoolPubkeyEqRow) :
    validate_root_page_24_bytes (contents 3) (keyAt s 2) 0#u64 1#u64 lane.tree.root =
      .ok (.Ok (pageHeader s)) := by
  have mg : core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice U8)
      data3.to_slice {«end» := 4#usize} = .ok ROOT_PAGE_24_MAGIC.to_slice := by
    apply range_first (rest := data3.val.drop 4)
    · rw [Array.val_to_slice,Array.property]
    rw [Array.val_to_slice,Array.val_to_slice]
    have top : data3.val.take 4 = ROOT_PAGE_24_MAGIC.val := by unfold ROOT_PAGE_24_MAGIC data3; rw [Array.from_val]; rfl
    rw [← top,List.take_append_drop]
  have idx (x : Slice U8) (i : Usize) (u : U8) (hit : x.val[i.val]? = some u) :
      x.index_usize i = .ok u := by
    unfold Slice.index_usize
    rw [show x[i]? = some u from hit]
  have v4 := idx data3.to_slice 4#usize 3#u8 (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have v5 := idx data3.to_slice 5#usize 7#u8 (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have v6 := idx data3.to_slice 6#usize 24#u8 (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have v7 := idx data3.to_slice 7#usize 0#u8 (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have seg (i j : Usize) (x : Slice U8) (a : i ≤ j) (b : j ≤ 5184#usize)
      (z : (data3.val.drop i.val).take (j.val-i.val) = x.val) :
      part data3.to_slice i j = .ok x := by
    have le : j.val ≤ data3.to_slice.length := by
      change j.val ≤ data3.to_slice.val.length
      rw [Array.val_to_slice,Array.property]; exact b
    unfold part core.slice.index.Slice.index SliceIndexRangeUsizeSlice SliceIndexRangeUsizeSlice.index
    simp only [le,a,true_and,↓reduceIte]
    apply congrArg Result.ok
    apply (Slice.eq_iff _ _).mpr
    rw [Slice.from_val,List.slice,Array.val_to_slice,z]
  have b8 := seg 8#usize 40#usize (address 2).to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have b40 := seg 40#usize 48#usize (Array.repeat 8#usize 0#u8).to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have b48 := seg 48#usize 56#usize (Array.repeat 8#usize 0#u8).to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have b56 := seg 56#usize 58#usize twoBytes.to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have b58 := seg 58#usize 64#usize (Array.repeat 6#usize 0#u8).to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have b104 := seg 104#usize 144#usize rootBytes.to_slice (by decide) (by decide) (by rw [Array.val_to_slice,data3,Array.from_val]; rfl)
  have end0 := unused
  unfold rest at end0
  unfold part at b8 b40 b48 b56 b58 b104
  have f (x : aspis_core.field.M31) :
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = .ok false := by
    change core.cmp.PartialEq.ne.default _ x x = _
    simp [core.cmp.PartialEq.ne.default,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,Bind.bind]
  have g := sameArray aspis_core.field.M31.Insts.CoreCmpPartialEqM31 f lane.tree.root
  have inc : U16.wrapping_add 1#u16 1#u16 = 2#u16 := by
    apply UScalar.val_eq_imp
    rw [U16.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 2#u16)
  have cast : core.convert.num.FromUsizeU16.from 2#u16 = 2#usize := by
    apply UScalar.val_eq_imp
    rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
  have slot : core.convert.num.FromUsizeU16.from 1#u16 = 1#usize := by
    apply UScalar.val_eq_imp
    rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
  have ident : AspisV2Pool.solana_pubkey.Pubkey.new_from_array (address 2) = .ok (keyAt s 2) := mk s _
  unfold validate_root_page_24_bytes PAGE_POOL_OFFSET PAGE_NUMBER_OFFSET PAGE_FIRST_SEQUENCE_OFFSET
    PAGE_FILLED_OFFSET PAGE_ROOTS_OFFSET ROOT_PAGE_24_HEADER_BYTES POSEIDON24_DIGEST_BYTES
    ROOT_PAGE_24_VERSION ROOT_PAGE_24_CAPACITY_LOG2 ROOT_PAGE_24_DIGEST_VER
  simp only [show contents 3 = data3.to_slice from rfl,sizeOfArray,pageSize,bind_ok,lift,
    bne_self_eq_false,Bool.false_eq_true,↓reduceIte,mg,allBytes,notDifferent,v4,v5,v6,v7,
    b58,b8,b40,b48,b56,b104,readCopy,readShared,core.result.Result.unwrap,ident,
    show core.num.U64.from_le_bytes (Array.repeat 8#usize 0#u8) = 0#u64 from rfl,
    show core.num.U16.from_le_bytes twoBytes = 2#u16 from rfl,capacity,
    show UScalar.cast .U64 128#usize = 128#u64 by apply UScalar.val_eq_imp; simp,
    show U64.checked_mul 0#u64 128#u64 = some 0#u64 from rfl,core.option.Option.ok_or,
    try_branch_ok,loc1,same eq,inc,cast,slot,show ¬ (2#usize > 128#usize) by decide,
    times 1#usize 40#usize 40#usize rfl,times 2#usize 40#usize 80#usize rfl,
    plus 64#usize 40#usize 104#usize rfl,plus 104#usize 40#usize 144#usize rfl,
    plus 64#usize 80#usize 144#usize rfl,readRoot,core.result.Result.map_err,g,end0,zeroTail,pageHeader]
#print axioms pageChecked
end V2.Compose.Step3.Capture
