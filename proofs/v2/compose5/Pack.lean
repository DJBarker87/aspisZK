import compose5.Header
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
open AspisV2Pool.nullifier V2.Funds5P.InitState
local notation "load7" => pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0
local notation "emit8" => pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1
local notation "pack4" => pack_pool_v1_pair_forest_marker_seed_v1_loop0

theorem loadStep {d : B32} {c i : Usize} {w result : U64} (j : Usize) (b : U8) (next : U64)
    (lt : i.val < 7) (bound : c.val < 4) (succ : i.val+1=j.val)
    (e : d.val[7*c.val+i.val]? = some b)
    (v : U64.wrapping_shl w 8#u32 ||| core.convert.num.FromU64U8.from b = next)
    (tail : load7 d c next j = .ok result) : load7 d c w i = .ok result := by
  have sz : 32 < UScalar.size .Usize := UScalar.hSize 32#usize
  have idx : (Usize.wrapping_add (Usize.wrapping_mul 7#usize c) i).val = 7*c.val+i.val := by
    rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (show 7*c.val < UScalar.size .Usize by omega),Nat.mod_eq_of_lt (by omega)]
  have yes : i < 7#usize := lt
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0 at tail ⊢
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0.body,lift,bind_ok] at tail
  rw [loop]
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0.body,yes,↓reduceIte,bind_ok,lift,
    array_index_usize_eq d (Usize.wrapping_add (Usize.wrapping_mul 7#usize c) i) b
      (by rw [idx]; exact e),v,plus i 1#usize j succ]
  exact tail

theorem emitStep {s result : B32} {c i : Usize} {w : U64}
    (j k r : Usize) (n : U32) (b : U8) (out : B32)
    (lt : i.val < 8) (bound : c.val < 4) (succ : i.val+1=j.val)
    (rev : 7=k.val+i.val) (shift : 7*k.val=r.val) (cast : UScalar.cast .U32 r = n)
    (digit : UScalar.cast .U8 (U64.wrapping_shr w n &&& 127#u64) = b)
    (effect : s.val.set (8*c.val+i.val) b = out.val)
    (tail : emit8 out c w j = .ok result) : emit8 s c w i = .ok result := by
  have sz : 32 < UScalar.size .Usize := UScalar.hSize 32#usize
  have idx : (Usize.wrapping_add (Usize.wrapping_mul 8#usize c) i).val = 8*c.val+i.val := by
    rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (show 8*c.val < UScalar.size .Usize by omega),Nat.mod_eq_of_lt (by omega)]
  have yes : i < 8#usize := lt
  have set : Array.update s (Usize.wrapping_add (Usize.wrapping_mul 8#usize c) i) b = .ok out := by
    have h : 8*c.val+i.val < (32#usize).val := by change 8*c.val+i.val < 32; omega
    simp [Array.update,idx,s.property,show 8*c.val+i.val < 32 from h]
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_val,effect]
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1 at tail ⊢
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1.body,lift,bind_ok] at tail
  rw [loop]
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1.body,yes,↓reduceIte,bind_ok,lift,
    sub 7#usize i k rev,times 7#usize k r shift,cast,digit,set,plus i 1#usize j succ]
  exact tail

theorem blockStep {d s result : B32} {c : Usize} (j : Usize) (w : U64) (out : B32)
    (lt : c.val < 4) (succ : c.val+1=j.val)
    (read : load7 d c 0#u64 0#usize = .ok w)
    (write : emit8 s c w 0#usize = .ok out)
    (tail : pack4 d out j = .ok result) : pack4 d s c = .ok result := by
  have yes : c < 4#usize := lt
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0 at tail ⊢
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0.body,lift,bind_ok] at tail
  rw [loop]
  simp only [pack_pool_v1_pair_forest_marker_seed_v1_loop0.body,yes,↓reduceIte,bind_ok,lift,read,write,
    plus c 1#usize j succ]
  exact tail

theorem endLoad (d c w) : load7 d c w 7#usize = .ok w := by
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0
  rw [loop]
  simp [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop0.body]
theorem endEmit (s c w) : emit8 s c w 8#usize = .ok s := by
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1
  rw [loop]
  simp [pack_pool_v1_pair_forest_marker_seed_v1_loop0_loop1.body]
theorem endPack (d s) : pack4 d s 4#usize = .ok s := by
  unfold pack_pool_v1_pair_forest_marker_seed_v1_loop0
  rw [loop]
  simp [pack_pool_v1_pair_forest_marker_seed_v1_loop0.body]
#print axioms blockStep
end V2.Compose.Step3.Capture
