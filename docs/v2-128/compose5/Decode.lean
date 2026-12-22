import compose5.Carrier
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
open AspisV2Pool.aspis_statement.poseidon24 V2.Funds5P.InitState

theorem times (x y z : Usize) (e : x.val*y.val=z.val) : Usize.wrapping_mul x y = z := by
  apply UScalar.val_eq_imp
  rw [Usize.wrapping_mul_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize z)]

theorem readWord {d : Array U8 40#usize} {v result : Array U32 10#usize} {i : Usize}
    (j : Usize) (out : Array U32 10#usize) (m : U32) (a b c f : U8)
    (lt : i.val < 10) (succ : i.val+1=j.val)
    (b0 : d.val[4*i.val]? = some a) (b1 : d.val[4*i.val+1]? = some b)
    (b2 : d.val[4*i.val+2]? = some c) (b3 : d.val[4*i.val+3]? = some f)
    (num : core.num.U32.from_le_bytes (Array.make 4#usize [a,b,c,f]) = m)
    (small : ¬ (m ≥ 2147483647#u32)) (effect : v.val.set i.val m = out.val)
    (tail : decode_digest24_canonical_loop d out j = .ok (.Ok result)) :
    decode_digest24_canonical_loop d v i = .ok (.Ok result) := by
  have sz : 40 < UScalar.size .Usize := UScalar.hSize 40#usize
  have mul : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
    rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  have add (r : Usize) (h : r.val ≤ 3) :
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) r).val = 4 * i.val + r.val := by
    rw [Usize.wrapping_add_val_eq,mul,Nat.mod_eq_of_lt (by omega)]
  have write : Array.update v i m = .ok out := by
    simp [Array.update, v.property, lt]
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_val,effect]
  have yes : i < POSEIDON24_DIGEST_ELEMS := by unfold POSEIDON24_DIGEST_ELEMS; exact lt
  have step : decode_digest24_canonical_loop.body d v i = .ok (.cont (out,j)) := by
    unfold decode_digest24_canonical_loop.body aspis_core.field.P
    simp only [yes,↓reduceIte,lift,bind_ok,
      array_index_usize_eq d (Usize.wrapping_mul 4#usize i) a (by rw [mul]; exact b0),
      array_index_usize_eq d (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) b
        (by rw [add _ (by decide)]; exact b1),
      array_index_usize_eq d (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) c
        (by rw [add _ (by decide)]; exact b2),
      array_index_usize_eq d (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) f
        (by rw [add _ (by decide)]; exact b3),
      num,small,write,plus i 1#usize j succ]
  unfold decode_digest24_canonical_loop
  rw [loop]
  simp only [step,bind_ok]
  exact tail

theorem readDone (d : Array U8 40#usize) (v : Array U32 10#usize) :
    decode_digest24_canonical_loop d v 10#usize = .ok (.Ok v) := by
  unfold decode_digest24_canonical_loop
  rw [loop]
  simp [decode_digest24_canonical_loop.body,POSEIDON24_DIGEST_ELEMS]

#print axioms readWord
end V2.Compose.Step3.Capture
