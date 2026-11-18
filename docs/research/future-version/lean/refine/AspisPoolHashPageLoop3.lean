import AspisPoolHashBytes3

/-! The page's two retained roots, through one symbolic body rule. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2

 theorem usize_mul3 (a b c : Usize) (h : a.val*b.val = c.val) :
    Usize.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_mul_val_eq,h,Nat.mod_eq_of_lt]
  exact c.hSize

 theorem cast_two3 : core.convert.num.FromUsizeU16.from (2#u16) = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]

 theorem page_body3 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (data : Slice U8) (slot next product start stop : Usize)
    (bytes : Array U8 32#usize) (root : Digest12)
    (small : slot.val < 2)
    (hmul : Usize.wrapping_mul slot (32#usize) = product)
    (hstart : Usize.wrapping_add (64#usize) product = start)
    (hstop : Usize.wrapping_add start (32#usize) = stop)
    (hnext : Usize.wrapping_add slot (1#usize) = next)
    (read : rangeSlice2 data start stop = .ok (Array.to_slice bytes))
    (decode : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok root)) :
    history.validate_root_page_bytes_loop.body data (2#u16) slot true = .ok (.cont (next,true)) := by
  have hlt : slot < 2#usize := by scalar_tac
  unfold history.validate_root_page_bytes_loop.body history.PAGE_ROOTS_OFFSET
  simp only [cast_two3,hlt,ite_true,lift,bind_ok,hmul,hstart,hstop,read,
    shared_array_slice2,core.result.Result.unwrap,decode,row.2.1,hnext,Bool.false_eq_true,ite_false]

 theorem page_roots3 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (lane first second : Array U8 32#usize) (d1 d2 : Digest12)
    (decode1 : aspis_statement.atomic_statement.decode_digest_canonical first = .ok (.Ok d1))
    (decode2 : aspis_statement.atomic_statement.decode_digest_canonical second = .ok (.Ok d2)) :
    history.validate_root_page_bytes_loop (page3 lane first second) (2#u16) (0#usize) true = .ok true := by
  obtain ⟨_,_,_,_,_,r1,r2,_⟩ := page_parts3 lane first second
  have b0 := page_body3 row (page3 lane first second) (0#usize) (1#usize)
    (0#usize) (64#usize) (96#usize) first d1 (by scalar_tac)
    (usize_mul3 _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac)) r1 decode1
  have b1 := page_body3 row (page3 lane first second) (1#usize) (2#usize)
    (32#usize) (96#usize) (128#usize) second d2 (by scalar_tac)
    (usize_mul3 _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac)) r2 decode2
  unfold history.validate_root_page_bytes_loop
  rw [loop.eq_1]
  dsimp only
  rw [b0,bind_ok]
  dsimp only
  rw [loop.eq_1]
  dsimp only
  rw [b1,bind_ok]
  dsimp only
  rw [loop.eq_1]
  dsimp only
  simp only [history.validate_root_page_bytes_loop.body,cast_two3,
    show ¬(2#usize < 2#usize) from by scalar_tac,ite_false,lift,bind_ok]

#print axioms usize_mul3
#print axioms cast_two3
#print axioms page_body3
#print axioms page_roots3
end AspisRefine.PoolHash3
end
