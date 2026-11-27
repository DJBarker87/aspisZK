import AspisRolloverPageBytes30
import AspisPoolHashPageDecode3

/-! Round 30. The emitted `validate_root_page_bytes` and `read_retained_root`
on the full current page (256 filled roots): the 256-iteration root loop
through `loop_trace3` and one symbolic body rule, the header checks as in
POOL-HASH round 3, and the retained root at sequence 255. No root, digest or
page byte is evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool
open AspisRefine.PoolHash27

theorem u30_bound (n : Nat) : min n 8256 ≤ UScalar.cMax .Usize := by
  have size := (8256#usize).hrBounds
  have := Nat.min_le_right n 8256
  scalar_tac

def u30 (n : Nat) : Usize := Usize.ofNat (min n 8256) (u30_bound n)

theorem u30_val (n : Nat) (h : n ≤ 8256) : (u30 n).val = n := by
  simp only [u30,UScalar.ofNatCore_val_eq]
  omega

theorem cast256_30 : core.convert.num.FromUsizeU16.from (256#u16) = 256#usize := by
  apply UScalar.eq_of_val_eq
  simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]

theorem cast255_30 : core.convert.num.FromUsizeU16.from (255#u16) = 255#usize := by
  apply UScalar.eq_of_val_eq
  simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]

theorem image_val30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) :
    (PageImage30 laneBytes roots full).val = PageHeader30 laneBytes ++ RootBytes30 roots := by
  simp [PageImage30,Array.make]

theorem root_slice30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) (i : Nat) (h : i < 256) :
    rangeSlice2 (page30 laneBytes roots full) (u30 (64 + 32*i)) (u30 (96 + 32*i)) =
      .ok (Array.to_slice (roots[i]'(by omega))) := by
  have a := u30_val (64 + 32*i) (by omega)
  have b := u30_val (96 + 32*i) (by omega)
  have block := rootBytes_block30 roots i (by omega)
  have hl := pageHeader_length30 laneBytes
  have bl := rootBytes_length30 roots
  have len := page_len30 laneBytes roots full
  have blen : (roots[i]'(by omega)).val.length = 32 := by simp
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,a,b,Slice.length]
  have c1 : u30 (64 + 32*i) ≤ u30 (96 + 32*i) := by rw [UScalar.le_equiv,a,b]; omega
  have c2 : 96 + 32*i ≤ (page30 laneBytes roots full).val.length := by rw [len]; omega
  simp only [c1,c2,and_self,ite_true]
  congr 1
  apply Slice.ext
  simp only [Slice.from_val,List.slice,Array.to_slice,image_val30]
  have : 96 + 32*i - (64 + 32*i) = 32 := by omega
  rw [this,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
  rw [hl]
  simpa [show 64 + 32*i - 64 = 32*i by omega] using block

theorem page_body30 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (data : Slice U8) (slot next product start stop : Usize)
    (bytes : Array U8 32#usize) (root : Digest12)
    (small : slot.val < 256)
    (hmul : Usize.wrapping_mul slot (32#usize) = product)
    (hstart : Usize.wrapping_add (64#usize) product = start)
    (hstop : Usize.wrapping_add start (32#usize) = stop)
    (hnext : Usize.wrapping_add slot (1#usize) = next)
    (read : rangeSlice2 data start stop = .ok (Array.to_slice bytes))
    (decode : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok root)) :
    history.validate_root_page_bytes_loop.body data (256#u16) slot true = .ok (.cont (next,true)) := by
  have hlt : slot < 256#usize := by scalar_tac
  unfold history.validate_root_page_bytes_loop.body history.PAGE_ROOTS_OFFSET
  simp only [cast256_30,hlt,ite_true,lift,bind_ok,hmul,hstart,hstop,read,
    shared_array_slice2,core.result.Result.unwrap,decode,row.2.1,hnext,Bool.false_eq_true,ite_false]

theorem page_roots30 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize)) (full : roots.length = 256)
    (decodes : ∀ r ∈ roots, ∃ d : Digest12,
      aspis_statement.atomic_statement.decode_digest_canonical r = .ok (.Ok d)) :
    history.validate_root_page_bytes_loop (page30 laneBytes roots full) (256#u16) (0#usize) true = .ok true := by
  unfold history.validate_root_page_bytes_loop
  have zero : (0#usize) = u30 0 := by apply UScalar.eq_of_val_eq; rw [u30_val 0 (by omega)]; rfl
  rw [zero]
  refine loop_trace3 _ (fun i => (u30 (min i 256),true)) 256 true ?_ ?_
  · intro i hi
    dsimp only
    obtain ⟨d,dec⟩ := decodes (roots[i]'(by omega)) (List.getElem_mem _)
    have vi : (u30 (min i 256)).val = i := by rw [u30_val _ (by omega)]; omega
    have vi1 : (u30 (min (i+1) 256)).val = i+1 := by rw [u30_val _ (by omega)]; omega
    refine page_body30 row _ _ _ (u30 (32*i)) (u30 (64+32*i)) (u30 (96+32*i)) (roots[i]'(by omega)) d
      (by omega) ?_ ?_ ?_ ?_ (root_slice30 laneBytes roots full i (by omega)) dec
    · apply usize_mul3; rw [vi,u30_val _ (by omega)]; simp only [UScalar.ofNatCore_val_eq]; omega
    · apply AspisRefine.Parser.usize_wrapping_add_eq; rw [u30_val _ (by omega),u30_val _ (by omega)]; simp
    · apply AspisRefine.Parser.usize_wrapping_add_eq; rw [u30_val _ (by omega),u30_val _ (by omega)]; simp; omega
    · apply AspisRefine.Parser.usize_wrapping_add_eq; rw [vi,vi1]; simp
  · dsimp only
    have v : (u30 (min 256 256)).val = 256 := by rw [u30_val _ (by omega)]; omega
    have hnot : ¬ (u30 (min 256 256)) < 256#usize := by scalar_tac
    simp only [history.validate_root_page_bytes_loop.body,cast256_30,hnot,ite_false,lift,bind_ok]

#print axioms page_body30
#print axioms root_slice30
#print axioms page_roots30
end AspisRefine.PoolHash30
end
