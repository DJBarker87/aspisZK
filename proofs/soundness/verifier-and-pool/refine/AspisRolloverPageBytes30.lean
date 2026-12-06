import AspisRolloverPrefix30
import AspisGenesisPage27

/-! Round 30. The full current page of the rollover: header (page number 0,
first sequence 0, filled 256) followed by 256 root encodings, as a symbolic
byte list. No byte of any root is evaluated; the slice facts are list algebra
over a list of 32-byte blocks. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool
open AspisRefine.PoolHash27

def RootBytes30 (roots : List (Array U8 32#usize)) : List U8 := (roots.map (fun r => r.val)).flatten

theorem rootBytes_length30 : ∀ roots : List (Array U8 32#usize), (RootBytes30 roots).length = 32 * roots.length
  | [] => rfl
  | r :: rs => by
    have ih := rootBytes_length30 rs
    simp only [RootBytes30,List.map_cons,List.flatten_cons,List.length_append,Array.length_eq,
      UScalar.ofNatCore_val_eq,List.length_cons] at ih ⊢
    omega

theorem rootBytes_block30 : ∀ (roots : List (Array U8 32#usize)) (i : Nat) (h : i < roots.length),
    ((RootBytes30 roots).drop (32*i)).take 32 = (roots[i]'h).val
  | [], i, h => absurd h (by simp)
  | r :: rs, 0, h => by
    have rl : r.val.length = 32 := by simp
    simp [RootBytes30,List.take_append,rl]
  | r :: rs, i+1, h => by
    have rl : r.val.length = 32 := by simp
    have ih := rootBytes_block30 rs i (by simpa using h)
    have e : 32 * (i+1) = 32 + 32 * i := by omega
    simp only [RootBytes30,List.map_cons,List.flatten_cons,e,List.drop_append,rl,List.drop_eq_nil_of_le (show r.val.length ≤ 32 + 32*i by omega),List.nil_append,List.getElem_cons_succ] at ih ⊢
    simpa [Nat.add_sub_cancel_left] using ih

def PageHeader30 (laneBytes : Array U8 32#usize) : List U8 :=
  Header30 laneBytes 0#u64 0#u64 256#u16

theorem pageHeader_length30 (laneBytes : Array U8 32#usize) : (PageHeader30 laneBytes).length = 64 := by
  simp [PageHeader30,Header30]

/-- The current page of the rollover: header and 256 root encodings. -/
def PageImage30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) : Array U8 8256#usize :=
  Array.make 8256#usize (PageHeader30 laneBytes ++ RootBytes30 roots) (by
    simp only [List.length_append,pageHeader_length30,rootBytes_length30,full,UScalar.ofNatCore_val_eq])

abbrev page30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) : Slice U8 := Array.to_slice (PageImage30 laneBytes roots full)

theorem page_val30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) :
    (page30 laneBytes roots full).val = PageHeader30 laneBytes ++ RootBytes30 roots := by
  simp [page30,PageImage30,Array.to_slice,Array.make]

theorem page_len30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) : (page30 laneBytes roots full).val.length = 8256 := by
  rw [page_val30]
  simp only [List.length_append,pageHeader_length30,rootBytes_length30,full]

/-- Header and root-block slices of the page. -/
theorem page_parts30 (laneBytes : Array U8 32#usize) (roots : List (Array U8 32#usize))
    (full : roots.length = 256) :
    rangeSlice2 (page30 laneBytes roots full) 8#usize 40#usize = .ok (Array.to_slice laneBytes) ∧
    rangeSlice2 (page30 laneBytes roots full) 40#usize 48#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page30 laneBytes roots full) 48#usize 56#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page30 laneBytes roots full) 56#usize 58#usize =
      .ok (Array.to_slice (core.num.U16.to_le_bytes (256#u16))) ∧
    rangeSlice2 (page30 laneBytes roots full) 58#usize 64#usize = .ok (Array.to_slice (zeroBytes3 6#usize)) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (page30 laneBytes roots full) {«end» := 4#usize} =
      .ok (Array.to_slice aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC) ∧
    Slice.index_usize (page30 laneBytes roots full) 4#usize = .ok (1#u8) ∧
    Slice.index_usize (page30 laneBytes roots full) 5#usize = .ok (8#u8) ∧
    Slice.index_usize (page30 laneBytes roots full) 6#usize = .ok (1#u8) ∧
    Slice.index_usize (page30 laneBytes roots full) 7#usize = .ok (0#u8) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (page30 laneBytes roots full) {start := 8256#usize} =
      .ok (Array.to_slice (zeroBytes3 0#usize)) := by
  have ll := laneBytes.length_eq
  have hl : (Header30 laneBytes 0#u64 0#u64 256#u16).length = 64 := by simp [Header30]
  have bl : (RootBytes30 roots).length = 8192 := by rw [rootBytes_length30,full]
  have z8 : (core.num.U64.to_le_bytes 0#u64).val = List.replicate 8 (0#u8) := by
    simp [core.num.U64.to_le_bytes,BitVec.toLEBytes]; decide
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    page30,PageImage30,PageHeader30,Header30,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,zeroBytes3,
    List.take_append,List.drop_append,ll,z8,bl,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC,Slice.index_usize,
    Array.make]

#print axioms rootBytes_length30
#print axioms rootBytes_block30
#print axioms page_parts30
end AspisRefine.PoolHash30
end
