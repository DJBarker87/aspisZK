import AspisGenesisPrefix27

/-! Round 27. The genesis page image: writing the 128-byte prefix at offset 0
of an all-zero 8256-byte page gives exactly PageImage13 laneBytes d1 d2, the
image that round 13's decoder target (PageImageDecodesGoal13, proved by
POOL-HASH round 3) reads. Pure list algebra; no hash or loop is evaluated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash27
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix13

theorem page_image_prefix27 (laneBytes first second : Array U8 32#usize) :
    (PageImage13 laneBytes first second).val = PagePrefix27 laneBytes first second ++ List.replicate 8128 (0#u8) := by
  unfold PageImage13 PagePrefix27
  rw [Array.make_val]

theorem prefix_length27 (laneBytes first second : Array U8 32#usize) :
    (PagePrefix27 laneBytes first second).length = 128 := by
  simp [PagePrefix27]

/-- The page after the genesis write, as the round-10 write predicate states it:
take 0 ++ prefix ++ drop 128 of the zero page. -/
theorem genesis_page_write27 (laneBytes first second : Array U8 32#usize) :
    (List.replicate 8256 (0#u8)).take 0 ++ PagePrefix27 laneBytes first second ++
      (List.replicate 8256 (0#u8)).drop 128 = (PageImage13 laneBytes first second).val := by
  rw [page_image_prefix27]
  simp only [List.take_zero,List.nil_append,List.drop_replicate]

#print axioms page_image_prefix27
#print axioms prefix_length27
#print axioms genesis_page_write27
end AspisRefine.PoolHash27
end
