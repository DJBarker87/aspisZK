import AspisCheckpointDecodersOnTable86

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix95
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash59
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_lane_root95
    (masterBytes : Array U8 32#usize) (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (t0 t1 t2 t3 t4 t5 t6 t7 : Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b0,masterBytes,0#u8,t0⟩,⟨b1,masterBytes,1#u8,t1⟩,
      ⟨b2,masterBytes,2#u8,t2⟩,⟨b3,masterBytes,3#u8,t3⟩,
      ⟨b4,masterBytes,4#u8,t4⟩,⟨b5,masterBytes,5#u8,t5⟩,
      ⟨b6,masterBytes,6#u8,t6⟩,⟨b7,masterBytes,7#u8,t7⟩])
    (i : Fin 8) :
    (lanes.val[i.val]'(by simp)).tree.root =
      ([t0,t1,t2,t3,t4,t5,t6,t7][i.val]'(by simp)).root := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp [decoded]

#print axioms checkpoint_lane_root95
end AspisRefine.BorrowFix95
end
