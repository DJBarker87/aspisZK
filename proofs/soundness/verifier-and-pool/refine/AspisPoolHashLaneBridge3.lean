import AspisPoolHashLaneDecode3

/-! Dependency bridge: the lane roundtrip consumes the complete append
target. This does not discharge that append target. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12

 theorem lane_encoding_of_append3 (appendTarget : TreeAppendGoal12) : LaneEncodingGoal12 := by
  intro row master laneId bump n oldRoot leaf frontier empty masterNonzero laneRange bound
    leafCanonical frontierCanonical emptyCanonical shape
  obtain ⟨next,append,success,index,_,_,_,rootCanonical,nextCanonical,_,valid⟩ :=
    appendTarget n oldRoot leaf frontier empty bound leafCanonical frontierCanonical emptyCanonical shape
  refine ⟨next,append,laneBytes3 master laneId bump next,success,?_,?_⟩
  · exact lane_encode3 master laneId bump next empty masterNonzero laneRange (by omega) valid
  · exact lane_decode3 row master laneId bump next empty masterNonzero laneRange (by omega)
      rootCanonical nextCanonical valid

#print axioms lane_encoding_of_append3
end AspisRefine.PoolHash3
end
