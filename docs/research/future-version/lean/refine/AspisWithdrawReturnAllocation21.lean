import AspisWithdrawObsConsistent21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The authenticated buffer and the handler's encoded result use one
chosen byte image. This defines values, not their decoder success. -/
def VerifiedImage21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) : pair_forest.TerminalVerifiedV1 :=
  ⟨⟨result,Array.to_slice resultBytes⟩,nextLane,resultBytes⟩

/-- The verifier-return adapter's boxed-slice observation, which is separate
from invoke_for_return_data. Its supplied success is not a proved allocation. -/
def ObsReturnAllocation21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) : Prop :=
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global
    (⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8) =
    .ok (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes

/-- Independent allocation-site functionality and the same-byte row law.
Neither the opaque allocation call nor a verifier-success equation is assumed. -/
theorem return_allocation_consistent21 (result : TerminalResult18) (nextLane : Array U8 768#usize)
    (resultBytes : Array U8 792#usize) :
    Functional13 [((⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8),
      Result.ok (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes)] ∧
    (VerifiedImage21 result nextLane resultBytes).authenticated.exact_bytes =
      (⟨Array.to_slice resultBytes⟩ : alloc.vec.Vec U8).deref := by
  exact ⟨functional_singleton14 _ _,by apply Slice.ext; simp [VerifiedImage21,alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice]⟩

#print axioms return_allocation_consistent21
end AspisRefine.BorrowFix21
end
