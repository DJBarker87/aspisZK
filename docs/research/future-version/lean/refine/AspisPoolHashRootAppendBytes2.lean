import AspisPoolHashRootLocation2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12

theorem root_append_bytes_success : RootAppendBytesGoal12 := by
  intro root hc
  obtain ⟨bytes,he⟩ := digest_encoding_success root hc
  exact ⟨bytes,he,core.num.U16.to_le_bytes (3#u16),rfl⟩

#print axioms root_append_bytes_success
end AspisRefine.PoolHash2
end
