import AspisPoolHashArithmeticCells3
/-! One bounded straight-line linear helper certificate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
set_option maxRecDepth 4000 in
 theorem linear_first3 : aspis_statement.poseidon2.external_linear_lazy
  (Array.make 16#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1095962629#u32]) = .ok (Array.make 16#usize [1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,1095962629#u32,1095962629#u32,1140404240#u32,44441611#u32,44441611#u32,44441611#u32,133324833#u32,88883222#u32]) := by
  simp [aspis_statement.poseidon2.external_linear_lazy,Array.index_usize,Array.update,
    Aeneas.Std.Array.set,Array.make,mat4_zero3,mat4_first3,
    aspis_core.field.M31.reduce_u62,aspis_core.field.reduce_u64,aspis_core.field.P,
    lift,bind_tc_eq]
#print axioms linear_first3
end AspisRefine.PoolHash3
end
