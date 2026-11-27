import AspisQM31SquareRefine
import AspisQM31MulRefine
import AspisSemanticFrontierBytes
import R0P.Poseidon
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The state-only sbox follows the existing scalar Poseidon model. -/
theorem state_poseidon_pow5_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, pow5 x = .ok z ∧ CanonQM31 z ∧ absQM31 z = R0P.poseidonPow5 (absQM31 x) := by
  obtain ⟨x2,h2,c2,e2⟩ := qm31_square_refines x hx
  obtain ⟨x4,h4,c4,e4⟩ := qm31_square_refines x2 c2
  obtain ⟨z,hz,cz,ez⟩ := qm31_mul_refines x4 x c4 hx
  refine ⟨z,?_,cz,?_⟩
  · simp only [pow5,h2,h4,hz,bind_ok]
  · rw [ez,e4,e2,R0P.poseidon_pow5_eq]; ring

/-- Exact limb order, on every source input, without a canonicality premise. -/
theorem state_extension_limbs (x : aspis_core.field.QM31) :
    extension_limbs x = .ok (Array.make 4#usize [x.c0.a,x.c0.b,x.c1.a,x.c1.b]) := by
  rfl

/-- The pinned reducer wrapper is total even beyond its Rust debug domain.
Callers still owe the Rust bound separately at wrapping arithmetic sites. -/
theorem state_reduce_u62_total (x : U64) :
    ∃ z, aspis_core.field.M31.reduce_u62 x = .ok z ∧ CanonM31 z ∧
      absM31 z = (x.val : M31Exact) := by
  obtain ⟨z,hz,cz,ez⟩ := reduce_u64_refines x
  exact ⟨z,by simp only [aspis_core.field.M31.reduce_u62,hz,bind_ok],cz,ez⟩

/-- Raw reconstruction is exact for every four-u64 source array. This is a
local source-helper theorem, not a bound on the raw-producing kernels. -/
theorem state_extension_from_raw_refines (a : Array U64 4#usize) :
    ∃ z, extension_from_raw_limbs a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (⟨⟨((arrayAt a ⟨0,by scalar_tac⟩).val : M31Exact),
        ((arrayAt a ⟨1,by scalar_tac⟩).val : M31Exact)⟩,
        ⟨((arrayAt a ⟨2,by scalar_tac⟩).val : M31Exact),
        ((arrayAt a ⟨3,by scalar_tac⟩).val : M31Exact)⟩⟩ : QM31Exact) := by
  obtain ⟨w,hw,cw,ew⟩ := state_reduce_u62_total (arrayAt a ⟨0,by scalar_tac⟩)
  obtain ⟨x,hx,cx,ex⟩ := state_reduce_u62_total (arrayAt a ⟨1,by scalar_tac⟩)
  obtain ⟨y,hy,cy,ey⟩ := state_reduce_u62_total (arrayAt a ⟨2,by scalar_tac⟩)
  obtain ⟨v,hv,cv,ev⟩ := state_reduce_u62_total (arrayAt a ⟨3,by scalar_tac⟩)
  refine ⟨⟨⟨w,x⟩,⟨y,v⟩⟩,?_,⟨⟨cw,cx⟩,⟨cy,cv⟩⟩,?_⟩
  · simp only [extension_from_raw_limbs,array_index_at a 0#usize (by decide),
      array_index_at a 1#usize (by decide),array_index_at a 2#usize (by decide),
      array_index_at a 3#usize (by decide),show (0#usize).val=0 from by scalar_tac,
      show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac,hw,hx,hy,hv,bind_ok,aspis_core.field.CM31.new]
  · ext <;> simp only [absQM31,absCM31,ew,ex,ey,ev]

#print axioms state_poseidon_pow5_refines
#print axioms state_extension_limbs
#print axioms state_reduce_u62_total
#print axioms state_extension_from_raw_refines
end AspisRefine.Semantic
