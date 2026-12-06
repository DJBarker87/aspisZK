import GuardModelDiagonalLift

/-! Apply a zero composition on abstract carriers before inserting the
wide-field source maps. No inverse matrix or field power is unfolded. -/
noncomputable section
namespace PTOP.GuardModel
variable {f U V W : Type*} [Field f] [AddCommGroup U] [Module f U]
  [AddCommGroup V] [Module f V] [AddCommGroup W] [Module f W]

 theorem zero_composition_value (F : V →ₗ[f] W) (C : U →ₗ[f] V)
    (h : F.comp C=0) (u : U) : F (C u)=0 := by
  have hv := DFunLike.congr_fun h u
  exact hv

 theorem smallest_zero_composition (u : ZMod 3) :
    (0 : ZMod 3 →ₗ[ZMod 3] ZMod 3) ((LinearMap.id : ZMod 3 →ₗ[ZMod 3] ZMod 3) u)=0 :=
  zero_composition_value 0 LinearMap.id (by rw [LinearMap.zero_comp]) u

#print axioms zero_composition_value
#print axioms smallest_zero_composition
end PTOP.GuardModel
