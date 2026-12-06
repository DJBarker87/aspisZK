import I3PackedRawBound
import I3PackedNatCast
import I3PackedMatrixField
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def packedLocalExact (input : Array aspis_core.field.QM31 4#usize) :=
  towerPack4
    (externalMatrixRow 0 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!))
    (externalMatrixRow 1 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!))
    (externalMatrixRow 2 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!))
    (externalMatrixRow 3 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!))

theorem external_local_packed_readback (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 4#usize) (out : aspis_core.field.QM31)
    (ci : ∀ q ∈ input.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.external_local_packed input=ok out) :
    CanonQM31 out ∧ absQM31 out=packedLocalExact input := by
  unfold aspis_statement.state_only_poseidon.external_local_packed at success
  obtain ⟨raw,hraw,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨limbs,table,hmade,htable,hb,eraw⟩ := packed_raw_values mapRow input raw ci hraw
  obtain ⟨co,eo⟩ := extension_from_raw_limbs_readback raw out (packed_raw_bounded mapRow input raw ci hraw) success
  have et := packed_matrix_field mapRow input limbs table hmade htable
  have e00 : ((table[0]!)[0]!.val : M31Exact)=limbProjection (0 : Fin 4)
      (externalMatrixRow 0 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 0 0
  have e01 : ((table[0]!)[1]!.val : M31Exact)=limbProjection (1 : Fin 4)
      (externalMatrixRow 0 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 0 1
  have e02 : ((table[0]!)[2]!.val : M31Exact)=limbProjection (2 : Fin 4)
      (externalMatrixRow 0 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 0 2
  have e03 : ((table[0]!)[3]!.val : M31Exact)=limbProjection (3 : Fin 4)
      (externalMatrixRow 0 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 0 3
  have e10 : ((table[1]!)[0]!.val : M31Exact)=limbProjection (0 : Fin 4)
      (externalMatrixRow 1 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 1 0
  have e11 : ((table[1]!)[1]!.val : M31Exact)=limbProjection (1 : Fin 4)
      (externalMatrixRow 1 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 1 1
  have e12 : ((table[1]!)[2]!.val : M31Exact)=limbProjection (2 : Fin 4)
      (externalMatrixRow 1 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 1 2
  have e13 : ((table[1]!)[3]!.val : M31Exact)=limbProjection (3 : Fin 4)
      (externalMatrixRow 1 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 1 3
  have e20 : ((table[2]!)[0]!.val : M31Exact)=limbProjection (0 : Fin 4)
      (externalMatrixRow 2 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 2 0
  have e21 : ((table[2]!)[1]!.val : M31Exact)=limbProjection (1 : Fin 4)
      (externalMatrixRow 2 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 2 1
  have e22 : ((table[2]!)[2]!.val : M31Exact)=limbProjection (2 : Fin 4)
      (externalMatrixRow 2 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 2 2
  have e23 : ((table[2]!)[3]!.val : M31Exact)=limbProjection (3 : Fin 4)
      (externalMatrixRow 2 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 2 3
  have e30 : ((table[3]!)[0]!.val : M31Exact)=limbProjection (0 : Fin 4)
      (externalMatrixRow 3 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 3 0
  have e31 : ((table[3]!)[1]!.val : M31Exact)=limbProjection (1 : Fin 4)
      (externalMatrixRow 3 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 3 1
  have e32 : ((table[3]!)[2]!.val : M31Exact)=limbProjection (2 : Fin 4)
      (externalMatrixRow 3 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 3 2
  have e33 : ((table[3]!)[3]!.val : M31Exact)=limbProjection (3 : Fin 4)
      (externalMatrixRow 3 (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := et 3 3
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=limbProjection l (packedLocalExact input) := by
    intro l
    rw [eo l,eraw l,packedRawNat_cast (fun r k => (table[r]!)[k]!.val) 15032385529 hb packed_bound_cast_zero l]
    unfold packedLocalExact
    rw [towerPack4_limb_formula]
    fin_cases l
    all_goals simp only [packedLimbFormula,fourValue]
    all_goals simp only [e00,e01,e02,e03,e10,e11,e12,e13,e20,e21,e22,e23,e30,e31,e32,e33]
    all_goals rfl
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols 0
    · exact cols 1
  · apply QuadraticAlgebra.ext
    · exact cols 2
    · exact cols 3

#print axioms external_local_packed_readback
end I3
