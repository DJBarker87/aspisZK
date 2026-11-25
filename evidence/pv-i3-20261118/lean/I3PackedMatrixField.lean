import I3PackedMappedTable
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem packed_matrix_field (mapRow : StdArrayMapExtensionLimbs19)
    (input : Array aspis_core.field.QM31 4#usize) (limbs : Array (Array U32 4#usize) 4#usize)
    (table : Array (Array U64 4#usize) 4#usize)
    (mapped : core.array.Array.map P.Insts.CoreOpsFunctionFnMutTupleQM31ArrayU324 input aspis_statement.state_only_poseidon.extension_limbs=ok limbs)
    (made : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 limbs=ok table) :
    ∀ r l : Fin 4, ((table[r.val]!)[l.val]!.val : M31Exact)=
      limbProjection l (externalMatrixRow r.val (absQM31 input[0]!) (absQM31 input[1]!) (absQM31 input[2]!) (absQM31 input[3]!)) := by
  have et := packed_local_matrix_table_readback limbs table made
  intro r l
  have m0 := mapRow input limbs mapped (0 : Fin 4) l
  have m1 := mapRow input limbs mapped (1 : Fin 4) l
  have m2 := mapRow input limbs mapped (2 : Fin 4) l
  have m3 := mapRow input limbs mapped (3 : Fin 4) l
  change (limbs[0]!)[l.val]! =limbWord input[0]! l.val at m0
  change (limbs[1]!)[l.val]! =limbWord input[1]! l.val at m1
  change (limbs[2]!)[l.val]! =limbWord input[2]! l.val at m2
  change (limbs[3]!)[l.val]! =limbWord input[3]! l.val at m3
  rw [et r l,externalMatrixRow_natCast,limbProjection_matrix,m0,m1,m2,m3]
  simp only [limbProjection_native]
  rfl

#print axioms packed_matrix_field
end I3
