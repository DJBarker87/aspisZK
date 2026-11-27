import I3PoseidonSumTable
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem poseidon_mix_cell
    (limbs : Array U32 4#usize) (sums : Array (Array U64 4#usize) 4#usize) (index limb : Usize)
    (hl : limb.val<4) (bound : ∀ i l : Fin 4, (sums[i.val]!)[l.val]!.val<2^35) :
    ∃ value, aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
      (limbs,sums,index) limb=ok (value,(limbs,sums,index)) ∧
      value.val=limbs[limb.val]!.val+(sums[index.val%4]!)[limb.val]!.val := by
  have r0 := array4_index_i3 limbs limb hl
  have r1 := array4_index_i3 sums (index &&& 3#usize) (by rw [coordinate_mod]; omega)
  rw [coordinate_mod] at r1
  have r2 := array4_index_i3 (sums[index.val%4]!) limb hl
  unfold aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
  simp only [uncurry_apply_pair,r0,r1,r2,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [U64.wrapping_add_val_eq,wide_word,UScalar.size_def,UScalarTy.numBits]
  have hs := bound ⟨index.val%4,by omega⟩ ⟨limb.val,hl⟩
  change (sums[index.val%4]!)[limb.val]!.val<2^35 at hs
  have hw := limbs[limb.val]!.bv.isLt
  change limbs[limb.val]!.val<2^32 at hw
  omega

#print axioms poseidon_mix_cell
end I3
