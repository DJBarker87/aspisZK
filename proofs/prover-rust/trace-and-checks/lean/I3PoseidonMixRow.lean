import I3PoseidonMixCell
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def poseidonMix {F : Type*} [CommRing F] (p : Nat → F) (i : Nat) : F :=
  p i+p (i%4)+p (4+i%4)+p (8+i%4)+p (12+i%4)

theorem poseidon_mix_row_readback (platform : I1.PlatformWord64)
    (original : Array aspis_core.field.QM31 16#usize) (sums : Array (Array U64 4#usize) 4#usize)
    (q out : aspis_core.field.QM31) (index : Usize) (limbs : Array U32 4#usize) (raw : Array U64 4#usize)
    (esum : ∀ i l : Fin 4, (sums[i.val]!)[l.val]!.val=poseidonGroupSum original i.val l.val)
    (hlimbs : aspis_statement.state_only_poseidon.extension_limbs q=ok limbs)
    (hraw : aspis_statement.array_from_fn_copy 4#usize core.marker.CopyU64
      aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      0#u64 (limbs,sums,index)=ok raw)
    (success : aspis_statement.state_only_poseidon.extension_from_raw_limbs raw=ok out) :
    CanonQM31 out ∧ absQM31 out=absQM31 q+absQM31 original[index.val%4]!+
      absQM31 original[4+index.val%4]!+absQM31 original[8+index.val%4]!+absQM31 original[12+index.val%4]! := by
  have bound : ∀ i l : Fin 4, (sums[i.val]!)[l.val]!.val<2^35 := by
    intro i l
    rw [esum i l]
    exact poseidonGroupSum_bound original i.val l.val
  have eraw := array_from_copy_readback platform 4#usize (by decide) core.marker.CopyU64
    aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
    (limbs,sums,index) 0#u64 raw
    (fun l value => value.val=limbs[l]!.val+(sums[index.val%4]!)[l]!.val) (by
      intro l hl value f' hcall
      obtain ⟨v,hv,ev⟩ := poseidon_mix_cell limbs sums index l hl bound
      have he := Result.ok_injective (hv.symm.trans hcall)
      cases he
      exact ⟨rfl,ev⟩) hraw
  have hb : ∀ l : Fin 4, raw[l.val]!.val<2^62 := by
    intro l
    rw [eraw l.val l.isLt]
    have hs := bound ⟨index.val%4,by omega⟩ l
    change (sums[index.val%4]!)[l.val]!.val<2^35 at hs
    have hw := limbs[l.val]!.bv.isLt
    change limbs[l.val]!.val<2^32 at hw
    omega
  obtain ⟨co,eo⟩ := extension_from_raw_limbs_readback raw out hb success
  have elimb := extension_limbs_readback q limbs hlimbs
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=limbProjection l
      (absQM31 q+absQM31 original[index.val%4]!+absQM31 original[4+index.val%4]!+
        absQM31 original[8+index.val%4]!+absQM31 original[12+index.val%4]!) := by
    intro l
    have hs := esum ⟨index.val%4,by omega⟩ l
    change (sums[index.val%4]!)[l.val]!.val=poseidonGroupSum original (index.val%4) l.val at hs
    rw [eo l,eraw l.val l.isLt,elimb l,hs]
    simp only [poseidonGroupSum,Nat.cast_add,map_add,limbProjection_native,absM31]
    ring
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols 0
    · exact cols 1
  · apply QuadraticAlgebra.ext
    · exact cols 2
    · exact cols 3

#print axioms poseidon_mix_row_readback
end I3
