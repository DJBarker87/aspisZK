import I3InternalLinearModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_shift_row (platform : I1.PlatformWord64)
    (full : Array U64 4#usize) (limbs : Array U32 4#usize) (raw : Array U64 4#usize)
    (lane : Usize) (q out : aspis_core.field.QM31) (fullValue : QM31Exact)
    (hl : 1≤lane.val ∧ lane.val<16) (hf : ∀ l : Fin 4, full[l.val]!.val<2^41)
    (ef : ∀ l : Fin 4, (full[l.val]!.val : M31Exact)=limbProjection l fullValue)
    (el : aspis_statement.state_only_poseidon.extension_limbs q=ok limbs)
    (hr : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (full,limbs,lane)=ok raw)
    (success : aspis_statement.state_only_poseidon.extension_from_raw_limbs raw=ok out) :
    CanonQM31 out ∧ absQM31 out=fullValue+
      (2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val : Nat)*absQM31 q := by
  have er := internal_shift_array platform full limbs lane raw hl hf hr
  have hb : ∀ l : Fin 4, raw[l.val]!.val<2^62 := by
    intro l
    rw [er l]
    have hfull : full[l.val]!.val<2^41 := hf l
    have hw := limbs[l.val]!.bv.isLt
    change limbs[l.val]!.val<2^32 at hw
    have hs := internal_shift_bound lane.val hl
    have hp : 2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val≤65536 :=
      Nat.pow_le_pow_right (by decide) hs
    nlinarith
  obtain ⟨co,eo⟩ := extension_from_raw_limbs_readback raw out hb success
  have eold := extension_limbs_readback q limbs el
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=limbProjection l
      (fullValue+(2^aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS[lane.val-1]!.val : Nat)*absQM31 q) := by
    intro l
    rw [eo l,er l,Nat.cast_add,Nat.cast_mul,ef l,eold l,map_add,limbProjection_nat_mul,limbProjection_native]
    change _ = _+_*absM31 _
    rw [absM31]
    ring
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols 0
    · exact cols 1
  · apply QuadraticAlgebra.ext
    · exact cols 2
    · exact cols 3

#print axioms internal_shift_row
end I3
