import I3InternalLinearModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_zero_row (state : Array aspis_core.field.QM31 16#usize)
    (q out : aspis_core.field.QM31) (old : Array U32 4#usize) (part raw : Array U64 4#usize)
    (cq : CanonQM31 q) (eq : q=state[0]!)
    (el : aspis_statement.state_only_poseidon.extension_limbs q=ok old)
    (ep : ∀ l : Fin 4, part[l.val]!.val=internalPartialSum state 15 l.val)
    (hr : core.array.from_fn 4#usize
      aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part,old)=ok raw)
    (success : aspis_statement.state_only_poseidon.extension_from_raw_limbs raw=ok out) :
    CanonQM31 out ∧ absQM31 out=internalTail (fun i => absQM31 state[i]!)-absQM31 q := by
  have eold := extension_limbs_readback q old el
  have cold : ∀ l : Fin 4, CanonM31 old[l.val]! := by
    intro l
    rw [eold l]
    exact canonical_limbWord q cq l
  have bound : ∀ l : Fin 4, part[l.val]!.val<2^40 := by
    intro l
    rw [ep l]
    exact internalPartialSum_bound state 15 l.val (by decide)
  have er := internal_zero_sum_array part old raw bound cold hr
  have hb : ∀ l : Fin 4, raw[l.val]!.val<2^62 := by
    intro l
    rw [er l]
    have hp : part[l.val]!.val<2^40 := bound l
    unfold P
    omega
  obtain ⟨co,eo⟩ := extension_from_raw_limbs_readback raw out hb success
  have cols : ∀ l : Fin 4, limbProjection l (absQM31 out)=
      limbProjection l (internalTail (fun i => absQM31 state[i]!)-absQM31 q) := by
    intro l
    have hc : old[l.val]!.val<P := cold l
    rw [eo l,er l,Nat.cast_sub (by omega),Nat.cast_add,ep l,internalPartialSum_cast]
    have hP : (P : M31Exact)=0 := ZMod.natCast_self _
    rw [hP,add_zero,map_sub,limbProjection_native,eold l]
    rfl
  refine ⟨co,?_⟩
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext
    · exact cols 0
    · exact cols 1
  · apply QuadraticAlgebra.ext
    · exact cols 2
    · exact cols 3

#print axioms internal_zero_row
end I3
