import I3InternalZeroRow
import I3InternalShiftLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem internal_linear_lazy_readback (platform : I1.PlatformWord64)
    (state out : Array aspis_core.field.QM31 16#usize) (ci : ∀ q ∈ state.val, CanonQM31 q)
    (success : aspis_statement.state_only_poseidon.internal_linear_lazy state=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =internalLinear (fun i => absQM31 state[i]!) j.val := by
  unfold aspis_statement.state_only_poseidon.internal_linear_lazy at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨old,hold,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨part,hpart,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨full,hfull,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨raw,hraw,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨zero,hzero,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hmiddle,success⟩ := I1.bind_returns _ _ _ success
  have cq := I1.array_index_preserves CanonQM31 state ci 0#usize q hq
  have eq : q=state[0]! := by simpa using I2.index_read state 0#usize q hq
  have ep := internal_sum_loop platform state part hpart
  have hp : ∀ l : Fin 4, part[l.val]!.val<2^40 := by
    intro l
    rw [ep l]
    exact internalPartialSum_bound state 15 l.val (by decide)
  have efull := internal_full_sum_array part old full hp hfull
  have eold := extension_limbs_readback q old hold
  have hf : ∀ l : Fin 4, full[l.val]!.val<2^41 := by
    intro l
    rw [efull l]
    have hb : part[l.val]!.val<2^40 := hp l
    have ho := old[l.val]!.bv.isLt
    change old[l.val]!.val<2^32 at ho
    omega
  have ef : ∀ l : Fin 4, (full[l.val]!.val : M31Exact)=limbProjection l
      (absQM31 state[0]!+internalTail (fun i => absQM31 state[i]!)) := by
    intro l
    rw [efull l,Nat.cast_add,ep l,internalPartialSum_cast,eold l,eq,map_add,limbProjection_native]
    change _+absM31 _=absM31 _+_
    ring
  obtain ⟨cz,ez⟩ := internal_zero_row state q zero old part raw cq eq hold ep hraw hzero
  have cm := array_update_predicate CanonQM31 state middle 0#usize zero ci cz hmiddle
  unfold aspis_statement.poseidon2.POSEIDON2_WIDTH at success
  obtain ⟨co,eo⟩ := internal_shift_loop platform middle out full
    (absQM31 state[0]!+internalTail (fun i => absQM31 state[i]!)) cm hf ef success
  refine ⟨co,?_⟩
  intro j
  rw [eo j]
  unfold internalLinear
  by_cases hj : j.val=0
  · have em0 : middle[0]! =zero := by
      simpa only [show (0#usize).val=0 from rfl] using
        I2.update_read_written state middle 0#usize zero (by simp [Array.length,Array.property]) hmiddle
    rw [ite_eq_left hj,ite_eq_left hj,em0,ez,eq]
  · rw [ite_eq_right hj,ite_eq_right hj,I2.update_read_frame state middle 0#usize zero j.val (by simpa using Ne.symm hj) hmiddle]

#print axioms internal_linear_lazy_readback
end I3
