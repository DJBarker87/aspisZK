import I3DotChunkBody
import I3DotSumAlgebra
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem dot_seven_chunks (platform : I1.PlatformWord64)
    (weights : Slice aspis_core.field.QM31) (values : Slice U32) (out : Array U64 4#usize)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cv : ∀ m ∈ values.val, CanonM31 m)
    (hw : weights.val.length=7) (hv : values.val.length=7)
    (success : aspis_core.field.qm31_m31_dot_loop1 (dotStepIter 0#usize) weights values
      (Array.repeat 4#usize 0#u64)=ok out) :
    (∀ l : Fin 4, out[l.val]!.val < 1+2*P) ∧ ∀ l : Fin 4,
      (out[l.val]!.val : M31Exact)=(dotChunkSum weights values 0 7 l.val : M31Exact) := by
  let inv := fun (s : (core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)) × Array U64 4#usize) =>
    (s.1=dotStepIter 0#usize ∧ s.2=Array.repeat 4#usize 0#u64) ∨
    (s.1=dotStepIter 4#usize ∧ (∀ l : Fin 4, s.2[l.val]!.val < 1+P) ∧
      ∀ l : Fin 4, (s.2[l.val]!.val : M31Exact)=(dotChunkSum weights values 0 4 l.val : M31Exact)) ∨
    (s.1=dotStepIter 7#usize ∧ (∀ l : Fin 4, s.2[l.val]!.val < 1+2*P) ∧
      ∀ l : Fin 4, (s.2[l.val]!.val : M31Exact)=(dotChunkSum weights values 0 7 l.val : M31Exact))
  apply I1.loop_return_invariant
    (fun s => aspis_core.field.qm31_m31_dot_loop1.body weights values s.1 s.2) inv
    (fun b => (∀ l : Fin 4, b[l.val]!.val < 1+2*P) ∧ ∀ l : Fin 4,
      (b[l.val]!.val : M31Exact)=(dotChunkSum weights values 0 7 l.val : M31Exact))
    ?_ (dotStepIter 0#usize,Array.repeat 4#usize 0#u64) (Or.inl ⟨rfl,rfl⟩) out success
  rintro ⟨it,b⟩ hi flow hh
  rcases hi with ⟨ei,eb⟩ | ⟨ei,bound,read⟩ | ⟨ei,bound,read⟩
  · dsimp only at ei eb
    subst it
    subst b
    have hh0 := hh
    unfold aspis_core.field.qm31_m31_dot_loop1.body at hh
    simp only [dot_step_zero platform,bind_ok,lift] at hh
    obtain ⟨actualStop,hstop,hh⟩ := I1.bind_returns _ _ _ hh
    have em : core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add 0#usize 4#usize) (Slice.len weights)=ok 4#usize := by
      rw [dot_slice_len_seven weights hw]
      exact dot_min_zero platform
    cases Result.ok_injective (em.symm.trans hstop)
    obtain ⟨raw,hr,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have hb : ∀ l : Fin 4, (Array.repeat 4#usize 0#u64)[l.val]!.val < 1 := by
      intro l
      fin_cases l <;> decide +kernel
    obtain ⟨hb1,er⟩ := dot_chunk_body weights values _ _ 0#usize 4#usize _ next 1 cw cv
      (by decide) (by decide) (by decide) (by simp [hw]) (by simp [hv]) (by decide) hb
      (dot_step_zero platform) (by rw [dot_slice_len_seven weights hw]; exact dot_min_zero platform) hh0
    apply Or.inr
    apply Or.inl
    refine ⟨rfl,hb1,?_⟩
    intro l
    have ez : (Array.repeat 4#usize 0#u64)[l.val]!.val=0 := by fin_cases l <;> rfl
    simpa only [ez,Nat.cast_zero,zero_add,show (0#usize).val=0 from rfl,show (4#usize).val=4 from rfl,Nat.sub_zero] using er l
  · dsimp only at ei bound read
    subst it
    have hh0 := hh
    unfold aspis_core.field.qm31_m31_dot_loop1.body at hh
    simp only [dot_step_four platform,bind_ok,lift] at hh
    obtain ⟨actualStop,hstop,hh⟩ := I1.bind_returns _ _ _ hh
    have em : core.cmp.min core.cmp.OrdUsize (Usize.wrapping_add 4#usize 4#usize) (Slice.len weights)=ok 7#usize := by
      rw [dot_slice_len_seven weights hw]
      exact dot_min_four platform
    cases Result.ok_injective (em.symm.trans hstop)
    obtain ⟨raw,hr,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨hb1,er⟩ := dot_chunk_body weights values _ _ 4#usize 7#usize b next (1+P) cw cv
      (by decide) (by decide) (by decide) (by simp [hw]) (by simp [hv]) (by unfold P; decide) bound
      (dot_step_four platform) (by rw [dot_slice_len_seven weights hw]; exact dot_min_four platform) hh0
    apply Or.inr
    apply Or.inr
    refine ⟨rfl,fun l => by simpa [two_mul,Nat.add_assoc] using hb1 l,?_⟩
    intro l
    rw [er l,read l]
    norm_num only [show (4#usize).val=4 from rfl,show (7#usize).val=7 from rfl,show 7-4=3 from rfl]
    rw [show 7=4+3 from rfl,dotChunkSum_append,Nat.cast_add]
  · dsimp only at ei bound read
    subst it
    unfold aspis_core.field.qm31_m31_dot_loop1.body at hh
    simp only [dot_step_seven platform,bind_ok] at hh
    cases Result.ok_injective hh
    exact ⟨bound,read⟩

#print axioms dot_seven_chunks
end I3
