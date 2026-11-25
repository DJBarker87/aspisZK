import I3DotSevenChunks
import I3DotFinish
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem qm31_dot_seven (platform : I1.PlatformWord64)
    (weights : Slice aspis_core.field.QM31) (values : Slice U32) (out : aspis_core.field.QM31)
    (cw : ∀ q ∈ weights.val, CanonQM31 q) (cv : ∀ m ∈ values.val, CanonM31 m)
    (hw : weights.val.length=7) (hv : values.val.length=7)
    (success : aspis_core.field.qm31_m31_dot weights values=ok out) :
    CanonQM31 out ∧ absQM31 out=dotFieldSum weights values 7 := by
  unfold aspis_core.field.qm31_m31_dot at success
  have ew := dot_slice_len_seven weights hw
  have ev := dot_slice_len_seven values hv
  simp only [ew,ev,massert,bind_ok,ite_true,show ¬(7#usize ≤ 4#usize) from by decide,ite_false] at success
  obtain ⟨iter,hi,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective (dot_step_init.symm.trans hi)
  obtain ⟨sums,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v0,r0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,r1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c0,hc0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,r2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,r3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨m3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨_,read⟩ := dot_seven_chunks platform weights values sums cw cv hw hv hs
  obtain ⟨co,eo⟩ := dot_finish sums v0 v1 v2 v3 m0 m1 m2 m3 c0 c1 r0 r1 r2 r3 h0 h1 h2 h3 hc0 hc1
  refine ⟨co,?_⟩
  have h : ∀ l : Fin 4, limbProjection l (absQM31 ⟨c0,c1⟩)=limbProjection l (dotFieldSum weights values 7) := by
    intro l
    rw [eo l,read l,dotFieldSum_limb]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  ext <;> assumption

#print axioms qm31_dot_seven
end I3
