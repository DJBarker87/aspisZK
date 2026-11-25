import I3LinearsLoop
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem baseToQ_word (x : aspis_core.field.M31) : baseToQ (absM31 x)=(x.val : QM31Exact) :=
  map_natCast baseToQ x.val

theorem selected_linears_readback (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize) (linear explicitValue : aspis_core.field.QM31)
    (hp : ∀ y ∈ point.val, CanonQM31 y)
    (success : aspis_core.state_only_hiding.selected_mask_linears point=ok (linear,explicitValue)) :
    CanonQM31 linear ∧ CanonQM31 explicitValue ∧
    absQM31 linear=3*linearSuffix (fun i => absQM31 point[i]!) 0+
      22*linearWeighted (fun i => absQM31 point[i]!) 0 ∧
    absQM31 explicitValue=275*linearSuffix (fun i => absQM31 point[i]!) 0+
      150*linearWeighted (fun i => absQM31 point[i]!) 0 := by
  unfold aspis_core.state_only_hiding.selected_mask_linears at success
  obtain ⟨⟨sf,wt⟩,hloop,success⟩ := I1.bind_returns _ _ _ success
  unfold aspis_core.state_only_hiding.STATE_ONLY_HIDING_SUMCHECK_ROUNDS at hloop
  obtain ⟨cs,cw,es,ew⟩ := linears_loop_readback platform point sf wt hp hloop
  obtain ⟨q0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q4,h4,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q5,h5,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  obtain ⟨c0,e0⟩ := returned_total (qm31_scalar sf 3#u32 cs (by unfold CanonM31; decide)) h0
  obtain ⟨c1,e1⟩ := returned_total (qm31_scalar wt 22#u32 cw (by unfold CanonM31; decide)) h1
  obtain ⟨cL,eL⟩ := returned_total (qm31_add_refines q0 q1 c0 c1) h2
  obtain ⟨c3,e3⟩ := returned_total (qm31_scalar sf 275#u32 cs (by unfold CanonM31; decide)) h3
  obtain ⟨c4,e4⟩ := returned_total (qm31_scalar wt 150#u32 cw (by unfold CanonM31; decide)) h4
  obtain ⟨cE,eE⟩ := returned_total (qm31_add_refines q3 q4 c3 c4) h5
  have b3 : baseToQ (absM31 (3#u32))=(3 : QM31Exact) := by simpa using baseToQ_word (3#u32)
  have b22 : baseToQ (absM31 (22#u32))=(22 : QM31Exact) := by simpa using baseToQ_word (22#u32)
  have b275 : baseToQ (absM31 (275#u32))=(275 : QM31Exact) := by simpa using baseToQ_word (275#u32)
  have b150 : baseToQ (absM31 (150#u32))=(150 : QM31Exact) := by simpa using baseToQ_word (150#u32)
  refine ⟨cL,cE,?_,?_⟩
  · rw [eL,e0,e1,b3,b22,es,ew]
    ring
  · rw [eE,e3,e4,b275,b150,es,ew]
    ring

#print axioms baseToQ_word
#print axioms selected_linears_readback
end I3
