import R2LAttemptCWeightConstructorTotal
import SourceValueV1

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Literal endpoints passed by the emitted early16 guard. They are not
claimed to be circle points: constructor returningness needs canonical
coordinates only. -/
def earlyEndpoints : Array aspis_core.circle.SecureCirclePoint 2#usize :=
  Array.make 2#usize [
    { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO },
    { x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }]

theorem early_endpoints_canonical (i : Nat) (hi : i < 2) :
    ValueCanonical (earlyEndpoints.val[i]'(by simpa using hi)).x ∧
      ValueCanonical (earlyEndpoints.val[i]'(by simpa using hi)).y := by
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with h | h <;> subst i <;>
    exact ⟨value_zero_canonical,value_zero_canonical⟩

/-- Source field readback from an actual returning constructor. No model
record or desired raw-weight equality is used as a premise. -/
theorem weight_constructor_extra_fields (platform : PlatformWord64)
    (variant : transport.Variant) (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (points : Array (Array K 10#usize) 3#usize) (w : weights.Weights)
    (hpoints : aspis_core.state_only_prefix.r0.statement_points alpha=ok points)
    (returned : weights.Weights.new variant alpha z=ok (.Ok w)) :
    w.variant=variant ∧ w.points=points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] := by
  have h8 := index_bang alpha 8#usize (by simp)
  have h9 := index_bang alpha 9#usize (by simp)
  simp only [show (8#usize).val=8 from rfl] at h8
  simp only [show (9#usize).val=9 from rfl] at h9
  simp only [weights.Weights.new,hpoints,h8,h9,bind_ok] at returned
  obtain ⟨semantic,_,returned⟩ := native_bind_return _ _ _ returned
  obtain ⟨final,_,returned⟩ := native_bind_return _ _ _ returned
  simp only [weights.Weights.box_from_parts,bind_ok,Result.ok.injEq,
    core.result.Result.Ok.injEq] at returned
  cases returned
  exact ⟨rfl,rfl,rfl⟩

/-- The actual early16 constructor and all its semantic kinds return
canonically, with the coefficient-index evaluation law. The existential
weight is produced internally, rather than assumed to have returned. -/
theorem early_weights_semantic (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ (w : weights.Weights) (points : Array (Array K 10#usize) 3#usize),
      weights.Weights.new .S2 alpha earlyEndpoints=ok (.Ok w) ∧
      aspis_core.state_only_prefix.r0.statement_points alpha=ok points ∧
      w.variant=.S2 ∧ w.points=points ∧
      w.extra=Array.make 2#usize [alpha.val[8]!,alpha.val[9]!] ∧
      (∀ kind j : Usize, 1 ≤ kind.val → kind.val ≤ 3 → j.val < 1024 →
        ∃ out, weights.Weights.raw w kind j=ok out ∧ ValueCanonical out ∧
          PVSim.SourceGuard.D out = binaryEvaluationWeight 10
            (nativeBinaryFactor PVSim.SourceGuard.D points.val[kind.val-1]!)
            (rowPerm j.val)) := by
  obtain ⟨w,hw⟩ := weight_constructor_total_concrete platform .S2 alpha earlyEndpoints ca
    early_endpoints_canonical
  obtain ⟨points,hpoints,cp⟩ := statement_points_canonical platform PVSim.SourceGuard.D
    concrete_qm31_add concrete_qm31_mul alpha ca
  obtain ⟨hv,hp,he⟩ := weight_constructor_extra_fields platform .S2 alpha earlyEndpoints
    points w hpoints hw
  refine ⟨w,points,hw,hpoints,hv,hp,he,?_⟩
  intro kind j lower upper bound
  exact constructor_raw_semantic platform PVSim.SourceGuard.D concrete_qm31_mul alpha
    earlyEndpoints points w kind j ⟨lower,upper⟩ bound hpoints cp hw concrete_D_one

#print axioms early_endpoints_canonical
#print axioms weight_constructor_extra_fields
#print axioms early_weights_semantic
end PTOP.R2L.C
end
