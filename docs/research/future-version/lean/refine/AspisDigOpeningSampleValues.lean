import AspisDigCausalChallenges

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

theorem scalar_ordinary_success_value (H : Oracle) (s : State) (row : U8) (hr : row.val < 96)
    (payload : Slice U8) (value : aspis_core.field.wide_exact.WideExact)
    (out : transcript.Transcript Unit)
    (h : transcript.Transcript.scalar (dig H) ⟨bytesOf s,()⟩ row payload false = .ok (value,out)) :
    absE value = R0C.ModuloField.ordinary
      (step H (H (RawTranscriptFrameBytes.absorb s row.val (FinalRows.framed payload)))).1 := by
  have hv := AspisRefine.Transcript.scalar_ordinary_model H s row hr payload
  rw [h] at hv
  simp only [bind_tc_eq,bind_ok,Result.ok.injEq,Prod.mk.injEq] at hv
  exact hv.1

theorem prepared_end_scalars (H : Oracle) (v : verifier.View) (t : transcript.Transcript Unit)
    (row : U8) (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (out : Relation.PreparedSamples)
    (h : Relation.preparedSampleEnd (dig H) v t row gamma kappa alpha0 alpha1 = .ok (.Ok out)) :
    out.kappa = kappa ∧ out.alpha0 = alpha0 ∧ out.alpha1 = alpha1 := by
  unfold Relation.preparedSampleEnd at h
  obtain ⟨⟨r,t'⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok qs =>
    obtain ⟨⟨rho,t''⟩,_,h⟩ := Relation.bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    exact ⟨rfl,rfl,rfl⟩

#print axioms scalar_ordinary_success_value
#print axioms prepared_end_scalars
end AspisRefine.Messages
end
