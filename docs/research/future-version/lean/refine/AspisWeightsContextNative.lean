import AspisWeightsContextReaders
import AspisWeightsPreparedInputs

set_option autoImplicit false
namespace AspisRefine.Join
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisRefine.Relation
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open RecordedBinaryExperimentBin (SourceInputs)
noncomputable section

/-- Every successful wide_view constructs S2, on its whole emitted domain. -/
theorem weights_wide_view_s2 (proof semantic y1 : Slice U8) (v : verifier.View)
    (h : verifier.candidate.wide_view proof semantic y1 = .ok (.Ok v)) :
    v.variant = transport.Variant.S2 := by
  unfold verifier.candidate.wide_view at h
  obtain ⟨i,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨s,_,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨o,_,h⟩ := bind_ok_inv _ _ _ h
  cases o with
  | none => have he := Result.ok_injective h; cases he
  | some inactive =>
    obtain ⟨i2,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i3,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s2,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨a,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i4,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s3,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i5,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s4,_,h⟩ := bind_ok_inv _ _ _ h
    have he := Result.ok_injective h
    cases he
    rfl

/-- Success of the actual packed prepare reaches the semantic and Prepared
producers. No header/scan admission or external behaviour contract is needed
for this control-flow projection. -/
theorem weights_prepare_native (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (p : verifier.Prepared) (g : G)
    (h : verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g)) :
    ∃ (v : verifier.View) (sem : r1_semantic.Verified Unit),
      v.variant = transport.Variant.S2 ∧
      r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Ok sem) ∧
      verifier.Prepared.new (dig H) sem v ()
        (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g) := by
  rw [Parser.prepare_packed_stages] at h
  obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err e => have he := Result.ok_injective h; cases he
  | Ok scratch =>
    unfold Parser.preparePackedBufferRun at h
    simp only [uncurry] at h
    obtain ⟨⟨s,back⟩,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨⟨semantic,y1⟩,splitback⟩,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨i3,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨s1,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨⟨r2,semantic1⟩,_,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [uncurry] at h
    cases r2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verifier.Error.Insts.CoreConvertFromCodecError,
        verifier.Error.Insts.CoreConvertFromCodecError.from,
        core.convert.FromSame] at h
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry] at h
      obtain ⟨i4,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨s2,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨⟨r3,y11⟩,_,h⟩ := bind_ok_inv _ _ _ h
      dsimp only [uncurry] at h
      cases r3 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verifier.Error.Insts.CoreConvertFromCodecError,
        verifier.Error.Insts.CoreConvertFromCodecError.from,
        core.convert.FromSame] at h
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry] at h
        obtain ⟨s4,_,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨s5,_,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r4,hv,h⟩ := bind_ok_inv _ _ _ h
        cases r4 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        verifier.Error.Insts.CoreConvertFromCodecError,
        verifier.Error.Insts.CoreConvertFromCodecError.from,
        core.convert.FromSame] at h
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,uncurry] at h
          unfold Parser.preparePackedView at h
          obtain ⟨r5,hs,h⟩ := bind_ok_inv _ _ _ h
          cases r5 with
          | Err e => simp [core.result.Result.map_err,
              verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError,
              verifier.candidate.one_tx.prepare_packed.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at h
          | Ok sem =>
            refine ⟨v,sem,weights_wide_view_s2 proof s4 s5 v hv,hs,?_⟩
            simpa only [core.result.Result.map_err,bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch,verifier.candidate.one_tx.Hook.note] using h

/-- Three native caller obligations discharged under the exact Context guard. -/
theorem weights_context_native_inputs
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : G)
    (q : Fin 22 → Fin 262144) (i : SourceInputs)
    (ctx : Context D X pub proof H mpub parsed p g q i) :
    p.variant = transport.Variant.S2 ∧ CanonE p.kappa ∧
      ∀ j, CanonE (arrayAt p.alpha j) := by
  obtain ⟨v,sem,hv,_,hp⟩ := weights_prepare_native pub proof H p g ctx.2.2.1
  obtain ⟨ev,_,_,ck,ca⟩ := weights_prepared_native_inputs H sem v _ g p hp
  exact ⟨ev.trans hv,ck,ca⟩

#print axioms weights_wide_view_s2
#print axioms weights_prepare_native
#print axioms weights_context_native_inputs
end
end AspisRefine.Join
