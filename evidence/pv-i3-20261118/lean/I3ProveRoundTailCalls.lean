import I3ProveRoundTail
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem prove_round_tail_calls {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript transcriptOut : r1_wire.SemanticTranscript H) (output outputOut : alloc.vec.Vec U8)
    (point pointOut : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle oracleOut : F)
    (coefficients : Array aspis_core.field.QM31 28#usize) (out : aspis_core.field.QM31)
    (success : nativeProveRoundTail digest inst transcript output point round oracle coefficients=
      ok (.Ok out,transcriptOut,outputOut,pointOut,oracleOut)) :
    ∃ wide bytes wire challenge q,
      host_sumcheck.wide_values coefficients=ok wide ∧
      r1_wire.encode_value_slice (Array.to_slice wide)=ok bytes ∧
      r1_wire.record (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) (alloc.vec.Vec.deref bytes)=ok (.Ok wire) ∧
      r1_wire.SemanticTranscript.semantic digest transcript (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
        (alloc.vec.Vec.deref wire)=ok (.Ok challenge,transcriptOut) ∧
      Array.update point (UScalar.cast .Usize round) challenge=ok pointOut ∧
      prover.check_extra_mask_challenges round pointOut=ok (.Ok ()) ∧
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output (alloc.vec.Vec.deref wire)=ok outputOut ∧
      Array.index_usize pointOut (UScalar.cast .Usize round)=ok q ∧
      aspis_core.state_only_sumcheck.evaluate_state_only_polynomial coefficients q=ok out ∧ oracleOut=oracle := by
  unfold nativeProveRoundTail at success
  obtain ⟨wide,hw,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨bytes,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨record,hr,success⟩ := I1.bind_returns _ _ _ success
  cases record with
  | Err e => simp only [Result.ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at success
  | Ok wire =>
    obtain ⟨⟨r,tr⟩,ht,success⟩ := I1.bind_returns _ _ _ success
    simp only [Aeneas.Std.uncurry] at success
    cases r with
    | Err e => simp only [Result.ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at success
    | Ok challenge =>
      obtain ⟨point1,hp,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨checked,hchecked,success⟩ := I1.bind_returns _ _ _ success
      cases checked with
      | Err e => simp only [Result.ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at success
      | Ok unit =>
        cases unit
        obtain ⟨output1,ho,success⟩ := I1.bind_returns _ _ _ success
        obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
        obtain ⟨value,hv,success⟩ := I1.bind_returns _ _ _ success
        have he := Result.ok_injective success
        simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at he
        rcases he with ⟨ev,et,eo,ep,eoracle⟩
        exact ⟨wide,bytes,wire,challenge,q,hw,hb,hr,by simpa only [et] using ht,
          by simpa only [ep] using hp,by simpa only [ep] using hchecked,by simpa only [eo] using ho,
          by simpa only [ep] using hq,by simpa only [ev] using hv,eoracle.symm⟩

#print axioms prove_round_tail_calls
end I3
