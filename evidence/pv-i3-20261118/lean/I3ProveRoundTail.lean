import I3QM31Equality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def nativeProveRoundTail {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle : F)
    (polynomial : Array aspis_core.field.QM31 28#usize) :
    Result ((core.result.Result aspis_core.field.QM31 r1_wire.Error) × r1_wire.SemanticTranscript H ×
      alloc.vec.Vec U8 × (Array aspis_core.field.QM31 10#usize) × F) := do
  let tag := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
  let a ← host_sumcheck.wide_values polynomial
  let bytes ← r1_wire.encode_value_slice (Array.to_slice a)
  let record ← r1_wire.record tag (alloc.vec.Vec.deref bytes)
  match record with
  | .Err e => ok (.Err e,transcript,output,point,oracle)
  | .Ok wire =>
    let (r,transcript1) ← r1_wire.SemanticTranscript.semantic digest transcript tag (alloc.vec.Vec.deref wire)
    match r with
    | .Err e => ok (.Err e,transcript1,output,point,oracle)
    | .Ok challenge =>
      let point1 ← Array.update point (UScalar.cast .Usize round) challenge
      let checked ← prover.check_extra_mask_challenges round point1
      match checked with
      | .Err e => ok (.Err e,transcript1,output,point1,oracle)
      | .Ok _ =>
        let output1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output (alloc.vec.Vec.deref wire)
        let q ← Array.index_usize point1 (UScalar.cast .Usize round)
        let value ← aspis_core.state_only_sumcheck.evaluate_state_only_polynomial polynomial q
        ok (.Ok value,transcript1,output1,point1,oracle)

theorem prove_round_after_boundary {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point point1 : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle oracle1 : F)
    (running : aspis_core.field.QM31) (samples polynomial : Array aspis_core.field.QM31 28#usize)
    (hs : host_sumcheck.round_values inst point round oracle=ok (.Ok samples,point1,oracle1))
    (hi : host_sumcheck.interpolate samples=ok polynomial)
    (hb : aspis_core.state_only_sumcheck.state_only_boundary_sum polynomial=ok running) :
    host_sumcheck.prove_round digest inst transcript output point running round oracle=
      nativeProveRoundTail digest inst transcript output point1 round oracle1 polynomial := by
  simp only [host_sumcheck.prove_round,hs,hi,hb,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,qm31_ne_self,Bool.false_eq_true,ite_false,lift]
  unfold nativeProveRoundTail
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
    Aeneas.Std.uncurry,bind_tc_eq,bind_ok]
  apply congrArg (Std.bind _)
  funext wide
  apply congrArg (Std.bind _)
  funext bytes
  apply congrArg (Std.bind _)
  funext record
  cases record with
  | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
  | Ok wire =>
    simp only [bind_tc_eq,bind_ok]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨r,transcript1⟩
    cases r with
    | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
    | Ok challenge =>
      simp only [Aeneas.Std.uncurry,bind_tc_eq,bind_ok]
      apply congrArg (Std.bind _)
      funext point2
      apply congrArg (Std.bind _)
      funext checked
      cases checked with
      | Err e => simp [bind_tc_eq,bind_ok,core.convert.FromSame.from]
      | Ok unit => simp only [bind_tc_eq,bind_ok]

#print axioms prove_round_after_boundary
end I3
