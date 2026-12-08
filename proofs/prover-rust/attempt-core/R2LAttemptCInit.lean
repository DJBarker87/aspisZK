import R2LAttemptTranscriptRecords

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The literal ordinary-transcript domain, kept separate from the semantic domain. -/
def transcriptDomain : Slice U8 := Array.to_slice (Array.make 29#usize [
  85#u8, 78#u8, 80#u8, 82#u8, 79#u8, 86#u8, 69#u8, 68#u8, 58#u8, 82#u8,
  49#u8, 58#u8, 80#u8, 82#u8, 73#u8, 86#u8, 65#u8, 84#u8, 69#u8, 45#u8,
  83#u8, 65#u8, 76#u8, 84#u8, 69#u8, 68#u8, 58#u8, 80#u8, 51#u8])

def transcriptInitFrame (state : Array U8 32#usize) (tag : U8) : Slice (Slice U8) :=
  Array.to_slice (Array.make 3#usize [transcriptDomain,
    Array.to_slice (Array.make 1#usize [tag]), Array.to_slice state])

/-- One initial read, preserving failures of tag computation and the digest. -/
theorem transcript_new_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (state : Array U8 32#usize) (variant : transport.Variant) :
    transcript.Transcript.new dg hash state variant = (do
      let tag ← transport.Variant.tag variant
      let digest ← dg.digest hash (transcriptInitFrame state tag)
      ok { state := digest, hash : transcript.Transcript H }) := by
  simp only [transcript.Transcript.new, transcriptInitFrame, transcriptDomain,
    lift, bind_ok]

theorem transcript_resume_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (state : Array U8 32#usize) :
    transcript.Transcript.resume dg hash state = ok { state, hash } := by rfl

/-- Scalar-k keeps its canonicalization computation: it can fail before the
trace hook even though the hook itself is definitionally inert. -/
theorem transcript_scalar_k_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (self : transcript.Transcript H) (row : U8) (payload : Slice U8) :
    transcript.Transcript.scalar_k dg self row payload = (do
      let (block, self1) ← transcript.Transcript.block dg self row payload
      let q ← sampler.qm31_sample block
      let _ ← aspis_core.field.wide_exact.WideExact.from_qm31 q
      ok (q, self1)) := by
  simp only [transcript.Transcript.scalar_k, trace.value, lift, bind_ok]

/-- Semantic initializer's exact five chunks. Checked length is encoded as U32;
the root is a separate chunk, including when its bytes equal another chunk. -/
def semanticInitFrame (publicBytes : Slice U8) (root : Array U8 32#usize)
    (length : U32) : Slice (Slice U8) :=
  Array.to_slice (Array.make 5#usize [r1_wire.DOMAIN,
    Array.to_slice (Array.make 1#usize [0#u8]),
    Array.to_slice (core.num.U32.to_le_bytes length), publicBytes, Array.to_slice root])

theorem semantic_new_error_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (c : r1_wire.SemanticTranscript.new.closure H)
    (error : core.num.error.TryFromIntError) :
    r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once
      dg c error = ok r1_wire.Error.Public := by rfl

theorem semantic_new_error_instance_spec {H : Type} (dg : aspis_core.digest.Digest32 H) :
    (r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError dg).call_once =
      fun _ _ => ok r1_wire.Error.Public := by rfl

/-- Pure continuation isolates the Rust conversion error from all read effects. -/
theorem semantic_new_continue {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (publicBytes : Slice U8) (root : Array U8 32#usize)
    (converted : core.result.Result U32 core.num.error.TryFromIntError) :
    (do
      let r ← core.result.Result.map_err
        (r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError dg)
        converted ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue length => do
        let digest ← dg.digest hash (semanticInitFrame publicBytes root length)
        ok (core.result.Result.Ok { state := digest, hash, next_row := 0#u8 : r1_wire.SemanticTranscript H })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (r1_wire.SemanticTranscript H) (core.convert.FromSame r1_wire.Error) residual) =
    (match converted with
     | .Err _ => ok (.Err r1_wire.Error.Public)
     | .Ok length => do
       let digest ← dg.digest hash (semanticInitFrame publicBytes root length)
       ok (.Ok { state := digest, hash, next_row := 0#u8 })) := by
  cases converted <;> simp only [core.result.Result.map_err,
    r1_wire.SemanticTranscript.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError,
    semantic_new_error_spec, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_eq, bind_ok]

/-- Complete initializer equation, with length-conversion and digest errors.
Length refusal has no read. No arbitrary successful length-conversion row is assumed. -/
theorem semantic_new_spec {H : Type} (dg : aspis_core.digest.Digest32 H)
    (hash : H) (publicBytes : Slice U8) (root : Array U8 32#usize) :
    r1_wire.SemanticTranscript.new dg hash publicBytes root = (do
      let converted ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len publicBytes)
      match converted with
      | .Err _ => ok (.Err r1_wire.Error.Public)
      | .Ok length => do
        let digest ← dg.digest hash (semanticInitFrame publicBytes root length)
        ok (.Ok { state := digest, hash, next_row := 0#u8 })) := by
  unfold r1_wire.SemanticTranscript.new
  simp only [lift, bind_ok]
  apply congrArg (fun f => core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len publicBytes) >>= f)
  funext converted
  exact semantic_new_continue dg hash publicBytes root converted

#print axioms transcript_new_spec
#print axioms transcript_resume_spec
#print axioms transcript_scalar_k_spec
#print axioms semantic_new_error_spec
#print axioms semantic_new_error_instance_spec
#print axioms semantic_new_continue
#print axioms semantic_new_spec
end PTOP.R2L.C
end
