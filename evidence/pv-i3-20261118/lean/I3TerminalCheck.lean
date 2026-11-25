import I3QM31Equality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem terminal_check_succeeds {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize) (running value : aspis_core.field.QM31)
    (round : U32) (oracle oracleOut : F) (hr : ¬round < 10#u32)
    (cr : CanonQM31 running) (cv : CanonQM31 value) (he : absQM31 value=absQM31 running)
    (hcall : inst.call_mut oracle point=ok (.Ok value,oracleOut)) :
    host_sumcheck.prove_sumcheck_loop.body digest inst transcript output oracle point running round=
      ok (.done (.Ok (point,running),transcript,output)) := by
  simp only [host_sumcheck.prove_sumcheck_loop.body,if_neg hr,hcall,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
    qm31_ne_decode_false value running cv cr he,Bool.false_eq_true,ite_false]

#print axioms terminal_check_succeeds
end I3
