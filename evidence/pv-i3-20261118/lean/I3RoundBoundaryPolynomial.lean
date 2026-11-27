import I3ProveRoundTail
import I3RoundPolynomial
import I3DefaultReadCoherence
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem prove_round_polynomial_boundary {H F : Type} (platform : I1.PlatformWord64)
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point point1 : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle oracle1 : F)
    (running boundary : aspis_core.field.QM31) (samples coefficients : Array aspis_core.field.QM31 28#usize)
    (cs : ∀ q ∈ samples.val, CanonQM31 q) (cr : CanonQM31 running)
    (p : Polynomial QM31Exact) (dp : p.natDegree < 28)
    (es : ∀ j : Fin 28, absQM31 samples[j.val]! =p.eval (j.val : QM31Exact))
    (er : absQM31 running=p.eval 0+p.eval 1)
    (hs : host_sumcheck.round_values inst point round oracle=ok (.Ok samples,point1,oracle1))
    (hi : host_sumcheck.interpolate samples=ok coefficients)
    (hb : aspis_core.state_only_sumcheck.state_only_boundary_sum coefficients=ok boundary) :
    qpoly coefficients=p ∧ boundary=running ∧
      host_sumcheck.prove_round digest inst transcript output point running round oracle=
        nativeProveRoundTail digest inst transcript output point1 round oracle1 coefficients := by
  have eq := interpolate_exact platform samples coefficients cs hi p dp (by simpa only [qm31_get_coherent] using es)
  obtain ⟨cb,eb⟩ := boundary_sum_exact coefficients boundary hb
  rw [eq] at eb
  have en := qm31_decode_injective boundary running cb cr (eb.trans er.symm)
  refine ⟨eq,en,?_⟩
  apply prove_round_after_boundary digest inst transcript output point point1 round oracle oracle1 running samples coefficients hs hi
  simpa only [en] using hb

#print axioms prove_round_polynomial_boundary
end I3
