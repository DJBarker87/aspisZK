import I3ProveRoundTailCalls
import I3RoundPointUpdate
import I3RoundPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem prove_round_tail_polynomial {H F : Type} (platform : I1.PlatformWord64)
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript transcriptOut : r1_wire.SemanticTranscript H) (output outputOut : alloc.vec.Vec U8)
    (point pointOut : Array aspis_core.field.QM31 10#usize) (round : U32) (hr : round.val < 10)
    (oracle oracleOut : F) (coefficients : Array aspis_core.field.QM31 28#usize) (out : aspis_core.field.QM31)
    (cp : ∀ q ∈ point.val, CanonQM31 q) (cc : ∀ q ∈ coefficients.val, CanonQM31 q)
    (base : Nat → QM31Exact) (ep : ∀ i, i < round.val → absQM31 point[i]! =base i)
    (p : Polynomial QM31Exact) (hp : qpoly coefficients=p)
    (success : nativeProveRoundTail digest inst transcript output point round oracle coefficients=
      ok (.Ok out,transcriptOut,outputOut,pointOut,oracleOut)) :
    ∃ wire challenge,
      r1_wire.SemanticTranscript.semantic digest transcript (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
        (alloc.vec.Vec.deref wire)=ok (.Ok challenge,transcriptOut) ∧ oracleOut=oracle ∧
      (CanonQM31 challenge → (∀ q ∈ pointOut.val, CanonQM31 q) ∧ CanonQM31 out ∧
        absQM31 out=p.eval (absQM31 challenge) ∧ ∀ i, i ≤ round.val →
          (selectorLine base round.val i).eval (absQM31 challenge)=absQM31 pointOut[i]!) := by
  obtain ⟨wide,bytes,wire,challenge,q,hw,hb,hrecord,hchallenge,hpoint,hguard,houtput,hq,heval,eoracle⟩ :=
    prove_round_tail_calls digest inst transcript transcriptOut output outputOut point pointOut round oracle oracleOut coefficients out success
  refine ⟨wire,challenge,hchallenge,eoracle,?_⟩
  intro cchallenge
  obtain ⟨cpout,epout⟩ := round_point_update platform round hr point pointOut cp base ep challenge cchallenge _ rfl hpoint
  have ei := round_index_word platform round hr
  have eq : q=challenge := (I2.index_read pointOut _ q hq).trans
    (I2.update_read_written point pointOut _ challenge
      (by simpa only [Array.length,Array.property,ei,show (10#usize).val=10 from rfl] using hr) hpoint)
  obtain ⟨co,eo⟩ := evaluate_polynomial_exact platform coefficients challenge out cc cchallenge (by simpa only [eq] using heval)
  exact ⟨cpout,co,by simpa only [hp] using eo,epout⟩

#print axioms prove_round_tail_polynomial
end I3
