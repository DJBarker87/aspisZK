import Eval14
import After14_26
import EndValue14
import JointValues14
import Half14_0
import Half14_1

namespace V2.Prover14
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.Prover9 V2.Prover10 V2.Prover11 V2.Prover7 V2.Prover8.Witness V2.Compose
open V2.Prover7.Withdrawal (stmt recovered statement master)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.ZK3.Campaign.Seeded.Online hiding body
open V2.Prover12 aspis_core.field.decic f5w24_prover f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
attribute [local irreducible] log proofVec body cert sha256Real Prover9.replayCall Prover9.sumCall
  AtSum V2.Prover12.recorded Opening.batch

theorem terminal : Opening.sum27 = Opening.terminalValue Opening.wide27 := by
  rw [Eval.after26,Eval.semantic_sumcheck_ok,Eval.evalF_terminalAtNat]

theorem semantic (lib : Pinned11) : Opening.Semantic lib :=
  Opening.semantic_of_rows lib (Opening.rows terminal)

theorem coefficients : joint_base_g openings9 Opening.batch Poly.proj.circle = .ok (.Ok Poly.merged) ∧
    Poly.Halves := ⟨Opening.joint,Opening.low_ok,Opening.high_ok⟩

theorem prefix_checked (lib : Pinned11) (h : Seeds.Interior) :
    @Poly.Prepared (real h) Opening.batch :=
  Opening.prepared lib (semantic lib) h

theorem numbers (lib : Pinned11) (h : Seeds.Interior) :
    ∃ rel query, @Arithmetic (real h) recorded rel query ∧
      @Prover9.rounds (real h) recorded rel query = cert :=
  real_certificate h Opening.batch (prefix_checked lib h) coefficients.1 coefficients.2

theorem finish_recorded (lib : Pinned11) (h : Seeds.Interior) :
    build_certificate_and_hints_f5 Opening.realHash stmt (Vec.deref recorded.buf) () =
      Result.ok (.Ok proofVec) := by
  obtain ⟨r,q,arith,six⟩ := numbers lib h
  obtain ⟨out,run,wire⟩ := @Prover9.certificate (real h) (old lib) recorded pre ord can r q arith
  rw [six] at wire
  have e : out = proofVec := by
    unfold proofVec
    apply V2.Prover8.Witness.unique recorded_len.le
    exact wire
  rw [e] at run
  exact run

#print axioms terminal
#print axioms semantic
#print axioms coefficients
#print axioms prefix_checked
#print axioms numbers
#print axioms finish_recorded
end
end V2.Prover14
