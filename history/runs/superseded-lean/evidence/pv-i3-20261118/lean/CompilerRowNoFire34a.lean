import CompilerRowWire27cm
import I3SumcheckClaim
import I3LastTerminalCheck
import I3ProveRoundTail
import I3SumcheckHonest
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The loop-state invariant of the emitted `prove_sumcheck` loop in REACHED form: it does not assume that any later
call succeeds.  The running-sum identity of round `r < 10` is stated conditionally on the round's own oracle call
returning `Ok` (a fact that holds whenever the loop is at the round's check), and the terminal identity at round 10 is
unconditional.  The round polynomial is the abstract `P` (instantiated by `roundOracleTerm` in the theorems). -/
def SumInv34 {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (P : (Nat → QM31Exact) → U32 → Polynomial QM31Exact)
    (point : Array aspis_core.field.QM31 10#usize) (running : aspis_core.field.QM31) (round : U32) : Prop :=
  round.val ≤ 10 ∧ (∀ q ∈ point.val, CanonQM31 q) ∧ CanonQM31 running ∧
  (round.val < 10 → ∀ pointOut values captureOut,
    host_sumcheck.round_values (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error digest fn commit) point round
      (columns,self,c,eta,coefficients)=ok (.Ok values,pointOut,captureOut) →
    absQM31 running=(P (fun i => absQM31 point[i]!) round).eval 0+(P (fun i => absQM31 point[i]!) round).eval 1) ∧
  (round.val = 10 → ∃ base : Nat → QM31Exact,
    (∀ i, i < 10 → (selectorLine base 9 i).eval (absQM31 point[9]!)=absQM31 point[i]!) ∧
    absQM31 running=(P base 9#u32).eval (absQM31 point[9]!))

/-- The tail of a proved round returns the oracle it was given. -/
theorem tail_oracle34 {H F : Type} (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (transcript : r1_wire.SemanticTranscript H) (output : alloc.vec.Vec U8)
    (point : Array aspis_core.field.QM31 10#usize) (round : U32) (oracle : F)
    (polynomial : Array aspis_core.field.QM31 28#usize)
    (r : core.result.Result aspis_core.field.QM31 r1_wire.Error) (t : r1_wire.SemanticTranscript H)
    (o : alloc.vec.Vec U8) (p : Array aspis_core.field.QM31 10#usize) (or1 : F)
    (h : nativeProveRoundTail digest inst transcript output point round oracle polynomial = ok (r, t, o, p, or1)) :
    or1 = oracle := by
  unfold nativeProveRoundTail at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bytes, hbytes, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨record, hrec, h⟩ := I1.bind_returns _ _ _ h
  rcases record with wire | e
  · obtain ⟨⟨r2, t1⟩, hs, h⟩ := I1.bind_returns _ _ _ h
    rcases r2 with challenge | e2
    · obtain ⟨point1, hp1, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨checked, hck, h⟩ := I1.bind_returns _ _ _ h
      rcases checked with u | e3
      · obtain ⟨output1, ho1, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨q, hq, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨value, hv, h⟩ := I1.bind_returns _ _ _ h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact e.2.2.2.2.symm
      · have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact e.2.2.2.2.symm
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact e.2.2.2.2.symm
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact e.2.2.2.2.symm

#print axioms tail_oracle34
end I3
