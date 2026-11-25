import CompilerRowWire27i
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- The attempt wrapper `prove_masked_attempt_timed_with_digest` (src/prover.rs:246-259) returned `Ok`: then it handed
the SAME `public`, `compiled`, `variant`, `hash` and `attempt` to `prove_masked_with_attempt`, whose result is its own
result.  The context and binding are computed from the public bytes (not constrained here). -/
theorem attempt_ok28 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) (chk : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (ns : T2) (ck : C) (ns' : T2) (ck' : C) (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit)
    (h : prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash attempt ns ck
      = ok (core.result.Result.Ok pa, ns', ck')) :
    ∃ context binding, prover.prove_masked_with_attempt dg chk st pub compiled variant hash context binding attempt
      ns ck = ok (core.result.Result.Ok pa, ns', ck') := by
  unfold prover.prove_masked_attempt_timed_with_digest at h
  bn r hr
  bn r1 hr1
  tryc r1 val
  repeat
    try dsimp only at h
    peel_bind h
  exact ⟨_, _, h⟩

#print axioms attempt_ok28
end I3
