import CompilerRowClient28a
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

theorem cap28 : prover.ATTEMPT_CAP = 8#usize := by
  unfold prover.ATTEMPT_CAP
  rfl

/-- One step of the emitted bounded recursion `retry_attempt` (src/prover.rs:949-968) on a returned `Ok`: the attempt
index is below the cap, the provider returned `Ok`, and either the attempt wrapper returned `Ok` (the loop stops) or it
returned `Rejected` and the recursion at `k + 1` returned the same `Ok`.  Every other error aborts with `Err`. -/
theorem retry_step28 {H P S C : Type} (dg : aspis_core.digest.Digest32 H) (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (ns : S) (prov : P) (k : Std.Usize) (ck : C)
    (r : prover.RetriedProof) (ns' : S) (prov' : P) (ck' : C)
    (h : prover.retry_attempt dg pr st chk pub compiled variant hash ns prov k ck
      = ok (core.result.Result.Ok r, ns', prov', ck')) :
    k.val < 8 ∧ ∃ (val : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (prov1 : P),
      (∃ pa, prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash val ns ck
          = ok (core.result.Result.Ok pa, ns', ck')) ∨
      (∃ (ns1 : S) (ck1 : C),
        prover.prove_masked_attempt_timed_with_digest dg st chk pub compiled variant hash val ns ck
          = ok (core.result.Result.Err verifier.Error.Rejected, ns1, ck1) ∧
        prover.retry_attempt dg pr st chk pub compiled variant hash ns1 prov1 (Usize.wrapping_add k 1#usize) ck1
          = ok (core.result.Result.Ok r, ns', prov', ck')) := by
  unfold prover.retry_attempt at h
  rw [cap28] at h
  split at h
  · exfalso
    cases Result.ok_injective h
  · rename_i hk
    have hk' : k.val < 8 := by
      by_contra hc
      exact hk (by scalar_tac)
    refine ⟨hk', ?_⟩
    obtain ⟨⟨r0, prov1⟩, hr0, h⟩ := I1.bind_returns _ _ _ h
    tryc r0 val
    obtain ⟨⟨r1, ns1, ck1⟩, hr1, h⟩ := I1.bind_returns _ _ _ h
    refine ⟨val, prov1, ?_⟩
    rcases r1 with p | e
    · left
      obtain ⟨proof, audit⟩ := p
      obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
      have e := Result.ok_injective h
      obtain ⟨_, e2⟩ := Prod.mk.inj e
      obtain ⟨e3, e4⟩ := Prod.mk.inj e2
      obtain ⟨e5, e6⟩ := Prod.mk.inj e4
      subst e3 e5 e6
      exact ⟨(proof, audit), hr1⟩
    · right
      cases e <;> try (exfalso; simp at h; done)
      obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
      have hi' : Usize.wrapping_add k 1#usize = i := Result.ok_injective hi
      subst hi'
      exact ⟨ns1, ck1, hr1, h⟩

end I3
