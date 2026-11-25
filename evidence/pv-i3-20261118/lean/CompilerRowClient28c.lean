import CompilerRowClient28b
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- Some attempt of the call entered `prove_masked_with_attempt` with the call's own `pub`, `compiled`, `variant` and
`hash`, and that function returned `Ok`.  This is the per-execution antecedent of `copy_summand_zero27`, stated at the
level of the client call. -/
def AttemptRan28 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2) (pub : r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) : Prop :=
  ∃ (a : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (ns1 : T2) (ck1 : C)
    (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit) (ns2 : T2) (ck2 : C)
    (ctx : aspis_core.state_only_hiding.StateOnlyHidingContext) (binding : Array Std.U8 32#usize),
    prover.prove_masked_with_attempt dg chk st pub compiled variant hash ctx binding a ns1 ck1
      = ok (core.result.Result.Ok pa, ns2, ck2)

/-- The emitted retry recursion returned `Ok` from index `k`: some attempt reached `prove_masked_with_attempt` and
returned `Ok`, with the same `pub`, `compiled`, `variant`, `hash`. -/
theorem retry_ok28 {H P S C : Type} (dg : aspis_core.digest.Digest32 H) (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) :
    ∀ (n : Nat) (k : Std.Usize) (ns : S) (prov : P) (ck : C) (r : prover.RetriedProof) (ns' : S) (prov' : P) (ck' : C),
      8 - k.val ≤ n →
      prover.retry_attempt dg pr st chk pub compiled variant hash ns prov k ck
        = ok (core.result.Result.Ok r, ns', prov', ck') →
      AttemptRan28 dg chk st pub compiled variant hash := by
  intro n
  induction n with
  | zero =>
    intro k ns prov ck r ns' prov' ck' hn h
    obtain ⟨hk, _⟩ := retry_step28 dg pr st chk pub compiled variant hash ns prov k ck r ns' prov' ck' h
    omega
  | succ n ih =>
    intro k ns prov ck r ns' prov' ck' hn h
    obtain ⟨hk, val, prov1, hcase⟩ := retry_step28 dg pr st chk pub compiled variant hash ns prov k ck r ns' prov' ck' h
    rcases hcase with ⟨pa, hpa⟩ | ⟨ns1, ck1, hrej, hrec⟩
    · obtain ⟨ctx, b, hh⟩ := attempt_ok28 dg st chk pub compiled variant hash val ns ck ns' ck' pa hpa
      exact ⟨val, ns, ck, pa, ns', ck', ctx, b, hh⟩
    · exact ih _ _ _ _ _ _ _ _ (by rw [I1.usize_small_succ k (by omega)]; omega) hrec

/-- The emitted retry entry returned `Ok`: the variant argument is the S2 tag and some attempt ran
`prove_masked_with_attempt` to `Ok` with the entry's own `pub` and `compiled`. -/
theorem retrying_ok28 {H P S C : Type} (dg : aspis_core.digest.Digest32 H) (pr : prover.AttemptSecretsProvider P)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : r0.Public) (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (ns : S) (prov : P) (ck : C)
    (r : prover.RetriedProof) (ns' : S) (prov' : P) (ck' : C)
    (h : prover.prove_masked_retrying_from_timed_with_digest dg pr st chk pub compiled variant hash ns prov ck
      = ok (core.result.Result.Ok r, ns', prov', ck')) :
    variant = transport.Variant.S2 ∧ AttemptRan28 dg chk st pub compiled variant hash := by
  unfold prover.prove_masked_retrying_from_timed_with_digest at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  split at h
  · exfalso
    cases Result.ok_injective h
  · rename_i hnb
    refine ⟨?_, retry_ok28 dg pr st chk pub compiled variant hash 8 0#usize ns prov ck r ns' prov' ck' (by simp) h⟩
    have hb' : b = false := by simpa using hnb
    subst hb'
    cases variant <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq, read_discriminant, transport.Variant.read_discriminant] at hb ⊢

#print axioms retry_ok28
#print axioms retrying_ok28
end I3
