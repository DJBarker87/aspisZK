import CompilerRowWire27f
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The successful private-transfer compile entry produces a `PrivateTransfer` trace (the forest public it builds
carries `recipient_commitment := some ..`). -/
theorem transfer_variant27 p w ctx s (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    c.trace.variant = PoolV1PairTraceVariantV1.PrivateTransfer := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | (have hv := I2.compile_variant12 _ _ _ _ _ _ _ _ h
       simpa only [core.option.Option.is_some,Option.isSome,↓reduceIte] using hv)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

/-- The successful withdrawal compile entry produces a `Withdrawal` trace (`recipient_commitment := none`). -/
theorem withdrawal_variant27 p w ctx s (c : I1.Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    c.trace.variant = PoolV1PairTraceVariantV1.Withdrawal := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | (have hv := I2.compile_variant12 _ _ _ _ _ _ _ _ h
       simpa only [core.option.Option.is_some,Option.isSome,Bool.false_eq_true,↓reduceIte] using hv)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

/-- INPUT-VALIDITY antecedent of the prove entry (NOT derivable from the emitted code, see the report):
`prove_masked_with_attempt` / `prove_for_publication` take the typed public statement `pub` and the compilation
`compiled` as independent arguments (src/prover.rs:282, src/RealR1_publication.rs:49 "The caller must bind `public`
to `compiled.public_statement`"); the only emitted check ties the transitions (`compiled.public_statement =
pub.transition()`, host_semantic.rs:467), which does not mention the variant.  The binding: `compiled` was produced by
the compile entry of the same kind and from the same typed public as `pub`. -/
def CallerBound27 (pub : r0.Public) (compiled : I1.Compilation) : Prop :=
  (∃ p w ctx s t, compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled) ∧
      pub = r0.Public.Transfer p t) ∨
  (∃ p w ctx s t, compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled) ∧
      pub = r0.Public.Withdrawal p t)

theorem callerbound_storage27 (pub : r0.Public) (c : I1.Compilation) (h : CallerBound27 pub c) :
    I2.CompilationStorage c := by
  rcases h with ⟨p,w,ctx,s,t,he,_⟩ | ⟨p,w,ctx,s,t,he,_⟩
  · exact I2.transfer_storage p w ctx s c he
  · exact I2.withdrawal_storage p w ctx s c he

/-- Variant join: the compiled trace's variant matches the variant of the terminal's semantic public statement built
from the same typed public (`Public.semantic`). -/
theorem callerbound_variant27 (pub : r0.Public) (c : I1.Compilation) (h : CallerBound27 pub c)
    (sp : SemanticPublic) (hsp : r0.Public.semantic pub = ok sp) :
    VariantEq25 c.trace.variant (copyVariantModel sp.variant) := by
  rcases h with ⟨p,w,ctx,s,t,he,hp⟩ | ⟨p,w,ctx,s,t,he,hp⟩
  · subst hp
    have hv := transfer_variant27 p w ctx s c he
    unfold r0.Public.semantic at hsp
    simp only [] at hsp
    unfold private_public at hsp
    have e := Result.ok_injective hsp
    subst e
    exact Or.inl ⟨hv, rfl⟩
  · subst hp
    have hv := withdrawal_variant27 p w ctx s c he
    unfold r0.Public.semantic at hsp
    simp only [] at hsp
    unfold withdrawal_public at hsp
    have e := Result.ok_injective hsp
    subst e
    exact Or.inr ⟨hv, rfl⟩

#print axioms transfer_variant27
#print axioms withdrawal_variant27
#print axioms callerbound_storage27
#print axioms callerbound_variant27
end I3
