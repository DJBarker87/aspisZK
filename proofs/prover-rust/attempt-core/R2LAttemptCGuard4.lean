import R2LAttemptCInactive
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Three rank decisions in source order. False short-circuits; failure at a
reached computation is propagated rather than converted to false. -/
def guard4RankGate (padding aggregate semantic : Result Bool) : Result Bool := do
  let a ← padding
  if a then
    let b ← aggregate
    if b then semantic else ok false
  else ok false

theorem guard4_rank_values (padding aggregate semantic : Bool) :
    guard4RankGate (ok padding) (ok aggregate) (ok semantic) =
      ok (padding && aggregate && semantic) := by
  cases padding <;> cases aggregate <;> cases semantic <;> simp [guard4RankGate]

theorem guard4_padding_failure (error : Error) (aggregate semantic : Result Bool) :
    guard4RankGate (.fail error) aggregate semantic = .fail error := by
  simp only [guard4RankGate, bind_fail]

theorem guard4_aggregate_failure (error : Error) (semantic : Result Bool) :
    guard4RankGate (ok true) (.fail error) semantic = .fail error := by
  simp only [guard4RankGate, bind_ok, ite_true, bind_fail]

theorem guard4_semantic_failure (error : Error) :
    guard4RankGate (ok true) (ok true) (.fail error) = .fail error := by
  simp only [guard4RankGate, bind_ok, ite_true]

/-- Source boundary specification with an explicit bit predicate and lazy
rank gates. Layout and query Rust errors are local false results here. They
remain different from an Aeneas failure of any reached computation. -/
def guard4Program (w : weights.Weights) (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) : Result Bool := do
  let masks ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
  match masks with
  | .Err _ => ok false
  | .Ok active =>
    if (active[0]! &&& 1#u16) = 0#u16 then do
      let raw ← prover.guard_weight_columns zeroGuardRaw w 7#usize
      let (queryResult, raw1) ← prover.guard_query_columns raw alpha queries
      match queryResult with
      | .Err _ => ok false
      | .Ok _ =>
        guard4RankGate
          (prover.guard4.padding_rank raw1 active)
          (prover.guard4.aggregate_rank raw1 active w publicWeights alpha0 alpha1 queries)
          (prover.guard4.semantic_rank raw1 alpha active gamma)
    else ok false

theorem guard4_check_inner_spec (w : weights.Weights)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    prover.guard4.check_inner w alpha publicWeights gamma alpha0 alpha1 queries =
      guard4Program w alpha publicWeights gamma alpha0 alpha1 queries := by
  unfold prover.guard4.check_inner guard4Program
  apply congrArg (fun f =>
    aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 >>= f)
  funext masks
  cases masks with
  | Err e => rfl
  | Ok active =>
    dsimp! only
    rw [guard4_inactive_zero, bind_ok]
    simp only [decide_eq_true_eq]
    split
    · apply congrArg (fun f => prover.guard_weight_columns zeroGuardRaw w 7#usize >>= f)
      funext raw
      apply congrArg (fun f => prover.guard_query_columns raw alpha queries >>= f)
      funext pair
      rcases pair with ⟨r, raw1⟩
      cases r <;> rfl
    · rfl

theorem guard4_check_spec (w : weights.Weights)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (publicWeights : Slice aspis_core.field.wide_exact.WideExact)
    (gamma alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize) :
    prover.guard4.check w alpha publicWeights gamma alpha0 alpha1 queries =
      guard4Program w alpha publicWeights gamma alpha0 alpha1 queries := by
  exact guard4_check_inner_spec w alpha publicWeights gamma alpha0 alpha1 queries

#print axioms guard4_rank_values
#print axioms guard4_padding_failure
#print axioms guard4_aggregate_failure
#print axioms guard4_semantic_failure
#print axioms guard4_check_inner_spec
#print axioms guard4_check_spec
end PTOP.R2L.C
end
