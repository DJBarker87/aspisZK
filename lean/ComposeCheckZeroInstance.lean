import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot
open ComposeArithmetic18P ComposeArithmetic22P ComposeArithmetic23P ComposeArithmetic25P
open LinkModel PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

section Instance
variable (pivot : Fin 10 → Bool) {F E : Type} [Field F] [Field E]
  (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base)
  (rep : _root_.Equiv PVSim.Causal.Q4 F) (ext : _root_.Equiv PVSim.Causal.E5 E) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
  (allocateWeights : OpeningMaterial21 → E5 → Bool)
  (allocateEvaluation : Vector5 256 → Bool)

/-- At the actual instance callback, a constant false environment returns none. -/
theorem instance_weights_false (m : OpeningMaterial21) (k : E5) :
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => false) allocateEvaluation).arith5.weights m k =
      none := rfl

theorem instance_evaluation_false (q : Vector5 256) :
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights (fun _ => false)).arith5.evaluate q =
      none := rfl

/-- The explicitly added premise suffices at every material, independently of validity. -/
theorem instance_allocations_total
    (total_added : allocation_total_added allocateWeights allocateEvaluation)
    (m : OpeningMaterial21) (k : E5) (q : Vector5 256) :
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation).arith5.weights m k ≠ none ∧
    (instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation).arith5.evaluate q ≠ none := by
  simp only [instance23, arithmetic523, total_added.1 m k, total_added.2 q, ite_true,
    ne_eq, reduceCtorEq, not_false_eq_true, and_self]

/-- The native-model helper itself has no publicError constructor. Defensive
finishAttempt21 defaults are a separate reachability obligation. -/
theorem helper_public_impossible23 (lambda chi : Q4) :
    helper23 pivot g layout rep pre index variant lambda chi ≠ .error .publicError := by
  unfold helper23
  split <;> (intro h; cases h)

/-- The model helper's successful raw list has the fixed height. -/
theorem helper_raw_length23 (lambda chi : Q4) (raw : List Q4)
    (ok : helper23 pivot g layout rep pre index variant lambda chi = .ok raw) :
    raw.length = 1024 := by
  unfold helper23 at ok
  split at ok
  · have he := (Except.ok.inj ok).symm
    rw [he]
    simp only [List.length_ofFn]
  · cases ok

end Instance
#print axioms instance_weights_false
#print axioms instance_evaluation_false
#print axioms instance_allocations_total
#print axioms helper_public_impossible23
#print axioms helper_raw_length23
end PTOP.ComposeCheckZero
end
