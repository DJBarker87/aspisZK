import AspisRR128HiddenHistoryTransport
import AspisRR127HistoryObstruction

set_option autoImplicit false
noncomputable section
namespace AspisV8R19.HiddenHistoryExamples
open MemoizedProgramLaw OracleResampling AspisV8PairedCommitment
open HiddenHistoryObstruction
attribute [local instance] Classical.propDecidable

/-- D consists exactly of the one parent read, with identity answer transport.
Only its hidden-operand byte changes. No baseline coordinate is in D. -/
def substitution (v w : Bool) (i j : Address) (e : Bool ≃ Bool) : Prop :=
  i = parent v false ∧ j = parent w false ∧ e = Equiv.refl Bool

def family (b v : Bool) : Program Address Bool (Bool × List Bool) :=
  .ask (parent v false) fun a => .done (b,[a])

def history (b v : Bool) : Table Address Bool :=
  put (put (fun _ => none) baseline b) leaf v

theorem control (b v w : Bool) :
    ControlOblivious (substitution v w) (family b v) (family b w) := by
  apply ControlOblivious.ask _ _ (Equiv.refl Bool)
  · exact ⟨rfl,rfl,rfl⟩
  · intro a; exact .done _

theorem coverage (b v w : Bool) :
    FreshCoverage (substitution v w) (family b v) (family b w)
      (history b v) (history b w) := by
  apply FreshCoverage.fresh _ _ (Equiv.refl Bool)
  · exact ⟨rfl,rfl,rfl⟩
  · simp [history,put,parent,baseline,leaf]
  · simp [history,put,parent,baseline,leaf]
  · intro a; exact .done _ _ _

/-- Nonempty satisfier, conditional on EACH actual retained adversarial answer,
with the honest leaf already in the full table; no baseline repair. -/
theorem satisfier (b : Bool) (f : (Bool × List Bool) → Bool → ℚ) :
    mean (fun v => lazyMean (family b v) (history b v) (fun r => f r.2 v)) =
    mean (fun v => mean (fun w =>
      lazyMean (family b v) (history b v) (fun r => f r.2 w))) :=
  HiddenHistoryTransport substitution (family b) (history b) (control b) (coverage b) f

theorem baseline_unchanged (b v a : Bool) :
    put (history b v) (parent v false) a baseline = some b := by
  simp [history,put,parent,baseline,leaf]

/-- Round127's post-leaf continuations, with the private label erased from
outcomes. The obstruction is a CONTROL violation even with arbitrary input
substitutions and arbitrary answer bijections. -/
def varying (v : Bool) : Program Address Bool (List Bool) :=
  .ask (parent v false) fun a =>
    if v then .done [a] else .ask (parent v true) fun c => .done [a,c]

theorem violator (D : Address → Address → (Bool ≃ Bool) → Prop) :
    ¬ ControlOblivious D (varying false) (varying true) := by
  intro h
  cases h with
  | ask i j e p q input next =>
    have bad := next false
    cases bad

#print axioms control
#print axioms coverage
#print axioms satisfier
#print axioms baseline_unchanged
#print axioms violator
end AspisV8R19.HiddenHistoryExamples
