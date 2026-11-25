import ConcreteSources
import TypedCallPivot

/-! Pivot restatement of the one pivot-dependent section of `ConcreteSources`:
`instantiation_check`, which consumes `TypedAssembly.attempt_public_lawT` and the boundary
predicate `specValid`.  The carriers and samplers (`aSource`, `bSource`, `aOf`, `bOf`, the
balance and typing lemmas) do not mention the dependent row and are used from `ConcreteSources`
unchanged.  Source helper statements only: an attempt-law instantiation, not an implementation
claim. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ConcreteSourcesPivot
open EarlyRows PTOP.TypedSpecPivot PTOP.SpecAttemptPivot PTOP.TypedAssemblyPivot PTOP.T1AssemblyPivot
open PTOP.SpecAttempt (Public)
open PTOP.ConcreteSources (Row aSource bSource aOf bOf aTyped_concrete bTyped_concrete
  aBalanced_concrete bBalanced_concrete)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Instantiation
variable {F E Ch C TC TR O : Type} [Field F] [Field E]
  [Fintype F] [Fintype E] [Fintype C] [Fintype TC] [Fintype TR] [Fintype O]
  [Nonempty TC] [Nonempty TR]
  (base : Subfield F) (n d : ℕ) (pivot : Fin n → Bool) (R : Type) [Fintype R] (k : ℕ)
  (elig inact : Finset (Row n)) (basis : F ≃+ (Fin d → base))
  {m nq : ℕ}
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (publishOut : C × (PTOP.LateRowsPivot.URecord F nq × V F E n m nq) → TR → O)
  (failed refused : O)

/-- The existing `ConcreteSources.instantiation_check` over an explicit dependent row `pivot`. -/
theorem instantiation_check
    (degree : ∀ i, terminalDegree terminal (issued i))
    (T : Columns F n) (hT : T ∈ typedColumns base)
    (valid : specValid pivot (aSource base n) (bSource base n elig inact) terminal issued T) :
    push PrivacyGame.uniform (attemptT pivot base (aSource base n) (bSource base n elig inact)
      terminal (bTyped_concrete base n elig inact) issued cOf
      (aOf base n d R k basis) (PTOP.ConcreteSources.bOf base n d R k elig inact basis)
      publishOut failed refused T hT) =
    attemptLawT pivot base (aSource base n) (bSource base n elig inact)
      terminal (bTyped_concrete base n elig inact) issued cOf
      (aOf base n d R k basis) (PTOP.ConcreteSources.bOf base n d R k elig inact basis)
      publishOut failed refused := by
  exact attempt_public_lawT pivot base (aSource base n) (bSource base n elig inact)
    terminal (bTyped_concrete base n elig inact) issued cOf
    (aOf base n d R k basis) (PTOP.ConcreteSources.bOf base n d R k elig inact basis)
    publishOut failed refused (aTyped_concrete base n) degree
    (aBalanced_concrete base n d R k basis)
    (bBalanced_concrete base n d R k elig inact basis) T hT valid
end Instantiation

#print axioms instantiation_check
end PTOP.ConcreteSourcesPivot
