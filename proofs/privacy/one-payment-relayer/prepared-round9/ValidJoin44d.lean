import ValidJoin44b
import ValidJoin44c
import CompilerRowPartialZero23S7

noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
attribute [local irreducible] actualSelectedPolynomial claimAtPolynomial

def evaluatedCopyRow44 (sp : DigestPublic) (lambda : aspis_core.field.QM31)
    (columns : QColumns) (point : Nat → Polynomial QM31Exact) (x : QM31Exact) :
    Fin 4 → Fin 2 → QM31Exact := fun s i =>
  (copyPolyRow (copyFoldPolynomial (pointHighPolynomial point) (pointLowPolynomial point)
    (compressedPatternPolynomial lambda
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0))
    sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant) 136) s i).eval x

/-- ADDED column/readback obligation: at every Boolean row, lane26 is the
genuine helper of the emitted copy fold at this challenge. This is not an
assumed zero residual or a successful helper-builder execution. -/
def GenuineColumns44 (sp : DigestPublic) (c : aspis_core.state_only_prefix.r0.Challenges)
    (columns : QColumns) : Prop :=
  ∀ r, r < 1024 → ∀ (point : Nat → Polynomial QM31Exact) (x : QM31Exact),
    (∀ i, i < 10 → (point i).eval x = if (r / 2 ^ (9-i)) % 2 = 0 then 0 else 1) →
    rowClear44 (absQM31 c.chi) (evaluatedCopyRow44 sp c.lambda columns point x) ∧
    (actualSelectedPolynomial columns (fun i => point i.val) 26).eval x =
      genuineHelper44 (absQM31 c.chi) (evaluatedCopyRow44 sp c.lambda columns point x)

/-- Total-helper version of `GenuineColumns44` (no `rowClear44` requirement under the muted residual). -/
def GenuineColumns44Total (sp : DigestPublic) (c : aspis_core.state_only_prefix.r0.Challenges)
    (columns : QColumns) : Prop :=
  ∀ r, r < 1024 → ∀ (point : Nat → Polynomial QM31Exact) (x : QM31Exact),
    (∀ i, i < 10 → (point i).eval x = if (r / 2 ^ (9-i)) % 2 = 0 then 0 else 1) →
    (actualSelectedPolynomial columns (fun i => point i.val) 26).eval x =
      genuineHelper44 (absQM31 c.chi) (evaluatedCopyRow44 sp c.lambda columns point x)

/-- Challenge-general row vanishing, with precisely the trace-agreement,
base-lift, public readback and genuine-helper column hypotheses named.
All late challenges are arbitrary. No AttemptRan28 premise is retained. -/
theorem challenge_general_comp_zero44

    (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) (sp : DigestPublic)
    (added_public44 : r0.Public.semantic (publicOf32 payment compiled) = ok sp)
    (columns : QColumns)
    (added_columns_agree_value44 : ColumnsAgree23 columns compiled)
    (added_columns_agree_copy44 : ColumnsAgreeCopy27 columns compiled)
    (added_columns_agree_partial44 : ColumnsAgreePartial23 columns compiled)
    (added_trace_lift44 : ∀ i r, i < 16 → r < 1024 →
      ∃ v : Nat, colCell23 columns i r = (v : QM31Exact))
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (added_genuine_columns44 : GenuineColumns44 sp c columns) :
    CompZero31 sp c columns := by
  intro r hr point x hp
  have ht := trace_constraints44 platform payment compiled hcompile sp
    added_public44 columns added_columns_agree_value44 added_columns_agree_copy44 added_columns_agree_partial44
    added_trace_lift44 point x r hr hp
  have hc := added_genuine_columns44 r hr point x hp
  unfold completeCompositionPolynomial assembledCompositionPolynomial
  apply comp_zero31
  · exact copy_oracle_genuine_zero44 c.lambda (absQM31 c.chi)
      (pointHighPolynomial point) (pointLowPolynomial point)
      (selectedOpeningPolynomial (actualSelectedPolynomial columns (fun i => point i.val)) 0)
      (actualSelectedPolynomial columns (fun i => point i.val) 26)
      sp.transition.live_snapshot.next_pair_index (copyVariantModel sp.variant) x hc.1 hc.2
  · intro j _
    exact ht.1 j
  · exact ht.2

#print axioms challenge_general_comp_zero44
end I3
