import ModelJoin39a
import I3FixedRoundDegree
import CompilerRowLaneRow23
import MaskValidity2Pivot
import ComposeStop45P

/-! Added obligations only: no join below is asserted or discharged. The
emitted-site predicates are explicitly supplied interfaces, not claims that
an outer error value identifies a site. -/
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeStop45P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation34P PTOP.ComposeFactor33P PTOP.ComposeCollision30P
open PTOP.ComposeMemo29P PTOP.ComposeTerminal31P PTOP.ComposeStaged32P PTOP.ComposeObligations26P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic25P PTOP.ComposeArithmetic27P PTOP.ComposeSplit28P
open AspisV8R19.SourceDuplexStep PVSim.Causal
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- ADDED: for every model column and round, the encoding is cellwise exact
and the emitted round polynomial evaluates to the model suffix cube. This
includes all columns, not just those produced in an execution. -/
def TerminalIsEmitted39 {E Ch : Type} [Field E]
    (pub : Public QM31Exact E Ch 10 64 22)
    (terminal : (Fin 3 → Fin 17 → QM31Exact) → List QM31Exact → Ch → QM31Exact)
    (sp : DigestPublic) (challenge : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Columns QM31Exact 10 → Array aspis_core.field.QM31 1024#usize)
    (encode : Columns QM31Exact 10 → QColumns) : Prop :=
  ∀ (C : Columns QM31Exact 10) (round : U32), ∀ hr : round.val < 10,
    (∀ l r, colCell23 (encode C) l.val (rowIndex39 r) = C l r) ∧
    ∀ x : QM31Exact,
      (roundOracleTerm(sp,encode C,challenge,eta,coefficients C,
        (fun i => if h : i < 10 then pub.alpha ⟨i,h⟩ else 0),round)).eval x =
      cube (9-round.val) (fun suffix => oracle pub.w
        (extraCoefficients pub.order pub.first) pub.shift terminal pub.challenge pub.eta C
        ((List.ofFn (fun i : Fin round.val => pub.alpha ⟨i.val, by omega⟩)) ++ x :: suffix))

/-- ADDED: precisely the model's support, balance and terminal decomposition
structure, for the selected witness and challenge. -/
def MaskNoninterference39 {F E B Ch : Type} [Field F] [Field E] [AddCommGroup B]
    (pivot : Fin 10 → Bool) (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (pub : Public F E Ch 10 64 22) (bSource : B →+ Columns F 10)
    (witness : Columns F 10) : Prop :=
  Nonempty (PTOP.MaskValidity2Pivot.MaskNoninterferenceAt pivot terminal pub bSource witness)

/-- ADDED site-event interface; each field denotes a reached emitted site on
one execution. It does not identify sites with the undifferentiated error. -/
structure EmittedSites39 (X : Type) where
  helperPublic : Nat → X → Prop
  padding : Nat → X → Prop
  helperLength : Nat → X → Prop
  helperSum : Nat → X → Prop
  terminal : Nat → X → Prop
  weightsAllocation : Nat → X → Prop
  evaluationAllocation : Nat → X → Prop
  boundary : Fin 10 → Nat → X → Prop

def EmittedSites39.at {X : Type} (sites : EmittedSites39 X) (j : Nat) (x : X) :
    PVSim.Causal.Terminal21 → Prop
  | .helperPublic => sites.helperPublic j x
  | .padding => sites.padding j x
  | .helperLength => sites.helperLength j x
  | .helperSum => sites.helperSum j x
  | .boundary k => sites.boundary k j x
  | .terminal => sites.terminal j x
  | .weightsAllocation => sites.weightsAllocation j x
  | .evaluationAllocation => sites.evaluationAllocation j x
  | _ => False

/-- ADDED: exact native-outcome-to-site identification, on the same tape and
threaded store. The `sites` parameter must separately be instantiated by the
emitted evaluation chains and the allocation exclusion. -/
def ModelEmissionAttempt39 {C D : Type} (s : CallInputs21 C D) (store : PVSim.Prelude.Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (payment : Payment32) (compiled : I1.Compilation)
    (sites : EmittedSites39 (Slice38 s store)) : Prop :=
  CompileReturn32 payment compiled →
    ∀ j (x : Slice38 s store) tag, arithmeticClass31 tag →
      ((iaOut38 s store sigma (rhoT38 s store (fun _ => x)) j
        (stAt38 s store (dig38 s store sigma) j)).outcome = .terminal tag ↔ sites.at j x tag)

#check TerminalIsEmitted39
#check MaskNoninterference39
#check ModelEmissionAttempt39
end I3
