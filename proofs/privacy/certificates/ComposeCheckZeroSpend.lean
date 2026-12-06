import ComposeCheckZeroInstance
import ComposeCheckZeroSemantic

/-! An explicitly ADDED model validity interface. Its fields are arithmetic
facts, never an attempt-outcome, cut, mass, or desired privacy conclusion.
The extracted-code counterparts are documented in SPEND-FIELDS.tsv; no
extracted-code theorem is imported. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot SpecAttemptPivot
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The running claim dictated by the preceding polynomial, with the initial
claim for the empty prefix. No execution outcome enters this definition. -/
def expectedRunning {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (alpha : List Q4) : Q4 :=
  match alpha.reverse with
  | [] => a.initial z sem
  | x :: rev => a.evalPolynomial (a.interpolate (a.roundValues z rev.reverse rev.length)) x

theorem expectedRunning_nil {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success) :
    expectedRunning a z sem [] = a.initial z sem := rfl

theorem expectedRunning_append {Z : Type} (a : Arith4 Z) (z : Z) (sem : Semantic.Success)
    (alpha : List Q4) (x : Q4) :
    expectedRunning a z sem (alpha ++ [x]) =
      a.evalPolynomial (a.interpolate (a.roundValues z alpha alpha.length)) x := by
  simp [expectedRunning, List.reverse_append]

/-- ADDED arithmetic validity. `boundaryValue` and `terminalValue` are fixed
arithmetic interpretations, connected definitionally to instance23 below.
`terminal_cube` is the eta-free validity fact already used by composition;
it is not a second validCov assumption. -/
structure validSpend_added
    {F E A B Ch I Z D : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E Ch n m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F n)
    (s : CallInputs21 Z D) (rep : _root_.Equiv Q4 F)
    (boundaryValue : Values4 28 → F)
    (terminalValue : Z → Semantic.Success → List Q4 → F) : Prop where
  /-- Code counterpart: checks_never_fire38 C3, raw helper shape. -/
  raw_length : ∀ lambda chi raw, s.helper lambda chi = .ok raw → raw.length = 1024
  /-- Code counterpart: checks_never_fire38 C3, padding application and conversion. -/
  padding_length : ∀ (ready : Ready21) lambda chi raw,
    s.helper lambda chi = .ok raw →
    ∃ hs, Semantic.applyPadding (s.padding ready) raw = .ok hs ∧ hs.length = 1024
  /-- Code counterpart: execution_facts31 LaneSums31; checks_never_fire38 C3/C4.
      This is the helper total actually tested after padding. -/
  helper_total : ∀ (ready : Ready21) lambda chi raw hs,
    s.helper lambda chi = .ok raw →
    Semantic.applyPadding (s.padding ready) raw = .ok hs → Semantic.sum hs = Semantic.zero
  /-- Code counterpart: entry_sumcheck_corollary38, Boundary 0 through 9. -/
  boundaries : ∀ (mat : Material4) (alpha : List Q4), alpha.length < 10 →
    let z := s.arith4.columns (restrictMaterial21 mat)
    boundaryValue (s.arith4.interpolate (s.arith4.roundValues z alpha alpha.length)) =
      rep (expectedRunning (liftArith421 s.arith4) z mat.semantic alpha)
  /-- Code counterpart: entry_sumcheck_corollary38, terminal equality. -/
  terminal_equality : ∀ (mat : Material4) (alpha : List Q4), alpha.length = 10 →
    let z := s.arith4.columns (restrictMaterial21 mat)
    terminalValue z mat.semantic alpha = rep (expectedRunning (liftArith421 s.arith4) z mat.semantic alpha)
  /-- Code counterparts: execution_facts31 CompZero31; terminal_cube_sum_zero31.
      Same coverage, clearance, passing-public and all-mask quantifiers as validCov. -/
  terminal_cube : ∀ i, cov → clear i → specPassT pivot base aSource bSource (issued i) bTyped →
    ∀ a b, cube n (fun x => terminal
      ((traceClaims (EarlyRows.row25 (LateRowsPivot.extraCoefficients (issued i).order (issued i).first)
        (issued i).shift x (LateRowsPivot.sourceColumns pivot (issued i).inactive aSource bSource (W i) a b))).1)
      x (issued i).challenge) = 0

 theorem validSpend_implies_validCov
    {F E A B Ch I Z D : Type} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : I → SpecAttempt.Public F E Ch n m nq)
    (cov : Prop) (clear : I → Prop) (W : I → Columns F n)
    (s : CallInputs21 Z D) (rep : _root_.Equiv Q4 F)
    (boundaryValue : Values4 28 → F) (terminalValue : Z → Semantic.Success → List Q4 → F)
    (valid_added : validSpend_added pivot base aSource bSource terminal bTyped issued cov clear W
      s rep boundaryValue terminalValue) :
    ComposeFinalW.validCov pivot base aSource bSource terminal bTyped issued cov clear W := by
  exact valid_added.terminal_cube

/-- Arithmetic interpretations used by the actual model; no Bool fields. -/
def boundaryValue23 {F E : Type} [Field F] [Field E]
    (g : SpecAttempt.Public F E (ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (v : Values4 28) : F :=
  wireEval (ComposeArithmetic23P.valuesWire23 (fun i => rep (v i))) 0 +
    wireEval (ComposeArithmetic23P.valuesWire23 (fun i => rep (v i))) 1

#print axioms expectedRunning_append
#print axioms validSpend_implies_validCov
end PTOP.ComposeCheckZero
end
