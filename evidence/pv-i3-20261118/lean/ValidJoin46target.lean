import ValidJoin46a

noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

namespace Consumer46
/- Verbatim variable block and validCov definition from composition pin
50d1e8150a2, lean/ComposeFinalWa.lean:20-28 and :35-38.
This local namespace avoids importing a later composition dependency graph. -/
variable {F E A B Ch C : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  {n m nq : ℕ}
variable (pivot : Fin n → Bool) (base : Subfield F)
  (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq)

/-- Validity is required only when both coverage and helper clearance hold. -/
def validCov (cov : Prop) (helperClear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, cov → helperClear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)
end Consumer46

def ValidCovTarget46 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic) : Prop :=
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let terminal := terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
  CompileReturn32 payment compiled →
    Consumer46.validCov pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      terminal
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (CovPrefix37 s store)
      (fun tc => ¬ poleTC45 s store rep pre index variant tc)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)

theorem validCov_consumer_restatement46 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic) :
    ValidCovTarget46 pivot g base rep ext payment compiled index variant queryPoint foldPoint s store sp ↔
    ValidCov45 pivot g base rep ext payment compiled index variant queryPoint foldPoint s store sp := Iff.rfl

#print axioms validCov_consumer_restatement46
end I3
