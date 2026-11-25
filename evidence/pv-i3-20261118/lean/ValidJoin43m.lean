import ValidJoin43e
noncomputable section
namespace I3
open PTOP.EarlyRows PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The literal target entails validity even without prefix coverage; at such a
call its guard alone does not exclude helper poles. -/
theorem no_cover_requires_all_passing43 {F E C D : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (hcov : ¬ CovPrefix37 s store)
    (valid : ComposeFinalVValid43 pivot g base rep ext pre index variant queryPoint foldPoint s store terminal) :
    ∀ tc, specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store tc)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) →
      boundaryValid pivot (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      terminal (issued42 g rep ext queryPoint foldPoint s store tc)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc) := by
  intro tc hp
  exact valid tc (no_cover_clear43 s store rep pre index variant hcov tc) hp

#print axioms no_cover_requires_all_passing43
end I3
