import ValidJoin43m
noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Exact necessary zero-mask obligation at no-cover pole challenges. -/
theorem no_cover_pole_requires_zero43 {F E C D : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (hcov : ¬ CovPrefix37 s store)
    (valid : ComposeFinalVValid43 pivot g base rep ext pre index variant queryPoint foldPoint s store terminal)
    (tc : TCs42 s store) (_hpole : poleTC45 s store rep pre index variant tc)
    (hp : specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store tc)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))) :
    cube 10 (fun x => terminal
      ((traceClaims (row25
        (extraCoefficients (issued42 g rep ext queryPoint foldPoint s store tc).order
          (issued42 g rep ext queryPoint foldPoint s store tc).first)
        (issued42 g rep ext queryPoint foldPoint s store tc).shift x
        (sourceColumns pivot (issued42 g rep ext queryPoint foldPoint s store tc).inactive
          (PTOP.ConcreteSources.aSource base 10)
          (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc) 0 0))).1) x
      (issued42 g rep ext queryPoint foldPoint s store tc).challenge) = 0 := by
  have h := no_cover_requires_all_passing43 pivot g base rep ext pre index variant queryPoint foldPoint s store terminal hcov valid tc hp
  exact h 0 0

#print axioms no_cover_pole_requires_zero43
end I3
