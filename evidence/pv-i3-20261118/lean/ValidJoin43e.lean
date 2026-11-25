import ValidJoin43a
noncomputable section
namespace I3
open Classical
open PTOP.EarlyRows PTOP.ComposeInstance42P PTOP.ComposeFactor33P PTOP.ComposeStop45P PTOP.ComposeStopV
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- ComposeStopV.lean:51-53 makes the restriction vacuous without cover. -/
theorem no_cover_clear43 {F C D : Type} [Field F]
    (s : CallInputs21 C D) (store : Store) (rep : _root_.Equiv Q4 F)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (h : ¬ CovPrefix37 s store) (tc : TCs42 s store) :
    ¬ poleV s store rep pre index variant tc := by
  intro hp
  exact h hp.1

/-- With cover, the exact compose_finalV clear guard excludes precisely the
poleTC45 predicate, which is the negation of helperClear23 at decoded inputs. -/
theorem covered_clear_iff43 {F C D : Type} [Field F]
    (s : CallInputs21 C D) (store : Store) (rep : _root_.Equiv Q4 F)
    (pre : Columns F 10) (index : ℕ) (variant : R0P.Variant)
    (h : CovPrefix37 s store) (tc : TCs42 s store) :
    (¬ poleV s store rep pre index variant tc) ↔
      ¬ poleTC45 s store rep pre index variant tc := by
  simp only [poleV, h, true_and]

#print axioms no_cover_clear43
#print axioms covered_clear_iff43
end I3
