import AspisPrivacyCertificate63_69fm
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] semanticCode treeCode preludeCode PModel.offset

/-- Exact FIRST native suffix count on every successful semantic branch.
ADDED facts are the original accepted/success outcomes only. -/
theorem native_success_prefix_count69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) (ready : Ready) (sem : Semantic.Success)
    (accepted_added : (preludeRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.outcome = .Accepted ready)
    (success_added : (semanticRun26 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) ready).2.outcome = .success sem) :
    (afterCounts69 H s k st).1 = 2*PModel.offset 18 (18+1)+46 := by
  let b := backbone21 s
  let d := attemptData7 b.data k st
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := paddingAt14m H b (padding21 s) d
  let bs := attemptInput27 H s k st
  have prefix_added := prefix_accepted_count69 H d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r ready accepted_added
  change (afterCounts69 H s k st).1 =
    (PModel.offset 18 (18+1)+1) + semanticCount69 (semanticRun26 H bs d ready).2.outcome at prefix_added
  rw [success_added] at prefix_added
  simp only [semanticCount69] at prefix_added
  omega

#print axioms native_success_prefix_count69
end PTOP.AspisPrivacyCertificate62
