import AspisPrivacyCertificate63_70u

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

def queryPositions70 : QueryOutcome5 → List Nat
  | .accepted positions _ | .exhausted positions => positions

def queryAccepted70 : QueryOutcome5 → Bool
  | .accepted _ _ => true
  | .exhausted _ => false

/-- The original duplicate scanner's positions and acceptance depend only
on its squeeze answers. Every block, duplicate and boundary-stop branch is
retained; initial/advanced states may differ arbitrarily. ADDED equality
concerns only the displayed list of squeeze answers. -/
theorem scanPairs_squeezed70 (left right : List Pair5)
    (squeezes_added : left.map Pair5.squeezed = right.map Pair5.squeezed) :
    ∀ (positions : List Nat) (last last' : State),
      (queryPositions70 (scanPairs5 left positions last),queryAccepted70 (scanPairs5 left positions last)) =
      (queryPositions70 (scanPairs5 right positions last'),queryAccepted70 (scanPairs5 right positions last')) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => intro positions last last'; simp only [scanPairs5]; split <;> rfl
    | cons p ps => cases squeezes_added
  | cons p ps ih =>
    cases right with
    | nil => cases squeezes_added
    | cons q qs =>
      simp only [List.map_cons,List.cons.injEq] at squeezes_added
      intro positions last last'
      simp only [scanPairs5]
      rw [squeezes_added.1]
      split
      · rfl
      · exact ih qs squeezes_added.2 _ _ _

/-- In the actual public challenge decoder, ONLY the eight query squeeze
coordinates are required for equal positions and acceptance. The seventeen
scanner answers are still carried by replayLogX; none is removed from output. -/
theorem positions40_squeeze_dependencies70 (g g' : Reader40)
    (squeezes_added : ∀ b < 8, g .opening (B40+13+2*b) = g' .opening (B40+13+2*b)) :
    positions40 g = positions40 g' ∧ accepted40 g = accepted40 g' := by
  have pairs_added : (pairs40 g).map Pair5.squeezed = (pairs40 g').map Pair5.squeezed := by
    simp only [pairs40,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro b member_added
    exact squeezes_added b (List.mem_range.mp member_added)
  have view_added := scanPairs_squeezed70 (pairs40 g) (pairs40 g') pairs_added []
    (g .opening (B40+12)) (g' .opening (B40+12))
  change (positions40 g,accepted40 g) = (positions40 g',accepted40 g') at view_added
  exact Prod.mk.inj view_added

#print axioms scanPairs_squeezed70
#print axioms positions40_squeeze_dependencies70
end PTOP.AspisPrivacyCertificate62
