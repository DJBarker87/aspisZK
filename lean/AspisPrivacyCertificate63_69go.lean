import AspisPrivacyCertificate63_69gk
import ComposeChallenge40P
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
/-- The scanner's positions depend only on the eight squeeze answers.
ADDED squeeze_added is local reader equality; no advance or seed equality. -/
theorem positions_squeezes69 (g g' : Reader40)
    (squeeze_added : ∀ i, i < 8 → g .opening (B40+13+2*i) = g' .opening (B40+13+2*i)) :
    positions40 g = positions40 g' := by
  have squeezed_added : (pairs40 g).map Pair5.squeezed = (pairs40 g').map Pair5.squeezed := by
    unfold pairs40
    simp only [List.map_map]
    apply List.map_congr_left
    intro i member_added
    exact squeeze_added i (List.mem_range.mp member_added)
  have words_added := congrArg (fun ss : List State => ss.flatMap queryWords5) squeezed_added
  simp only [List.flatMap_map] at words_added
  rw [positions40_eq,positions40_eq]
  unfold queryOut40
  rw [scanPairs5_positions,scanPairs5_positions]
  exact congrArg (fun ws => distinctPositions6 ws []) words_added
#print axioms positions_squeezes69
end PTOP.AspisPrivacyCertificate62
