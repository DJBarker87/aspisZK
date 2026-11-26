import AspisPrivacyCertificate63_70x
import AspisPrivacyCertificate63_70y

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The squeeze projection of the ORIGINAL stateful pair generator.
Advance answers remain in the original trace and determine its addresses. -/
theorem pairs_squeezed_readback70 (H : Hash) (cap : Nat) (seed : State) :
    (pairsAnswers5 H cap seed).map Pair5.squeezed =
      (List.range cap).map (fun i => H (challengeInput (advanceOrbit35 H seed i))) := by
  apply List.ext_getElem
  · simp only [List.length_map,pairsAnswers5_length,List.length_range]
  · intro i left_bound_added right_bound_added
    have bound_added : i < cap := by simpa only [List.length_map,pairsAnswers5_length] using left_bound_added
    have pair_bound_added : i < (pairsAnswers5 H cap seed).length := by
      simpa only [pairsAnswers5_length] using bound_added
    have pair_added := pairs_answers_slot36s H cap seed i bound_added
    rw [List.getElem?_eq_getElem pair_bound_added] at pair_added
    simp only [List.getElem_map,List.getElem_range,Option.some.injEq] at pair_added ⊢
    rw [pair_added]

/-- Equality at only the eight ACTUAL squeeze reads supplies native query
positions and acceptance. Root and advance answers are not assumed equal;
all duplicate and block-boundary behavior remains scanPairs5 itself. -/
theorem query_positions_squeezed70 (H H' : Hash) (state state' : State) (payload payload' : Bytes)
    (squeezes_added : ∀ i < 8,
      H (challengeInput (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) i)) =
      H' (challengeInput (advanceOrbit35 H' (H' (OpeningFrame5.absorb state' 31 payload').address) i))) :
    let left := (eval H (queryCode5 state payload)).2.outcome
    let right := (eval H' (queryCode5 state' payload')).2.outcome
    queryPositions70 left = queryPositions70 right ∧ queryAccepted70 left = queryAccepted70 right := by
  have pairs_added :
      (pairsAnswers5 H 8 (H (OpeningFrame5.absorb state 31 payload).address)).map Pair5.squeezed =
      (pairsAnswers5 H' 8 (H' (OpeningFrame5.absorb state' 31 payload').address)).map Pair5.squeezed := by
    rw [pairs_squeezed_readback70,pairs_squeezed_readback70]
    apply List.map_congr_left
    intro i member_added
    exact squeezes_added i (List.mem_range.mp member_added)
  have view_added := scanPairs_squeezed70 _ _ pairs_added []
    (H (OpeningFrame5.absorb state 31 payload).address)
    (H' (OpeningFrame5.absorb state' 31 payload').address)
  simpa only [queryCode5_eval,queryAnswers5,QueryReceipt5.outcome,Prod.mk.injEq] using view_added

#print axioms pairs_squeezed_readback70
#print axioms query_positions_squeezed70
end PTOP.AspisPrivacyCertificate62
