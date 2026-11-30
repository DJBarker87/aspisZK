import V1PublicTC

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeChallenge40P
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 300000

/-- Includes exhausted scanner results and default list positions. No
accepted-publication or successful final-guard assumption is required. -/
theorem decoded_query_bounds (tc : Reader40) (i : Nat) :
    (decodePublic40 tc).queries.getD i 0 < 2^18 := by
  have bounds : ∀ q ∈ positions40 tc, q < 2^18 :=
    scanPairs_bound9 (pairs40 tc) [] (tc .opening (B40+12)) (by simp)
  change ((positions40 tc)[i]?).getD 0 < 2^18
  cases h : (positions40 tc)[i]? with
  | none => simp only [Option.getD_none]; norm_num
  | some q =>
    simp only [Option.getD_some]
    exact bounds q (List.mem_of_getElem? h)

#print axioms decoded_query_bounds
end V1Close
