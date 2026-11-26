import AspisPrivacyCertificate63_69je
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Pure framed-squeeze shift; no native execution or index selection is involved. -/
theorem scanner_orbit_squeeze_shift69 (H : Hash) (seed : State) (i : Nat) :
    H (OpeningFrame5.squeeze (advanceOrbit35 H (H (OpeningFrame5.advance seed).address) i)).address =
      H (OpeningFrame5.squeeze (advanceOrbit35 H seed (i+1))).address := by
  exact congrArg (fun st : State => H (OpeningFrame5.squeeze st).address) (orbit_shift35 H seed i)

/-- Equal scanner squeezes select the SAME original orbit index, including the boundary stop test.
ADDED squeezes_added refers only to the original squeeze orbit answers. -/
theorem scanner_selected_orbit_pair69 (H H' : Hash) (cap : Nat) (seed seed' : State)
    (qs positions positions' : List Nat) (state state' : State)
    (squeezes_added : ∀ i, i < cap →
      H (OpeningFrame5.squeeze (advanceOrbit35 H seed i)).address =
      H' (OpeningFrame5.squeeze (advanceOrbit35 H' seed' i)).address)
    (left_added : scanPairs5 (pairsAnswers5 H cap seed) qs seed = .accepted positions state)
    (right_added : scanPairs5 (pairsAnswers5 H' cap seed') qs seed' = .accepted positions' state') :
    ∃ i, i ≤ cap ∧ state = advanceOrbit35 H seed i ∧ state' = advanceOrbit35 H' seed' i := by
  induction cap generalizing seed seed' qs with
  | zero =>
    simp only [pairsAnswers5,scanPairs5] at left_added right_added
    split at left_added
    · rename_i full_added
      rw [if_pos full_added] at right_added
      cases left_added
      cases right_added
      exact ⟨0,by omega,rfl,rfl⟩
    · contradiction
  | succ cap ih =>
    have head_added := squeezes_added 0 (by omega)
    change H (OpeningFrame5.squeeze seed).address = H' (OpeningFrame5.squeeze seed').address at head_added
    simp only [pairsAnswers5,scanPairs5] at left_added right_added
    rw [← head_added] at right_added
    split at left_added
    · rename_i stopped_added
      rw [if_pos stopped_added] at right_added
      cases left_added
      cases right_added
      exact ⟨1,by omega,rfl,rfl⟩
    · rename_i continuing_added
      rw [if_neg continuing_added] at right_added
      have tail_added (i : Nat) (ib : i < cap) :
          H (OpeningFrame5.squeeze (advanceOrbit35 H (H (OpeningFrame5.advance seed).address) i)).address =
          H' (OpeningFrame5.squeeze (advanceOrbit35 H' (H' (OpeningFrame5.advance seed').address) i)).address := by
        exact (scanner_orbit_squeeze_shift69 H seed i).trans
          ((squeezes_added (i+1) (by omega)).trans (scanner_orbit_squeeze_shift69 H' seed' i).symm)
      obtain ⟨i,ib,left_state_added,right_state_added⟩ := ih _ _ _ tail_added left_added right_added
      exact ⟨i+1,by omega,left_state_added.trans (orbit_shift35 H seed i),
        right_state_added.trans (orbit_shift35 H' seed' i)⟩
#print axioms scanner_orbit_squeeze_shift69
#print axioms scanner_selected_orbit_pair69
end PTOP.AspisPrivacyCertificate62
