import AspisPrivacyCertificate63_68bk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Scanner success from the first three indexed native receipt values.
The receipt still contains all eight pairs and the original stopping rule. -/
theorem query_wide_success68 (H : Hash) (st : State) (payload : Bytes) (n : Nat)
    (range_added : n+4 < 28427056)
    (values_added : ∀ j, j < 3 → ∀ addr value,
      (queryAnswers5 H st payload).reads[1+2*j]? = some (addr,value) →
        value = wideIndex68 (n+2*j)) :
    ∃ positions selected,
      (queryAnswers5 H st payload).outcome = .accepted positions selected := by
  let u := H (OpeningFrame5.absorb st 31 payload).address
  let p0 : Pair5 := ⟨u,H (OpeningFrame5.squeeze u).address,H (OpeningFrame5.advance u).address⟩
  let p1 : Pair5 := ⟨p0.advanced,H (OpeningFrame5.squeeze p0.advanced).address,
    H (OpeningFrame5.advance p0.advanced).address⟩
  let p2 : Pair5 := ⟨p1.advanced,H (OpeningFrame5.squeeze p1.advanced).address,
    H (OpeningFrame5.advance p1.advanced).address⟩
  have h0 := values_added 0 (by omega) (OpeningFrame5.squeeze u).address p0.squeezed rfl
  have h1 := values_added 1 (by omega) (OpeningFrame5.squeeze p0.advanced).address p1.squeezed rfl
  have h2 := values_added 2 (by omega) (OpeningFrame5.squeeze p1.advanced).address p2.squeezed rfl
  obtain ⟨qs,accepted_added⟩ := scanPairs_wide_success68 n range_added p0 p1 p2
    (pairsAnswers5 H 5 p2.advanced) u h0 h1 h2
  exact ⟨qs,p2.advanced,accepted_added⟩

#print axioms query_wide_success68
end PTOP.AspisPrivacyCertificate62
