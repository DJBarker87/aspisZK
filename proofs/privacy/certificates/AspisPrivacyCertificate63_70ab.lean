import AspisPrivacyCertificate63_70aa

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Attach each original query squeeze to its actual physical history slot.
The only ADDED attachment is the literal marked query segment; no answer,
query-result, freshness or cross-run equality is assumed. -/
theorem marked_query_squeeze70 (H : Hash) (state : State) (payload : Bytes)
    (history before after : List ((Occurrence33 × Bytes) × State)) (attempt : Nat)
    (segment_added : history = before ++ markReads36s attempt .opening (12+4*2^18)
      (eval H (queryCode5 state payload)).1 ++ after)
    (j : Nat) (bound_added : j < 8) :
    ∃ a, history[before.length+(1+2*j)]? = some a ∧
      a.2 = H (challengeInput (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) j)) ∧
      SqueezeSite70 (callSite36s a.1.1).2 := by
  let reads := (eval H (queryCode5 state payload)).1
  let address := challengeInput (advanceOrbit35 H (H (OpeningFrame5.absorb state 31 payload).address) j)
  have slot_added : reads[1+2*j]? = some (address,H address) := by
    simpa only [phaseInput35,Bool.false_eq_true,ite_false,Nat.add_zero] using
      query_pair_slot36s H state payload j bound_added false
  have range_added : 1+2*j < reads.length := (List.getElem?_eq_some_iff.mp slot_added).1
  refine ⟨(((attempt,Block33.opening,12+4*2^18+(1+2*j)),address),H address),?_,rfl,?_⟩
  · rw [segment_added,List.append_assoc,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa only [mark_reads_length36s] using range_added)]
    have marked_added := mark_reads_get36s attempt .opening (12+4*2^18) reads (1+2*j) range_added
    have value_added := (List.getElem?_eq_some_iff.mp slot_added).2
    simpa only [value_added] using marked_added
  · change SqueezeSite70 (site33 .opening (12+4*2^18+(1+2*j)))
    rw [show 12+4*2^18+(1+2*j) = 13+4*2^18+2*j+(if false then 1 else 0) by change 12+4*2^18+(1+2*j) = 13+4*2^18+2*j+0; omega,
      opening_pair_site36s j bound_added false]
    rfl

#print axioms marked_query_squeeze70
end PTOP.AspisPrivacyCertificate62
