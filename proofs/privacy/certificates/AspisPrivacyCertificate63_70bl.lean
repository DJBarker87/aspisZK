import AspisPrivacyCertificate63_70bz

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every parent-reader coordinate is the answer of an actual pair in the
ordered path replay. Repetitions are retained; no distinctness is needed. -/
theorem parentCoordinates_read70 (x : AspisRR.Public) (tr : Block33 → Nat → State)
    (block : Block33) (base : Nat) (ss : List State) (level pos : Nat) (current : State)
    (c : Block33 × Nat) (member_added : c ∈ parentCoordinates70 block base level pos ss.length) :
    ∃ a, (a,tr c.1 c.2) ∈ parentReadsX x tr block base level pos current ss := by
  induction ss generalizing level pos current with
  | nil => simp [parentCoordinates70] at member_added
  | cons sibling rest ih =>
    simp only [List.length_cons,parentCoordinates70,List.mem_cons] at member_added
    rcases member_added with rfl | tail_added
    · exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨a,read_added⟩ := ih (level+1) (pos/2) _ tail_added
      exact ⟨a,List.mem_cons_of_mem _ read_added⟩

/-- Each query path is literally contained in the forest part of replayLogX. -/
theorem queryPath_replay70 (x : AspisRR.Public) (p : Publication)
    (variant : PVSim.Prelude.Byte) (pv nonce : State) (tc tr : Block33 → Nat → State)
    (q : QueryOpening8) (query_added : q ∈ p.openings) (e : Bytes × State)
    (read_added : e ∈ pathReadsX x tr .prefixTranscript 0 q.c1 ∨
      e ∈ pathReadsX x tr .prefixTranscript (2*2^18+6) q.c2 ∨
      e ∈ pathReadsX x tr .opening (10+2*2^18) q.folded) :
    e ∈ replayLogX x p variant pv nonce tc tr := by
  apply List.mem_append_left
  apply List.mem_append_right
  change e ∈ p.openings.flatMap (queryPathsX x tr)
  apply List.mem_flatMap.mpr
  refine ⟨q,query_added,?_⟩
  simpa only [queryPathsX,List.mem_append,or_assoc] using read_added

#print axioms parentCoordinates_read70
#print axioms queryPath_replay70
end PTOP.AspisPrivacyCertificate62
