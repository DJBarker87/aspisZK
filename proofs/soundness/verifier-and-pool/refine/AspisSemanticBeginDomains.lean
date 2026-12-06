import AspisSemanticBeginValues
set_option autoImplicit false
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Semantic

/-- The fifteen values at the indexed source transcript states. -/
theorem begin_challenge_record_values (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t=.ok (.Ok c,out)) :
    ∀ j : Fin 15, CanonQM31 (beginChallengeAt c j) ∧
      absQM31 (beginChallengeAt c j)=R0P.SemSource.qm31Sample
        (recordChallenge H p j.val (FinalRows.stateOfBytes t.state)) := by
  intro j
  have v := begin_challenge_values H p t out c h j
  rw [recordBlock_fold H p t j.val (by have := j.isLt; omega)] at v
  exact v

/-- Every arithmetic challenge domain needed by finish is derived from begin. -/
theorem begin_challenge_canonical (H : Oracle) (p : r1_wire.Prefix) (t out : T)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (h : r1_wire.begin (dig H) p t=.ok (.Ok c,out)) :
    CanonQM31 c.lambda ∧ CanonQM31 c.chi ∧ CanonQM31 c.theta ∧
      (∀ j, CanonQM31 (arrayAt c.zc j)) ∧ CanonQM31 c.mu ∧ CanonQM31 c.eta := by
  have cs := begin_challenge_values H p t out c h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [beginChallengeAt] using (cs ⟨0,by omega⟩).1
  · simpa [beginChallengeAt] using (cs ⟨1,by omega⟩).1
  · simpa [beginChallengeAt] using (cs ⟨2,by omega⟩).1
  · intro j
    have hj : j.val<10 := j.isLt
    have v := (cs ⟨3+j.val,by omega⟩).1
    simpa [beginChallengeAt,show 3+j.val≠0 by omega,show 3+j.val≠1 by omega,
      show 3+j.val≠2 by omega,show 3+j.val<13 by omega,Nat.add_sub_cancel_left] using v
  · simpa [beginChallengeAt] using (cs ⟨13,by omega⟩).1
  · simpa [beginChallengeAt] using (cs ⟨14,by omega⟩).1

#print axioms begin_challenge_record_values
#print axioms begin_challenge_canonical
end AspisRefine.SemanticTranscript
