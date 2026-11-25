import AspisRR329EarliestScanner

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round330
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Actual read position at each completed-call marker. This invariant is
proved from tracking; it is not an assumption of a campaign consumer. -/
def EndClock {O : Type} (H : Bytes → State) : Nat → Trace SRun O → Prop
  | _, .done _ => True
  | offset, .ask _ a next => EndClock H (offset+1) (next (H a))
  | offset, .visit _ h c next =>
      h.log.length + c.log.length = offset ∧ EndClock H offset next

/-- A call cannot complete before the current chronological offset. -/
theorem end_lower {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (offset : Nat) (clock : EndClock H offset T)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2) :
    offset ≤ v.history.log.length + v.call.log.length := by
  induction T generalizing offset with
  | done o => cases member
  | ask origin a next ih =>
    exact le_trans (by omega) (ih (H a) (offset+1) clock member)
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst v
      exact Nat.le_of_eq clock.1.symm
    · exact ih offset clock.2 tail

/-- The initial completed calls persist at every later query cut. -/
theorem initial_calls_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (f : Round72.QueryCut) (cut : f ∈ Round72.cuts H T log calls) :
    ∀ v ∈ calls, v ∈ f.beforeCalls := by
  induction T generalizing log calls with
  | done o => cases cut
  | ask origin a next ih =>
    rcases List.mem_cons.mp cut with eq | tail
    · subst f; exact fun _ m => m
    · exact ih (H a) _ calls tail
  | visit x h c next ih =>
    intro v member
    exact ih log _ cut v (List.mem_append_left _ member)

/-- Completed-call availability is determined by the real read clock.
The call and the cut are from the same execution, including cached reads. -/
theorem completed_at_cut {O : Type} (H : Bytes → State) (T : Trace SRun O)
    (offset : Nat) (clock : EndClock H offset T)
    (log : List (Bytes × State)) (calls : List (Invocation SRun))
    (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H T log calls)[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H T).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ offset+i) :
    v ∈ f.beforeCalls := by
  induction T generalizing offset log calls i with
  | done o => simp [Round72.cuts] at cut
  | ask origin a next ih =>
    cases i with
    | zero =>
      have lower := end_lower H (next (H a)) (offset+1) clock v member
      omega
    | succ i =>
      exact ih (H a) (offset+1) clock _ calls i f cut v member (by omega)
  | visit x h c next ih =>
    rcases List.mem_cons.mp member with eq | tail
    · subst v
      exact initial_calls_at_cut H next log _ f (List.mem_of_getElem? cut) _
        (List.mem_append_right _ (List.mem_singleton_self _))
    · exact ih offset clock.2 log _ i f cut v tail completed

/-- Tracking a program advances the read clock by its actual log length. -/
theorem endClock_lift {A O : Type} (H : Bytes → State) (offset : Nat)
    (origin : VisitTrace.Origin) (P : Program Bytes State A) (k : A → Trace SRun O)
    (tail : EndClock H (offset+(eval H P).1.length) (k (eval H P).2)) :
    EndClock H offset (seq (lift origin P) k) := by
  induction P generalizing offset with
  | done a => exact tail
  | ask a next ih =>
    apply ih (H a) (offset+1)
    simpa only [eval,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail

/-- Invocation publishes its completion marker after precisely its tracked reads. -/
theorem endClock_invoke {O : Type} (H : Bytes → State)
    (code : Public → History → Program Bytes State (JointCall SRun))
    (x : Public) (h : History) (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, EndClock H hh.log.length (k reply hh)) :
    EndClock H h.log.length (invoke code x h k) := by
  unfold invoke
  apply endClock_lift
  rw [track_eval]
  refine ⟨?_,tail _ _⟩
  rfl

/-- Submission-program reads retain their structural read count. -/
theorem endClock_subRun {O : Type} (H : Bytes → State)
    (P : Program Bytes State Input) (h : History) (q : Nat)
    (k : Input × History × Nat → Trace SRun O)
    (tail : ∀ inp hh qq, EndClock H hh.log.length (k (inp,hh,qq))) :
    EndClock H h.log.length (seq (subRun P h q) k) := by
  induction P generalizing h q with
  | done inp => exact tail inp h q
  | ask a next ih =>
    have result := ih (H a) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ (q+1) tail
    simpa only [List.length_append,List.length_singleton] using result

/-- The actual campaign discharges the clock invariant for every node and decision. -/
theorem gameNK_endClock {Seed : Type} (H : Bytes → State)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    {n k : Nat} (C : CampNK n k) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) (acc : List (Input × Bool)) :
    EndClock H h.log.length (gameNKAt sample code nc pc D decision C j xs hs q h acc) := by
  induction C generalizing j xs hs q h acc with
  | stop => trivial
  | ask a f ih =>
    simpa only [List.length_append,List.length_singleton] using
      ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ acc
  | call f ih =>
    apply endClock_lift
    rw [track_eval]
    have result := endClock_invoke H (code (pc j)) _ _
      (fun reply hh => gameNKAt sample code nc pc D decision (f reply) (j+1)
        (_::xs) (_::hs) q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ acc)
      (fun reply hh => ih reply (j+1) _ _ q _ acc)
    simpa only [List.length_append] using result
  | submit P f ih =>
    apply endClock_subRun
    intro inp hh qq
    apply endClock_lift
    rw [track_eval]
    simpa only [List.length_append] using ih _ j xs hs qq _ _

/-- Case (a): an owning call completed by the actual cut is already available.
There is no observer trace parameter or supplied availability identification. -/
theorem genNK_completed_owner (node : NodeAddress) {n k : Nat}
    (tape : Nat → State) (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (decision : Decision) (H : Bytes → State) (i : Nat) (f : Round72.QueryCut)
    (cut : (Round72.cuts H (genNK node tape C D decision) [] [])[i]? = some f)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (completed : v.history.log.length + v.call.log.length ≤ i)
    (root : State) (owns : root ∈ (Round321.drawn node v.publicInput v.history v.call).roots) :
    v ∈ f.beforeCalls ∧
      root ∈ f.beforeCalls.flatMap (fun w => (Round321.drawn node w.publicInput w.history w.call).roots) := by
  have clock := gameNK_endClock H (Round196.sampleN tape) (callCodeN node tape)
    Round155.tape Round155.tape D decision C 0 [] [] 0 Round168.Fixed.initial []
  have prior := completed_at_cut H (genNK node tape C D decision) 0 clock [] [] i f cut
    v member (by simpa only [Nat.zero_add] using completed)
  exact ⟨prior,List.mem_flatMap.mpr ⟨v,prior,owns⟩⟩

#print axioms end_lower
#print axioms initial_calls_at_cut
#print axioms completed_at_cut
#print axioms endClock_lift
#print axioms endClock_invoke
#print axioms endClock_subRun
#print axioms gameNK_endClock
#print axioms genNK_completed_owner
end AspisRR.Round330
end
