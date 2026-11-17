import AspisRR60SemanticTransport
import AspisRR59AcceptedDefiners

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round61
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round57 Round58 Round59 Round50
open AspisR1 OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Tags on the original occurrence stream. Calls retain all read widths. -/
def sourceTags : List Cell → List VisitTrace.Origin := List.flatMap fun e =>
  match e with
  | .outside source _ _ => [source]
  | .call _ _ c => List.replicate c.log.length .simulator

theorem tags_seq {O R : Type} (H : Bytes → State) (P : Trace SRun O)
    (k : O → Trace SRun R) :
    (VisitTrace.run H (VisitTrace.seq P k)).2.2.1 =
      (VisitTrace.run H P).2.2.1 ++ (VisitTrace.run H (k (eval H (VisitTrace.erase P)).2)).2.2.1 := by
  induction P with
  | done o => rfl
  | ask source a next ih => simpa [VisitTrace.seq,VisitTrace.run,VisitTrace.erase,eval] using congrArg (List.cons source) (ih (H a))
  | visit x h c next ih => exact ih

theorem tags_lift {O : Type} (H : Bytes → State) (source : VisitTrace.Origin)
    (P : Program Bytes State O) :
    (VisitTrace.run H (VisitTrace.lift (Tape := SRun) source P)).2.2.1 =
      List.replicate (eval H P).1.length source := by
  induction P with
  | done o => rfl
  | ask a next ih => simpa [VisitTrace.lift,VisitTrace.run,eval,List.replicate_succ] using congrArg (List.cons source) (ih (H a))

theorem tags_outside (source : VisitTrace.Origin) (log : List (Bytes × State)) :
    sourceTags (log.map (fun av => Cell.outside source av.1 av.2)) =
      List.replicate log.length source := by
  induction log with
  | nil => rfl
  | cons av log ih => simpa [sourceTags,List.replicate_succ] using congrArg (List.cons source) ih

theorem tags_invoke {O : Type} (H : Bytes → State) (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code) (t : Fin n) (x : Public) (h : History)
    (agree : TableAgrees H h.table) (k : Reply → History → Trace SRun O)
    (tail : ∀ reply hh, TableAgrees H hh.table → sourceTags (scan H (k reply hh)) = (VisitTrace.run H (k reply hh)).2.2.1) :
    sourceTags (scan H (VisitTrace.invoke (code t) x h k)) =
      (VisitTrace.run H (VisitTrace.invoke (code t) x h k)).2.2.1 := by
  have logged := provider.2 t x h H
  rw [complete_agrees H h.table agree] at logged
  simp only [VisitTrace.invoke,scan_seq,scan_lift_simulator,List.nil_append,
    VisitTrace.erase_lift,track_eval,scan,sourceTags,List.flatMap_cons]
  rw [tags_seq,tags_lift,track_eval]
  simp only [VisitTrace.run,VisitTrace.erase_lift,track_eval,scan,sourceTags,List.flatMap_cons]
  change List.replicate _ _ ++ sourceTags _ = _
  have good := track_agrees H (code t x h) h agree
  rw [track_eval] at good
  rw [tail _ _ good,logged.1]

theorem tags_game (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary) (j : Nat)
    (xs hs : List Public) (q : Nat) (h : History) (agree : TableAgrees H h.table) :
    sourceTags (scan H (VisitTrace.game sample code nc pc adv j xs hs q h)) =
      (VisitTrace.run H (VisitTrace.game sample code nc pc adv j xs hs q h)).2.2.1 := by
  induction adv generalizing j xs hs q h with
  | output f => rfl
  | hash a k ih =>
    simpa [VisitTrace.game,scan,sourceTags,VisitTrace.run] using congrArg (List.cons VisitTrace.Origin.adversary)
      (ih (H a) j xs hs (q+1) ⟨put h.table a (H a),h.log ++ [(a,H a)],h.replies⟩ (agrees_put H h.table agree a))
  | prove x w k ih =>
    by_cases rel : LiteralProtocol.relation x w
    · simp only [VisitTrace.game,if_pos rel]
      apply tags_invoke H n c code provider (pc j) x h agree
      intro reply hh good
      exact ih reply (j+1) (x::xs) hs q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good
    · simp only [VisitTrace.game,if_neg rel]
      exact ih none (j+1) (x::xs) hs q ⟨h.table,h.log,h.replies ++ [none]⟩ agree
  | prove_h i k ih =>
    simp only [VisitTrace.game,scan_seq,VisitTrace.erase_lift,track_eval]
    rw [scan_lift_outside H .sampler (by decide),sourceTags,List.flatMap_append]
    rw [tags_seq,tags_lift,VisitTrace.erase_lift,track_eval]
    have good := track_agrees H (sample i (nc j)) h agree
    rw [track_eval] at good
    rw [← sourceTags,tags_outside]
    congr 1
    apply tags_invoke H n c code provider (pc j) _ _ good
    intro reply hh good
    exact ih reply (j+1) _ _ q ⟨hh.table,hh.log,hh.replies ++ [reply]⟩ good

theorem operational_tags (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let T := VisitTrace.experiment D d (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    sourceTags (scan H T) = (VisitTrace.run H T).2.2.1 := by
  intro T
  have head := tags_game H n c sample code provider nc pc adv 0 [] [] 0
    ⟨emptyTable,[],[]⟩ (by intro a v hv; cases hv)
  simp only [T,VisitTrace.experiment,scan_seq,VisitTrace.erase_lift,scan]
  rw [scan_lift_outside H .verifier (by decide)]
  simp only [List.append_nil,sourceTags,List.flatMap_append]
  rw [tags_seq,tags_seq]
  simp only [VisitTrace.run,List.append_nil]
  rw [← sourceTags,head,tags_lift,tags_outside]
  simp [scan,sourceTags]

#print axioms operational_tags
#print axioms tags_seq
#print axioms tags_lift
#print axioms tags_outside
#print axioms tags_invoke
#print axioms tags_game
end AspisRR.Round61
end
