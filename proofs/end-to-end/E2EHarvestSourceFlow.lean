import E2EHarvestFlowCost
import E2EPortHG1MorningEarlyCut
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


open AspisRefine.Payment AspisRefine AspisE2E.PortH.G3


open AspisE2E.PortH.G1.ReplyCut
open Aeneas.Std (Result)

def lower (c : ShaCall Unit) : FeedbackCut (FeedbackAnswer c) → Choice c.Answer
  | .stop out none => .inl (asShaAnswer c out)
  | .stop out (some ctx) => .inr (ctx, fun _ => asShaAnswer c out)
  | .ask ctx k => .inr (ctx, fun b => asShaAnswer c (k (.ok b)))

def returnedAt {X : Type} (H : Oracle) : FeedbackCut X → Prop
  | .stop _ _ => True
  | .ask ctx _ => ∃ out, observed (dig H) ctx = .ok out

theorem lower_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle)
    (c : ShaCall Unit) (cut : FeedbackCut (FeedbackAnswer c))
    (returned : returnedAt H cut) :
    resume (rustVerdict H) (lower c cut) = asShaAnswer c (cut.run (translatedFeedback H)) := by
  cases cut with
  | stop out ctx => cases ctx <;> rfl
  | ask ctx k =>
    obtain ⟨out,run⟩ := returned
    rw [FeedbackCut.run, translatedFeedback_returned D d contract H ctx out run]
    rfl

/-- The original return condition is needed only when neither the
source preflight nor the verifier's early path determined the response. -/
def resolvedAt {X : Type} (H : Oracle) : FeedbackCut X → Prop
  | .stop _ _ => True
  | .ask ctx _ => earlyFeedback ctx = none → ∃ out, observed (dig H) ctx = .ok out

theorem resolved_of_returned {X : Type} (H : Oracle) (cut : FeedbackCut X)
    (ok : returnedAt H cut) : resolvedAt H cut := by
  cases cut with
  | stop => trivial
  | ask => exact fun _ => ok

theorem lower_resolved (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle)
    (c : ShaCall Unit) (cut : FeedbackCut (FeedbackAnswer c))
    (ok : resolvedAt H cut) :
    resume (rustVerdict H) (lower c cut.resolveEarly) =
      asShaAnswer c (cut.run (translatedFeedback H)) := by
  rw [← FeedbackCut.resolveEarly_exact cut H]
  apply lower_exact D d contract
  cases cut with
  | stop => trivial
  | ask ctx k =>
    cases h : earlyFeedback ctx with
    | none =>
      simp only [FeedbackCut.resolveEarly,h]
      exact ok h
    | some stored => simp only [FeedbackCut.resolveEarly,h,returnedAt]

theorem lower_context (c : ShaCall Unit) (cut : FeedbackCut (FeedbackAnswer c)) :
    issued (lower c cut) = cut.context := by
  cases cut with
  | stop out ctx => cases ctx <;> rfl
  | ask => rfl

variable (dc : DataCells) (lc : LamportCells)
def sourcePrep : Prepare := fun c =>
  bind (shaCallCut dc lc c) fun cut => .done (lower c cut.resolveEarly)

theorem source_eval (H : Oracle) (c : ShaCall Unit) :
    eval H (sourcePrep dc lc c) =
      ((eval H (shaCallCut dc lc c)).1, lower c (eval H (shaCallCut dc lc c)).2.resolveEarly) := by
  simp only [sourcePrep, eval_bind, eval, List.append_nil]

def prompt (H : Oracle) (f : ShaFrame Unit) : Nat :=
  (eval H (shaCallCut dc lc f.call)).2.context.toList.length

theorem source_prompt (H : Oracle) (f : ShaFrame Unit) :
    promptCount (sourcePrep dc lc) H f = prompt dc lc H f := by
  rw [promptCount, source_eval, prompt]
  simp only [lower_context, FeedbackCut.resolveEarly_context]

private theorem retained {X : Type} (cut : FeedbackCut X) (H : Oracle) :
    (cut.returnedContexts (translatedFeedback H)).Sublist cut.context.toList := by
  unfold FeedbackCut.returnedContexts
  split
  · exact List.Sublist.refl _
  all_goals exact List.nil_sublist _

theorem source_matched (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle)
    (pad : EntryContext) (f : ShaFrame Unit)
    (answer : f.answer = f.call.run dc lc H)
    (sys : f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1)
    (returned : resolvedAt H (eval H (shaCallCut dc lc f.call)).2) :
    matchedFrame (sourcePrep dc lc) dc lc H pad f := by
  obtain ⟨result, history, length⟩ := shaCallCut_exact dc lc H f.call
  obtain ⟨tail,split,_,_⟩ := (ShaCall.canonicalProgram_spec dc lc H f.call).2
  refine ⟨?_, ?_, ?_⟩
  · unfold agrees
    rw [source_eval]
    exact ⟨⟨tail, by dsimp only; rw [history, sys, split]⟩,
      (lower_resolved D d contract H _ _ returned).trans (result.trans answer.symm)⟩
  · rw [source_eval]
    exact length
  · rw [source_eval]
    dsimp only
    rw [lower_context, FeedbackCut.resolveEarly_context]
    have same := shaCallCut_frame_contexts dc lc H f.call pad f.own f.syscalls
    dsimp only at same
    rw [result, ← answer] at same
    rw [same]
    exact retained _ H


def ownAndPrep (H : Oracle) (f : ShaFrame Unit) : Nat :=
  f.own.length + (f.call.poolHistory H).length

private theorem source_cost (H : Oracle) (pad : EntryContext) (fs : List (ShaFrame Unit))
    (ok : ∀ f ∈ fs, matchedFrame (sourcePrep dc lc) dc lc H pad f) :
    ticksCost (fs.map (frameTick (sourcePrep dc lc))) = (fs.map (ownAndPrep H)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have rest := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    have head := frameTick_exact _ H f (ok f List.mem_cons_self).1
    simp only [ticksCost, List.map_cons, head, List.sum_cons, List.length_append, source_eval,
      (shaCallCut_exact dc lc H f.call).2.1, ownAndPrep] at rest ⊢
    rw [rest]

theorem source_compile {S : Type} (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (pad : EntryContext)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (s : S) (Q B k : Nat) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s [])).2
    let prep := sourcePrep dc lc
    let xs := fs.map (frameTick prep)
    (∀ f ∈ fs, resolvedAt H (eval H (shaCallCut dc lc f.call)).2) →
    (fs.map (ownAndPrep H)).sum ≤ Q + 11*B →
    (fs.map (prompt dc lc H)).sum ≤ k →
    xs = timeline (nextFlow prep select step) H (rustVerdict H) n (s,[]) ∧
    ticksCost xs ≤ Q + 11*B ∧ (entries xs).length ≤ k ∧
    (receiptContexts dc lc pad fs).Sublist (entries xs) := by
  intro fs prep xs returned sha count
  have matched : ∀ f ∈ fs, matchedFrame prep dc lc H pad f := by
    intro f h
    obtain ⟨answer,sys⟩ := (canonicalShaCampaign_trace dc lc select step H n s []).2.2 f h
    exact source_matched dc lc D d contract H pad f answer sys (returned f h)
  obtain ⟨_,len,kept⟩ := combine_frames prep dc lc H pad fs matched
  have same : promptCount prep H = prompt dc lc H := funext (source_prompt dc lc H)
  rw [same] at len
  exact ⟨flow_alignment prep select step dc lc H n s [] (fun f h => (matched f h).1),
    (source_cost dc lc H pad fs matched).trans_le sha, len.trans_le count, kept⟩

#print axioms resolved_of_returned
#print axioms lower_resolved
#print axioms source_compile
#print axioms source_prompt
#print axioms source_matched
end AspisE2E.Interactive
