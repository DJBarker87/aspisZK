import E2EHarvestRichTimeline
import E2EHarvestAbortAccounts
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

namespace Rich
abbrev Choice (X : Type) := X ⊕ (EntryContext × (FeedbackSymbol → X))
abbrev Prepare := (c : ShaCall Unit) → Program Bytes State (Choice c.Answer)

def resume {X : Type} (reply : EntryContext → FeedbackSymbol) : Choice X → X
  | .inl r => r
  | .inr (c,k) => k (reply c)

def issued {X : Type} : Choice X → Option EntryContext
  | .inl _ => none
  | .inr (c,_) => some c

def lower (c : ShaCall Unit) : FeedbackCut (FeedbackAnswer c) → Choice c.Answer
  | .stop out none => .inl (asShaAnswer c out)
  | .stop out (some ctx) => .inr (ctx, fun _ => asShaAnswer c out)
  | .ask ctx k => .inr (ctx, fun b => asShaAnswer c (k (decodeFeedback b)))

def source (H : Oracle) (c : EntryContext) := encodeFeedback (translatedFeedback H c)

theorem lower_full (H : Oracle) (c : ShaCall Unit) (cut : FeedbackCut (FeedbackAnswer c)) :
    resume (source H) (lower c cut) = asShaAnswer c (cut.run (translatedFeedback H)) := by
  cases cut with
  | stop out ctx => cases ctx <;> rfl
  | ask ctx k => simp only [lower,resume,source,decode_encodeFeedback,FeedbackCut.run]

def prepare (dc : DataCells) (lc : LamportCells) : Prepare := fun c =>
  bind (shaCallCut dc lc c) fun cut => .done (lower c cut)

theorem prepared (dc : DataCells) (lc : LamportCells) (H : Oracle) (c : ShaCall Unit) :
    let a := eval H (prepare dc lc c)
    let b := eval H (sourcePrep dc lc c)
    a.1 = b.1 ∧ issued a.2 = Interactive.issued b.2 ∧ resume (source H) a.2 = c.run dc lc H := by
  simp only [prepare,eval_bind,eval,List.append_nil,source_eval,Interactive.lower_context,
    FeedbackCut.resolveEarly_context,lower_full,(shaCallCut_exact dc lc H c).1]
  cases (eval H (shaCallCut dc lc c)).2 with
  | stop out ctx => cases ctx <;> simp [lower,issued,FeedbackCut.context]
  | ask => simp [lower,issued,FeedbackCut.context]

variable {S : Type} (prep : Prepare)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)

def nextFlow : Flow (S × ShaHistory) := fun state =>
  bind (OracleProgramRecording.record (select state.1 state.2)) fun a =>
  bind (prep a.2) fun choice =>
    let update := fun answer => (step state.1 a.2 answer, state.2 ++ a.1)
    .done (match choice with
      | .inl answer => .inl (update answer)
      | .inr (c,k) => .inr (c, fun b => update (k b)))


theorem full_alignment (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (n : Nat) (s : S) (own : ShaHistory) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s own)).2
    fs.map (frameTick (sourcePrep dc lc)) =
      timeline (nextFlow (prepare dc lc) select step) H (source H) n (s,own) := by
  induction n generalizing s own with
  | zero => rfl
  | succ n ih =>
    rw [canonicalShaCampaign, timeline, nextFlow, eval_bind, OracleProgramRecording.eval_record]
    simp only [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil, List.map_cons, timeline, nextFlow]
    rw [OracleProgramRecording.eval_record]
    generalize eval H (select s own) = a
    generalize hr : eval H (a.2.canonicalProgram dc lc) = r
    let f : ShaFrame Unit := ⟨a.2,r.2,a.1,r.1⟩
    have sys : f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1 :=
      congrArg Prod.fst hr.symm
    rw [source_tick dc lc H f sys, ih]
    dsimp only [f]
    obtain ⟨reads,ctx,out⟩ := prepared dc lc H a.2
    have answer : r.2 = a.2.run dc lc H :=
      (congrArg Prod.snd hr.symm).trans (ShaCall.canonicalProgram_spec dc lc H a.2).1
    rw [← reads,← ctx,answer,← out]
    generalize eval H (prepare dc lc a.2) = z
    rcases z with ⟨log, ans | ⟨c,k⟩⟩ <;> rfl

#print axioms prepared
#print axioms full_alignment
end Rich
end AspisE2E.Interactive
