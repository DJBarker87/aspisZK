import E2EHarvestLiveSolvency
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

abbrev Choice (X : Type) := X ⊕ (EntryContext × (Bool → X))
abbrev Prepare := (c : ShaCall Unit) → Program Bytes State (Choice c.Answer)

def resume {X : Type} (reply : EntryContext → Bool) : Choice X → X
  | .inl r => r
  | .inr (c,k) => k (reply c)

def issued {X : Type} : Choice X → Option EntryContext
  | .inl _ => none
  | .inr (c,_) => some c

/-- Consume only the preparation queries from a canonical syscall tape.
The verifier suffix may be nonempty, and keys are checked in order. -/
def consume {X : Type} : Program Bytes State X → ShaHistory → Option (ShaHistory × X)
  | .done x, _ => some ([],x)
  | .ask i k, (j,y)::rest =>
    if i = j then (consume (k y) rest).map (fun r => ((j,y)::r.1,r.2)) else none
  | .ask _ _, [] => none

theorem consume_prefix {X : Type} (H : Oracle) (p : Program Bytes State X) (tail : ShaHistory) :
    consume p ((eval H p).1 ++ tail) = some (eval H p) := by
  induction p with
  | done => rfl
  | ask i k ih => simp only [eval, List.cons_append, consume, ite_true, ih, Option.map_some]

variable {S : Type} (prep : Prepare)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)

def frameTick (f : ShaFrame Unit) : Tick :=
  match consume (prep f.call) f.syscalls with
  | none => (f.own,none)
  | some r => (f.own ++ r.1, issued r.2)

def nextFlow : Flow (S × ShaHistory) := fun state =>
  bind (OracleProgramRecording.record (select state.1 state.2)) fun a =>
  bind (prep a.2) fun choice =>
    let update := fun answer => (step state.1 a.2 answer, state.2 ++ a.1)
    .done (match choice with
      | .inl answer => .inl (update answer)
      | .inr (c,k) => .inr (c, fun b => update (k b)))

def agrees (H : Oracle) (f : ShaFrame Unit) : Prop :=
  let r := eval H (prep f.call)
  r.1.IsPrefix f.syscalls ∧ resume (rustVerdict H) r.2 = f.answer

theorem frameTick_exact (H : Oracle) (f : ShaFrame Unit) (ok : agrees prep H f) :
    frameTick prep f =
      (f.own ++ (eval H (prep f.call)).1, issued (eval H (prep f.call)).2) := by
  obtain ⟨suffix,h⟩ := ok.1
  unfold frameTick
  rw [← h, consume_prefix]

theorem flow_alignment (dc : DataCells) (lc : LamportCells) (H : Oracle)
    (n : Nat) (s : S) (own : ShaHistory) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s own)).2
    (∀ f ∈ fs, agrees prep H f) →
    fs.map (frameTick prep) = timeline (nextFlow prep select step) H (rustVerdict H) n (s,own) := by
  induction n generalizing s own with
  | zero => intro _ _; rfl
  | succ n ih =>
    rw [canonicalShaCampaign, timeline, nextFlow, eval_bind, OracleProgramRecording.eval_record]
    simp only [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil, List.map_cons, timeline, nextFlow]
    rw [OracleProgramRecording.eval_record]
    generalize eval H (select s own) = a
    generalize eval H (a.2.canonicalProgram dc lc) = r
    intro all
    let f : ShaFrame Unit := ⟨a.2,r.2,a.1,r.1⟩
    have head : agrees prep H f := all _ List.mem_cons_self
    have out : resume (rustVerdict H) (eval H (prep a.2)).2 = r.2 := head.2
    rw [frameTick_exact prep H f head, ih _ _ (fun x hx => all x (List.mem_cons_of_mem _ hx))]
    dsimp only [f]
    generalize eval H (prep a.2) = z at out ⊢
    rcases z with ⟨log, ans | ⟨c,k⟩⟩ <;> simp only [issued, resume] at out ⊢ <;> rw [out]

#print axioms frameTick_exact
#print axioms flow_alignment
end AspisE2E.Interactive
