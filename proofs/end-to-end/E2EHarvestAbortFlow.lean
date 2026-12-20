import E2EHarvestSourceFlow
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


variable (dc : DataCells) (lc : LamportCells) {S : Type}
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)

/-- Only a nonterminal unresolved aborted ask can require extra evidence. Compare
the driver state used for subsequent choices, leaving real records intact. -/
def AbortPath (H : Oracle) : S → List (ShaFrame Unit) → Prop
  | _, [] => True
  | s, f::fs =>
    (fs ≠ [] → ¬ resolvedAt H (eval H (shaCallCut dc lc f.call)).2 →
      step s f.call (resume (rustVerdict H) (eval H (sourcePrep dc lc f.call)).2) =
      step s f.call f.answer) ∧
    AbortPath H (step s f.call f.answer) fs

theorem terminal_path (H : Oracle) (s : S) (f : ShaFrame Unit) :
    AbortPath dc lc step H s [f] := ⟨fun h => absurd rfl h, trivial⟩

theorem resolved_path (H : Oracle) (s : S) (fs : List (ShaFrame Unit))
    (ok : ∀ f ∈ fs, resolvedAt H (eval H (shaCallCut dc lc f.call)).2) :
    AbortPath dc lc step H s fs := by
  induction fs generalizing s with
  | nil => trivial
  | cons f fs ih =>
    exact ⟨fun _ h => absurd (ok f List.mem_cons_self) h,
      ih _ (fun x hx => ok x (List.mem_cons_of_mem _ hx))⟩

theorem returned_path (H : Oracle) (s : S) (fs : List (ShaFrame Unit))
    (ok : ∀ f ∈ fs, returnedAt H (eval H (shaCallCut dc lc f.call)).2) :
    AbortPath dc lc step H s fs :=
  resolved_path dc lc step H s fs (fun f h => resolved_of_returned _ _ (ok f h))

theorem source_tick (H : Oracle) (f : ShaFrame Unit)
    (sys : f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    frameTick (sourcePrep dc lc) f =
      (f.own ++ (eval H (sourcePrep dc lc f.call)).1,
       issued (eval H (sourcePrep dc lc f.call)).2) := by
  obtain ⟨tail,split,_,_⟩ := (ShaCall.canonicalProgram_spec dc lc H f.call).2
  have h : (eval H (sourcePrep dc lc f.call)).1 ++ tail = f.syscalls := by
    rw [source_eval, sys, split]
    simp only [(shaCallCut_exact dc lc H f.call).2.1]
  unfold frameTick
  rw [← h, consume_prefix]

theorem abort_alignment (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle)
    (n : Nat) (s : S) (own : ShaHistory) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s own)).2
    AbortPath dc lc step H s fs →
    fs.map (frameTick (sourcePrep dc lc)) =
      timeline (nextFlow (sourcePrep dc lc) select step) H (rustVerdict H) n (s,own) := by
  induction n generalizing s own with
  | zero => intro _ _; rfl
  | succ n ih =>
    rw [canonicalShaCampaign, timeline, nextFlow, eval_bind, OracleProgramRecording.eval_record]
    simp only [canonicalShaCampaign, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil, List.map_cons, timeline, nextFlow]
    rw [OracleProgramRecording.eval_record]
    generalize eval H (select s own) = a

    generalize hr : eval H (a.2.canonicalProgram dc lc) = r
    intro all
    let f : ShaFrame Unit := ⟨a.2,r.2,a.1,r.1⟩
    obtain ⟨same,rest⟩ := all
    have sys : f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1 :=
      congrArg Prod.fst hr.symm
    rw [source_tick dc lc H f sys, ih _ _ rest]
    dsimp only [f]
    cases n with
    | zero =>
      generalize eval H (sourcePrep dc lc a.2) = z
      rcases z with ⟨log, ans | ⟨c,k⟩⟩ <;> rfl
    | succ m =>
      have out : step s a.2 (resume (rustVerdict H) (eval H (sourcePrep dc lc a.2)).2) =
          step s a.2 r.2 := by
        by_cases ok : resolvedAt H (eval H (shaCallCut dc lc a.2)).2
        · have answer : r.2 = a.2.run dc lc H :=
            (congrArg Prod.snd hr.symm).trans (ShaCall.canonicalProgram_spec dc lc H a.2).1
          rw [source_eval]
          exact congrArg (step s a.2) ((lower_resolved D d contract H _ _ ok).trans
            ((shaCallCut_exact dc lc H a.2).1.trans answer.symm))
        · apply same _ ok
          simp only [canonicalShaCampaign, eval_bind, eval]
          exact List.cons_ne_nil _ _
      generalize eval H (sourcePrep dc lc a.2) = z at out ⊢
      rcases z with ⟨log, ans | ⟨c,k⟩⟩ <;> simp only [issued, resume] at out ⊢ <;> rw [out]

#print axioms terminal_path
#print axioms resolved_path
#print axioms returned_path
#print axioms abort_alignment
end AspisE2E.Interactive
