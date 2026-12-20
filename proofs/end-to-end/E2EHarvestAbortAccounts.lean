import E2EHarvestAbortFlow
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

variable (dc : DataCells) (lc : LamportCells)
private theorem cut_retained {X : Type} (cut : FeedbackCut X) (H : Oracle) :
    (cut.returnedContexts (translatedFeedback H)).Sublist cut.context.toList := by
  unfold FeedbackCut.returnedContexts
  split
  · exact List.Sublist.refl _
  all_goals exact List.nil_sublist _


theorem abort_accounts (H : Oracle) (pad : EntryContext) (fs : List (ShaFrame Unit))
    (ok : ∀ f ∈ fs, f.answer = f.call.run dc lc H ∧
      f.syscalls = (eval H (f.call.canonicalProgram dc lc)).1) :
    let xs := fs.map (frameTick (sourcePrep dc lc))
    ticksCost xs = (fs.map (ownAndPrep H)).sum ∧
    (entries xs).length = (fs.map (prompt dc lc H)).sum ∧
    (receiptContexts dc lc pad fs).Sublist (entries xs) := by
  induction fs with
  | nil => exact ⟨rfl,rfl,.slnil⟩
  | cons f fs ih =>
    obtain ⟨answer,sys⟩ := ok f List.mem_cons_self
    obtain ⟨amount,len,order⟩ := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    have head := source_tick dc lc H f sys
    have first : entries ((f::fs).map (frameTick (sourcePrep dc lc))) =
        (eval H (shaCallCut dc lc f.call)).2.context.toList ++
          entries (fs.map (frameTick (sourcePrep dc lc))) := by
      rw [List.map_cons, head, source_eval]
      simp only [entries, List.filterMap_cons, lower_context, FeedbackCut.resolveEarly_context]
      cases (eval H (shaCallCut dc lc f.call)).2.context <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [ticksCost, List.map_cons, head, List.sum_cons, List.length_append, source_eval,
        (shaCallCut_exact dc lc H f.call).2.1, ownAndPrep] at amount ⊢
      rw [amount]
    · rw [first, List.length_append, len]
      rfl
    · rw [first, receiptContexts, List.flatMap_cons, List.map_append]
      have same := shaCallCut_frame_contexts dc lc H f.call pad f.own f.syscalls
      dsimp only at same
      rw [(shaCallCut_exact dc lc H f.call).1, ← answer] at same
      rw [same]
      exact (cut_retained _ H).append order

theorem source_compile_aborts {S : Type} (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (pad : EntryContext)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (s : S) (Q B k : Nat) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n s [])).2
    let prep := sourcePrep dc lc
    let xs := fs.map (frameTick prep)
    AbortPath dc lc step H s fs →
    (fs.map (ownAndPrep H)).sum ≤ Q + 11*B →
    (fs.map (prompt dc lc H)).sum ≤ k →
    xs = timeline (nextFlow prep select step) H (rustVerdict H) n (s,[]) ∧
    ticksCost xs ≤ Q + 11*B ∧ (entries xs).length ≤ k ∧
    (receiptContexts dc lc pad fs).Sublist (entries xs) := by
  intro fs prep xs path sha count

  obtain ⟨amount,len,kept⟩ := abort_accounts dc lc H pad fs
    (canonicalShaCampaign_trace dc lc select step H n s []).2.2
  exact ⟨abort_alignment dc lc select step D d contract H n s [] path,
    amount.trans_le sha, len.trans_le count, kept⟩

#print axioms abort_accounts
#print axioms source_compile_aborts
end AspisE2E.Interactive
