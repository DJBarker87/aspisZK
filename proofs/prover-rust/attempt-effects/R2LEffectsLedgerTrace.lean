import R2LEffectsLedger

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Callback observations include the input state and the complete returned
result. A failed write may return a changed filesystem and file handle. -/
inductive LedgerWriteEvent (F File Err : Type) where
  | write (state : F) (file : File) (bytes : Slice U8)
      (returned : Result ((core.result.Result Unit Err) × F × File))
  | fileSync (state : F) (file : File)
      (returned : Result ((core.result.Result Unit Err) × F))
  | dirSync (state : F) (returned : Result ((core.result.Result Unit Err) × F))

/-- An independent, fail-fast trace relation. Only successful writes continue;
file sync precedes directory sync, and no callback follows a failed callback.
The relation covers native errors as well as outer Aeneas failure/divergence. -/
inductive LedgerWriteTrace {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    F → File → List (Slice U8) → List (LedgerWriteEvent F File Err) →
    Result ((core.result.Result Unit Err) × F) → Prop where
  | writeFail {s f b bs e} (h : fs.write_all s f b = fail e) :
      LedgerWriteTrace fs s f (b :: bs) [.write s f b (fail e)] (fail e)
  | writeDiv {s f b bs} (h : fs.write_all s f b = div) :
      LedgerWriteTrace fs s f (b :: bs) [.write s f b div] div
  | writeError {s f b bs e next file} (h : fs.write_all s f b = ok (.Err e,next,file)) :
      LedgerWriteTrace fs s f (b :: bs) [.write s f b (ok (.Err e,next,file))] (ok (.Err e,next))
  | writeNext {s f b bs next file events out} (h : fs.write_all s f b = ok (.Ok (),next,file))
      (tail : LedgerWriteTrace fs next file bs events out) :
      LedgerWriteTrace fs s f (b :: bs) (.write s f b (ok (.Ok (),next,file)) :: events) out
  | syncFail {s f e} (h : fs.sync_file s f = fail e) :
      LedgerWriteTrace fs s f [] [.fileSync s f (fail e)] (fail e)
  | syncDiv {s f} (h : fs.sync_file s f = div) :
      LedgerWriteTrace fs s f [] [.fileSync s f div] div
  | syncError {s f e next} (h : fs.sync_file s f = ok (.Err e,next)) :
      LedgerWriteTrace fs s f [] [.fileSync s f (ok (.Err e,next))] (ok (.Err e,next))
  | syncNext {s f next out} (h : fs.sync_file s f = ok (.Ok (),next))
      (hd : fs.sync_dir next = out) :
      LedgerWriteTrace fs s f [] [.fileSync s f (ok (.Ok (),next)),.dirSync next out] out

theorem ledger_write_trace_sound {F File Err Kind : Type} {fs : NonceLedgerFs F File Err Kind}
    {s : F} {f : File} {bs : List (Slice U8)} {events : List (LedgerWriteEvent F File Err)}
    {out : Result ((core.result.Result Unit Err) × F)}
    (trace : LedgerWriteTrace fs s f bs events out) : ledgerWriteSync fs s f bs = out := by
  induction trace <;> simp_all [ledgerWriteSync]

/-- The current native RustEffect has only non-resuming failures. -/
theorem ledger_result_cases {A : Type} (r : Result A) :
    (∃ a, r = ok a) ∨ (∃ e, r = fail e) ∨ r = div := by
  cases r with
  | ret a => exact Or.inl ⟨a,rfl⟩
  | div => exact Or.inr (Or.inr rfl)
  | vis effect k =>
      cases effect with
      | fail e =>
          have empty : k = PEmpty.elim := funext (fun x => nomatch x)
          subst k
          exact Or.inr (Or.inl ⟨e,rfl⟩)

theorem ledger_write_trace_complete {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (s : F) (f : File) (bs : List (Slice U8)) :
    ∃ events, LedgerWriteTrace fs s f bs events (ledgerWriteSync fs s f bs) := by
  induction bs generalizing s f with
  | nil =>
      rcases ledger_result_cases (fs.sync_file s f) with ⟨⟨result,next⟩,h⟩ | ⟨e,h⟩ | h
      · cases result with
        | Err e => exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.syncError h⟩
        | Ok unit =>
            cases unit
            exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.syncNext h rfl⟩
      · exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.syncFail h⟩
      · exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.syncDiv h⟩
  | cons b bs ih =>
      rcases ledger_result_cases (fs.write_all s f b) with ⟨⟨result,next,file⟩,h⟩ | ⟨e,h⟩ | h
      · cases result with
        | Err e => exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.writeError (bs := bs) h⟩
        | Ok unit =>
            cases unit
            obtain ⟨events,trace⟩ := ih next file
            exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.writeNext h trace⟩
      · exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.writeFail (bs := bs) h⟩
      · exact ⟨_, by simpa [ledgerWriteSync,h] using LedgerWriteTrace.writeDiv (bs := bs) h⟩

theorem ledger_write_trace_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (s : F) (f : File) (bs : List (Slice U8)) (out : Result ((core.result.Result Unit Err) × F)) :
    (∃ events, LedgerWriteTrace fs s f bs events out) ↔ ledgerWriteSync fs s f bs = out := by
  constructor
  · rintro ⟨events,trace⟩
    exact ledger_write_trace_sound trace
  · intro eq
    rw [← eq]
    exact ledger_write_trace_complete fs s f bs

#print axioms ledger_result_cases
#print axioms ledger_write_trace_sound
#print axioms ledger_write_trace_complete
#print axioms ledger_write_trace_iff
end PTOP.R2L
end
