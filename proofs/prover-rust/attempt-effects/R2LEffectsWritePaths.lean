import R2LEffectsLedgerOutcomes

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- A successful path records each successful write and both ordered syncs. -/
inductive LedgerWriteSuccess {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    F → File → List (Slice U8) → F → Prop where
  | sync {state file next final}
      (hf : fs.sync_file state file = ok (.Ok (),next))
      (hd : fs.sync_dir next = ok (.Ok (),final)) :
      LedgerWriteSuccess fs state file [] final
  | write {state file bytes tail next file' final}
      (hw : fs.write_all state file bytes = ok (.Ok (),next,file'))
      (rest : LedgerWriteSuccess fs next file' tail final) :
      LedgerWriteSuccess fs state file (bytes :: tail) final

/-- A native error occurs at one reached callback after a successful prefix.
The final state is that callback's returned state, with no rollback premise. -/
inductive LedgerWriteError {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    F → File → List (Slice U8) → Err → F → Prop where
  | fileSync {state file error final} (hf : fs.sync_file state file = ok (.Err error,final)) :
      LedgerWriteError fs state file [] error final
  | dirSync {state file next error final}
      (hf : fs.sync_file state file = ok (.Ok (),next))
      (hd : fs.sync_dir next = ok (.Err error,final)) :
      LedgerWriteError fs state file [] error final
  | writeError {state file bytes tail error final file'}
      (hw : fs.write_all state file bytes = ok (.Err error,final,file')) :
      LedgerWriteError fs state file (bytes :: tail) error final
  | writeNext {state file bytes tail next file' error final}
      (hw : fs.write_all state file bytes = ok (.Ok (),next,file'))
      (rest : LedgerWriteError fs next file' tail error final) :
      LedgerWriteError fs state file (bytes :: tail) error final

theorem ledger_write_success_sound {F File Err Kind : Type} {fs : NonceLedgerFs F File Err Kind}
    {state final : F} {file : File} {bytes : List (Slice U8)}
    (path : LedgerWriteSuccess fs state file bytes final) :
    ledgerWriteSync fs state file bytes = ok (.Ok (),final) := by
  induction path <;> simp_all [ledgerWriteSync]

theorem ledger_write_success_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state final : F) (file : File) (bytes : List (Slice U8)) :
    ledgerWriteSync fs state file bytes = ok (.Ok (),final) ↔ LedgerWriteSuccess fs state file bytes final := by
  constructor
  · intro returned
    induction bytes generalizing state file with
    | nil =>
        obtain ⟨⟨result,next⟩,hf,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp returned
        cases result with
        | Err error => simp_all
        | Ok unit =>
            cases unit
            exact .sync hf hrest
    | cons bytes tail ih =>
        obtain ⟨⟨result,next,file'⟩,hw,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp returned
        cases result with
        | Err error => simp_all
        | Ok unit =>
            cases unit
            exact .write hw (ih next file' hrest)
  · exact ledger_write_success_sound

theorem ledger_write_error_sound {F File Err Kind : Type} {fs : NonceLedgerFs F File Err Kind}
    {state final : F} {file : File} {bytes : List (Slice U8)} {error : Err}
    (path : LedgerWriteError fs state file bytes error final) :
    ledgerWriteSync fs state file bytes = ok (.Err error,final) := by
  induction path <;> simp_all [ledgerWriteSync]

theorem ledger_write_error_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state final : F) (file : File) (bytes : List (Slice U8)) (error : Err) :
    ledgerWriteSync fs state file bytes = ok (.Err error,final) ↔ LedgerWriteError fs state file bytes error final := by
  constructor
  · intro returned
    induction bytes generalizing state file with
    | nil =>
        obtain ⟨⟨result,next⟩,hf,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp returned
        cases result with
        | Err failure =>
            have eq : failure = error ∧ next = final := by simpa using hrest
            rcases eq with ⟨rfl,rfl⟩
            exact .fileSync hf
        | Ok unit =>
            cases unit
            exact .dirSync hf hrest
    | cons bytes tail ih =>
        obtain ⟨⟨result,next,file'⟩,hw,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp returned
        cases result with
        | Err failure =>
            have eq : failure = error ∧ next = final := by simpa using hrest
            rcases eq with ⟨rfl,rfl⟩
            exact .writeError hw
        | Ok unit =>
            cases unit
            exact .writeNext hw (ih next file' hrest)
  · exact ledger_write_error_sound

#print axioms ledger_write_success_sound
#print axioms ledger_write_success_iff
#print axioms ledger_write_error_sound
#print axioms ledger_write_error_iff
end PTOP.R2L
end
