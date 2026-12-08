import R2LEffectsWritePaths

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- All native reservation errors: create-new failed with a non-duplicate
classification, or one reached write/sync failed after creation. -/
theorem ledger_error_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state final : F) (digest nonce : Array U8 32#usize) (error : Err) :
    ledgerReservation fs state digest nonce = ok (.Err error,final) ↔
    ∃ filename, reservation_name nonce = ok filename ∧
      ((fs.create_new state filename RESERVATION_FILE_MODE = ok (.Err error,final) ∧
        fs.already_exists error = ok false) ∨
       ∃ file next, fs.create_new state filename RESERVATION_FILE_MODE = ok (.Ok file,next) ∧
        LedgerWriteError fs next file
          [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce] error final) := by
  constructor
  · intro returned
    obtain ⟨filename,hn,hc⟩ := (ledger_bind_ok_iff _ _ _).mp returned
    obtain ⟨⟨created,next⟩,hcreate,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp hc
    refine ⟨filename,hn,?_⟩
    cases created with
    | Err failure =>
        obtain ⟨duplicate,hd,hresult⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases duplicate with
        | true => simp_all
        | false =>
            have eq : failure = error ∧ next = final := by simpa using hresult
            rcases eq with ⟨rfl,rfl⟩
            exact Or.inl ⟨hcreate,hd⟩
    | Ok file =>
        obtain ⟨⟨result,finish⟩,hw,heq⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases result with
        | Ok unit => simp_all
        | Err failure =>
            have eq : failure = error ∧ finish = final := by simpa using heq
            rcases eq with ⟨rfl,rfl⟩
            exact Or.inr ⟨file,next,hcreate,(ledger_write_error_iff fs next _ file _ _).mp hw⟩
  · rintro ⟨filename,hn,⟨hc,hd⟩ | ⟨file,next,hc,path⟩⟩
    · simp [ledgerReservation,hn,hc,hd]
    · simp [ledgerReservation,hn,hc,ledger_write_error_sound path]

/-- Refusal by the Boolean store has two disjoint native-state forms. A
filesystem error is never silently identified with a duplicate reservation. -/
theorem ledger_adapt_refused_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (out : Result ((core.result.Result Bool Err) × F)) (store : NonceLedger F File Err Kind) :
    ledgerAdapt fs out = ok (false,store) ↔
      (∃ final, out = ok (.Ok false,final) ∧ store = { fs := final, last_error := none }) ∨
      (∃ final error kind, out = ok (.Err error,final) ∧ fs.error_kind error = ok kind ∧
        store = { fs := final, last_error := some kind }) := by
  constructor
  · intro returned
    obtain ⟨⟨result,final⟩,hr,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp returned
    cases result with
    | Ok reserved =>
        cases reserved with
        | true => simp_all
        | false =>
            have eq : ({ fs := final, last_error := none } : NonceLedger F File Err Kind) = store := by simpa using hrest
            exact Or.inl ⟨final,hr,eq.symm⟩
    | Err error =>
        obtain ⟨kind,hkind,heq⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        have eq : ({ fs := final, last_error := some kind } : NonceLedger F File Err Kind) = store := by simpa using heq
        exact Or.inr ⟨final,error,kind,hr,hkind,eq.symm⟩
  · rintro (⟨final,hr,rfl⟩ | ⟨final,error,kind,hr,hkind,rfl⟩)
    · simp [ledgerAdapt,hr]
    · simp [ledgerAdapt,hr,hkind]

/-- Native returning refusal classification, attached to the exact source
adapter. Outer failure/divergence remain covered by native_store_trace_iff. -/
theorem native_store_refused_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (self store : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize) :
    NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve fs self digest nonce = ok (false,store) ↔
      (∃ final, ledgerReservation fs self.fs digest nonce = ok (.Ok false,final) ∧
        store = { fs := final, last_error := none }) ∨
      (∃ final error kind, ledgerReservation fs self.fs digest nonce = ok (.Err error,final) ∧
        fs.error_kind error = ok kind ∧ store = { fs := final, last_error := some kind }) := by
  rw [ledger_store_adapter]
  exact ledger_adapt_refused_iff fs _ store

#print axioms ledger_error_iff
#print axioms ledger_adapt_refused_iff
#print axioms native_store_refused_iff
end PTOP.R2L
end
