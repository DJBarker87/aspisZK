import R2LEffectsReservationTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- A returning bind must have a returning first callback, even in the native
ITree representation of Result. This does not assume callback totality. -/
theorem ledger_bind_ok_iff {A B : Type} (r : Result A) (k : A → Result B) (out : B) :
    Aeneas.Std.bind r k = ok out ↔ ∃ a, r = ok a ∧ k a = ok out := by
  rcases ledger_result_cases r with ⟨a,h⟩ | ⟨e,h⟩ | h <;> simp [h]

/-- Fresh reservation is exactly create-new plus three writes and both syncs
returning successfully. Intermediate and final states need not be equal. -/
theorem ledger_fresh_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state final : F) (digest nonce : Array U8 32#usize) :
    ledgerReservation fs state digest nonce = ok (.Ok true,final) ↔
    ∃ filename file next, reservation_name nonce = ok filename ∧
      fs.create_new state filename RESERVATION_FILE_MODE = ok (.Ok file,next) ∧
      ledgerWriteSync fs next file
        [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce] = ok (.Ok (),final) := by
  constructor
  · intro returned
    obtain ⟨filename,hn,hc⟩ := (ledger_bind_ok_iff _ _ _).mp returned
    obtain ⟨⟨created,next⟩,hcreate,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp hc
    cases created with
    | Err error =>
        obtain ⟨duplicate,hd,hresult⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases duplicate <;> simp_all
    | Ok file =>
        obtain ⟨⟨result,finish⟩,hw,heq⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases result with
        | Err error => simp_all
        | Ok unit =>
            cases unit
            have hf : finish = final := by simpa using congrArg (fun r => r) heq
            exact ⟨filename,file,next,hn,hcreate,hf ▸ hw⟩
  · rintro ⟨filename,file,next,hn,hcreate,hw⟩
    simp [ledgerReservation,hn,hcreate,hw]

/-- Duplicate refusal is exactly a failed create classified as already-exists.
No write or synchronization callback is needed in this branch. -/
theorem ledger_duplicate_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state final : F) (digest nonce : Array U8 32#usize) :
    ledgerReservation fs state digest nonce = ok (.Ok false,final) ↔
    ∃ filename error, reservation_name nonce = ok filename ∧
      fs.create_new state filename RESERVATION_FILE_MODE = ok (.Err error,final) ∧
      fs.already_exists error = ok true := by
  constructor
  · intro returned
    obtain ⟨filename,hn,hc⟩ := (ledger_bind_ok_iff _ _ _).mp returned
    obtain ⟨⟨created,next⟩,hcreate,hrest⟩ := (ledger_bind_ok_iff _ _ _).mp hc
    cases created with
    | Err error =>
        obtain ⟨duplicate,hd,hresult⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases duplicate with
        | false => simp_all
        | true =>
            have hf : next = final := by simpa using hresult
            exact ⟨filename,error,hn,hf ▸ hcreate,hd⟩
    | Ok file =>
        obtain ⟨⟨result,finish⟩,hw,heq⟩ := (ledger_bind_ok_iff _ _ _).mp hrest
        cases result <;> simp_all
  · rintro ⟨filename,error,hn,hcreate,hd⟩
    simp [ledgerReservation,hn,hcreate,hd]

#print axioms ledger_bind_ok_iff
#print axioms ledger_fresh_iff
#print axioms ledger_duplicate_iff
end PTOP.R2L
end
