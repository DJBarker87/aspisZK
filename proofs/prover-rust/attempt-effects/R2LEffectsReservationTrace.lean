import R2LEffectsLedgerTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

inductive LedgerReservationEvent (F File Err : Type) where
  | filename (nonce : Array U8 32#usize) (returned : Result (Array U8 69#usize))
  | create (state : F) (filename : Array U8 69#usize)
      (returned : Result ((core.result.Result File Err) × F))
  | duplicate (error : Err) (returned : Result Bool)
  | write (event : LedgerWriteEvent F File Err)

def ledgerCreatedResult {F Err : Type}
    (result : Result ((core.result.Result Unit Err) × F)) :
    Result ((core.result.Result Bool Err) × F) := do
  let (r,s) ← result
  ok ((match r with | .Ok _ => .Ok true | .Err e => .Err e),s)

def ledgerCreateError {F Err : Type} (state : F) (error : Err) (duplicate : Result Bool) :
    Result ((core.result.Result Bool Err) × F) := do
  let found ← duplicate
  ok ((if found then .Ok false else .Err error),state)

/-- Reservation observations. The SHA filename computation is symbolic; the
create mode is the source constant, and write observations are ordered. -/
inductive LedgerReservationTrace {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : F) (digest nonce : Array U8 32#usize) :
    List (LedgerReservationEvent F File Err) → Result ((core.result.Result Bool Err) × F) → Prop where
  | nameFail {e} (h : reservation_name nonce = fail e) :
      LedgerReservationTrace fs state digest nonce [.filename nonce (fail e)] (fail e)
  | nameDiv (h : reservation_name nonce = div) :
      LedgerReservationTrace fs state digest nonce [.filename nonce div] div
  | createFail {filename e} (hn : reservation_name nonce = ok filename)
      (hc : fs.create_new state filename RESERVATION_FILE_MODE = fail e) :
      LedgerReservationTrace fs state digest nonce
        [.filename nonce (ok filename),.create state filename (fail e)] (fail e)
  | createDiv {filename} (hn : reservation_name nonce = ok filename)
      (hc : fs.create_new state filename RESERVATION_FILE_MODE = div) :
      LedgerReservationTrace fs state digest nonce
        [.filename nonce (ok filename),.create state filename div] div
  | createError {filename e next} (hn : reservation_name nonce = ok filename)
      (hc : fs.create_new state filename RESERVATION_FILE_MODE = ok (.Err e,next)) :
      LedgerReservationTrace fs state digest nonce
        [.filename nonce (ok filename),.create state filename (ok (.Err e,next)),
          .duplicate e (fs.already_exists e)] (ledgerCreateError next e (fs.already_exists e))
  | created {filename file next events out} (hn : reservation_name nonce = ok filename)
      (hc : fs.create_new state filename RESERVATION_FILE_MODE = ok (.Ok file,next))
      (writes : LedgerWriteTrace fs next file
        [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce] events out) :
      LedgerReservationTrace fs state digest nonce
        (.filename nonce (ok filename) :: .create state filename (ok (.Ok file,next)) ::
          events.map LedgerReservationEvent.write) (ledgerCreatedResult out)

theorem ledger_reservation_trace_sound {F File Err Kind : Type} {fs : NonceLedgerFs F File Err Kind}
    {state : F} {digest nonce : Array U8 32#usize} {events : List (LedgerReservationEvent F File Err)}
    {out : Result ((core.result.Result Bool Err) × F)}
    (trace : LedgerReservationTrace fs state digest nonce events out) :
    ledgerReservation fs state digest nonce = out := by
  cases trace with
  | nameFail h => simp [ledgerReservation,h]
  | nameDiv h => simp [ledgerReservation,h]
  | createFail hn hc => simp [ledgerReservation,hn,hc]
  | createDiv hn hc => simp [ledgerReservation,hn,hc]
  | createError hn hc => simp [ledgerReservation,ledgerCreateError,hn,hc]
  | created hn hc writes =>
      simp only [ledgerReservation,hn,hc,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      rw [ledger_write_trace_sound writes]
      rfl

theorem ledger_reservation_trace_complete {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : F) (digest nonce : Array U8 32#usize) :
    ∃ events, LedgerReservationTrace fs state digest nonce events (ledgerReservation fs state digest nonce) := by
  have finish : ∀ events out, LedgerReservationTrace fs state digest nonce events out →
      ∃ events, LedgerReservationTrace fs state digest nonce events (ledgerReservation fs state digest nonce) := by
    intro events out trace
    exact ⟨events,(ledger_reservation_trace_sound trace).symm ▸ trace⟩
  rcases ledger_result_cases (reservation_name nonce) with ⟨filename,hn⟩ | ⟨e,hn⟩ | hn
  · rcases ledger_result_cases (fs.create_new state filename RESERVATION_FILE_MODE) with
      ⟨⟨result,next⟩,hc⟩ | ⟨e,hc⟩ | hc
    · cases result with
      | Err e => exact finish _ _ (.createError hn hc)
      | Ok file =>
          obtain ⟨events,writes⟩ := ledger_write_trace_complete fs next file
            [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce]
          exact finish _ _ (.created hn hc writes)
    · exact finish _ _ (.createFail hn hc)
    · exact finish _ _ (.createDiv hn hc)
  · exact finish _ _ (.nameFail hn)
  · exact finish _ _ (.nameDiv hn)

theorem ledger_reservation_trace_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : F) (digest nonce : Array U8 32#usize) (out : Result ((core.result.Result Bool Err) × F)) :
    (∃ events, LedgerReservationTrace fs state digest nonce events out) ↔
      ledgerReservation fs state digest nonce = out := by
  constructor
  · rintro ⟨events,trace⟩
    exact ledger_reservation_trace_sound trace
  · intro eq
    rw [← eq]
    exact ledger_reservation_trace_complete fs state digest nonce

/-- Interpreting the abstract reservation outcome into the native Boolean store
keeps filesystem failures distinct from duplicates through last_error. -/
def ledgerAdapt {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (out : Result ((core.result.Result Bool Err) × F)) :
    Result (Bool × NonceLedger F File Err Kind) := do
  let (result,final) ← out
  match result with
  | .Ok reserved => ok (reserved,{ fs := final, last_error := none })
  | .Err error => do
      let kind ← fs.error_kind error
      ok (false,{ fs := final, last_error := some kind })

/-- Exact native-store abstraction: every source result has an explicit
reservation trace, and conversely any such trace gives that source result. -/
theorem native_store_trace_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (self : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize)
    (out : Result (Bool × NonceLedger F File Err Kind)) :
    NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve fs self digest nonce = out ↔
    ∃ events result, LedgerReservationTrace fs self.fs digest nonce events result ∧ ledgerAdapt fs result = out := by
  rw [ledger_store_adapter]
  change ledgerAdapt fs (ledgerReservation fs self.fs digest nonce) = out ↔ _
  constructor
  · intro eq
    obtain ⟨events,trace⟩ := ledger_reservation_trace_complete fs self.fs digest nonce
    exact ⟨events,_,trace,eq⟩
  · rintro ⟨events,result,trace,eq⟩
    rw [ledger_reservation_trace_sound trace]
    exact eq

#print axioms ledger_reservation_trace_sound
#print axioms ledger_reservation_trace_complete
#print axioms ledger_reservation_trace_iff
#print axioms native_store_trace_iff
end PTOP.R2L
end
