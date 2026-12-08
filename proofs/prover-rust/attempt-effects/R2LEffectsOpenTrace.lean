import R2LEffectsReservationTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

inductive LedgerOpenEvent (D F Err : Type) where
  | create (state : D) (returned : Result ((core.result.Result Unit Err) × D))
  | status (state : D) (returned : Result ((core.result.Result Bool Err) × D))
  | invalid (returned : Result Err)
  | convert (state : D) (returned : Result F)

def ledgerOpenState {F File Err Kind : Type} (state : Result F) :
    Result (core.result.Result (NonceLedger F File Err Kind) Err) := do
  let final ← state
  ok (.Ok { fs := final, last_error := none })

def ledgerOpenError {F File Err Kind : Type} (error : Result Err) :
    Result (core.result.Result (NonceLedger F File Err Kind) Err) := do
  let failure ← error
  ok (.Err failure)

def ledgerOpenProtocol {D F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (directory : NonceLedgerDirectory D F Err) (initial : D) :
    Result (core.result.Result (NonceLedger F File Err Kind) Err) := do
  let (created,next) ← directory.create initial
  match created with
  | .Err error => ok (.Err error)
  | .Ok _ => do
      let (status,final) ← directory.directory_status next
      match status with
      | .Err error => ok (.Err error)
      | .Ok isDir =>
          if isDir then ledgerOpenState (directory.into_fs final)
          else ledgerOpenError (fs.not_a_directory NOT_A_DIRECTORY_MESSAGE)

/-- Complete source open protocol, including the states dropped from the
native returned value on an error. No rollback or directory success is assumed. -/
inductive LedgerOpenTrace {D F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (directory : NonceLedgerDirectory D F Err) (initial : D) :
    List (LedgerOpenEvent D F Err) →
    Result (core.result.Result (NonceLedger F File Err Kind) Err) → Prop where
  | createFail {e} (hc : directory.create initial = fail e) :
      LedgerOpenTrace fs directory initial [.create initial (fail e)] (fail e)
  | createDiv (hc : directory.create initial = div) :
      LedgerOpenTrace fs directory initial [.create initial div] div
  | createError {e next} (hc : directory.create initial = ok (.Err e,next)) :
      LedgerOpenTrace fs directory initial [.create initial (ok (.Err e,next))] (ok (.Err e))
  | statusFail {next e} (hc : directory.create initial = ok (.Ok (),next))
      (hs : directory.directory_status next = fail e) :
      LedgerOpenTrace fs directory initial [.create initial (ok (.Ok (),next)),.status next (fail e)] (fail e)
  | statusDiv {next} (hc : directory.create initial = ok (.Ok (),next))
      (hs : directory.directory_status next = div) :
      LedgerOpenTrace fs directory initial [.create initial (ok (.Ok (),next)),.status next div] div
  | statusError {next e final} (hc : directory.create initial = ok (.Ok (),next))
      (hs : directory.directory_status next = ok (.Err e,final)) :
      LedgerOpenTrace fs directory initial
        [.create initial (ok (.Ok (),next)),.status next (ok (.Err e,final))] (ok (.Err e))
  | invalid {next final} (hc : directory.create initial = ok (.Ok (),next))
      (hs : directory.directory_status next = ok (.Ok false,final)) :
      LedgerOpenTrace fs directory initial
        [.create initial (ok (.Ok (),next)),.status next (ok (.Ok false,final)),
          .invalid (fs.not_a_directory NOT_A_DIRECTORY_MESSAGE)]
        (ledgerOpenError (fs.not_a_directory NOT_A_DIRECTORY_MESSAGE))
  | opened {next final} (hc : directory.create initial = ok (.Ok (),next))
      (hs : directory.directory_status next = ok (.Ok true,final)) :
      LedgerOpenTrace fs directory initial
        [.create initial (ok (.Ok (),next)),.status next (ok (.Ok true,final)),
          .convert final (directory.into_fs final)] (ledgerOpenState (directory.into_fs final))

theorem ledger_open_trace_sound {D F File Err Kind : Type} {fs : NonceLedgerFs F File Err Kind}
    {directory : NonceLedgerDirectory D F Err} {initial : D} {events : List (LedgerOpenEvent D F Err)}
    {out : Result (core.result.Result (NonceLedger F File Err Kind) Err)}
    (trace : LedgerOpenTrace fs directory initial events out) : ledgerOpenProtocol fs directory initial = out := by
  cases trace <;> simp_all [ledgerOpenProtocol]

theorem ledger_open_trace_complete {D F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (directory : NonceLedgerDirectory D F Err) (initial : D) :
    ∃ events, LedgerOpenTrace fs directory initial events (ledgerOpenProtocol fs directory initial) := by
  have finish : ∀ events out, LedgerOpenTrace fs directory initial events out →
      ∃ events, LedgerOpenTrace fs directory initial events (ledgerOpenProtocol fs directory initial) := by
    intro events out trace
    exact ⟨events,(ledger_open_trace_sound trace).symm ▸ trace⟩
  rcases ledger_result_cases (directory.create initial) with ⟨⟨result,next⟩,hc⟩ | ⟨e,hc⟩ | hc
  · cases result with
    | Err e => exact finish _ _ (.createError hc)
    | Ok unit =>
        cases unit
        rcases ledger_result_cases (directory.directory_status next) with ⟨⟨status,final⟩,hs⟩ | ⟨e,hs⟩ | hs
        · cases status with
          | Err e => exact finish _ _ (.statusError hc hs)
          | Ok isDir =>
              cases isDir with
              | false => exact finish _ _ (.invalid hc hs)
              | true => exact finish _ _ (.opened hc hs)
        · exact finish _ _ (.statusFail hc hs)
        · exact finish _ _ (.statusDiv hc hs)
  · exact finish _ _ (.createFail hc)
  · exact finish _ _ (.createDiv hc)

theorem ledger_open_eq_protocol {D F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (directory : NonceLedgerDirectory D F Err) (initial : D) :
    NonceLedger.open fs directory initial = ledgerOpenProtocol fs directory initial := by
  unfold NonceLedger.open ledgerOpenProtocol
  apply congrArg (fun cont => Aeneas.Std.bind (directory.create initial) cont)
  funext returned
  rcases returned with ⟨result,next⟩
  cases result with
  | Err error => rfl
  | Ok unit =>
      simp only [Aeneas.Std.uncurry]
      apply congrArg (fun cont => Aeneas.Std.bind (directory.directory_status next) cont)
      funext returned
      rcases returned with ⟨status,final⟩
      cases status with
      | Err error => rfl
      | Ok isDir => cases isDir <;> rfl

/-- open_in uses the same protocol with an identity filesystem conversion. -/
def ledgerFsDirectory {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    NonceLedgerDirectory F F Err :=
  { create := fs.create_dir_all, directory_status := fs.is_dir, into_fs := fun state => ok state }

theorem ledger_open_in_eq_protocol {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial : F) : NonceLedger.open_in fs initial = ledgerOpenProtocol fs (ledgerFsDirectory fs) initial := by
  simp only [NonceLedger.open_in,ledgerOpenProtocol,ledgerFsDirectory]
  apply congrArg (fun cont => Aeneas.Std.bind (fs.create_dir_all initial) cont)
  funext returned
  rcases returned with ⟨result,next⟩
  cases result with
  | Err error => rfl
  | Ok unit =>
      simp only [Aeneas.Std.uncurry]
      apply congrArg (fun cont => Aeneas.Std.bind (fs.is_dir next) cont)
      funext returned
      rcases returned with ⟨status,final⟩
      cases status with
      | Err error => rfl
      | Ok isDir => cases isDir <;> simp only [Aeneas.Std.uncurry,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,ledgerOpenState,ledgerOpenError,bind_tc_eq,bind_ok]

theorem native_open_trace_iff {D F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (directory : NonceLedgerDirectory D F Err) (initial : D)
    (out : Result (core.result.Result (NonceLedger F File Err Kind) Err)) :
    NonceLedger.open fs directory initial = out ↔ ∃ events, LedgerOpenTrace fs directory initial events out := by
  rw [ledger_open_eq_protocol]
  constructor
  · intro eq
    rw [← eq]
    exact ledger_open_trace_complete fs directory initial
  · rintro ⟨events,trace⟩
    exact ledger_open_trace_sound trace

theorem native_open_in_trace_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (initial : F) (out : Result (core.result.Result (NonceLedger F File Err Kind) Err)) :
    NonceLedger.open_in fs initial = out ↔ ∃ events, LedgerOpenTrace fs (ledgerFsDirectory fs) initial events out := by
  rw [ledger_open_in_eq_protocol]
  simpa only [ledger_open_eq_protocol] using native_open_trace_iff fs (ledgerFsDirectory fs) initial out

#print axioms ledger_open_trace_sound
#print axioms ledger_open_trace_complete
#print axioms ledger_open_eq_protocol
#print axioms ledger_open_in_eq_protocol
#print axioms native_open_trace_iff
#print axioms native_open_in_trace_iff
end PTOP.R2L
end
