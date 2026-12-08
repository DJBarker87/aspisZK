import R2LEffectsLedgerModel

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Success inversion for the non-resuming native result effect. -/
theorem effect_bind_ok_iff {A B : Type} (out : Result A) (next : A → Result B) (value : B) :
    Aeneas.Std.bind out next = ok value ↔ ∃ a, out = ok a ∧ next a = ok value := by
  constructor
  · intro returned
    rcases ledger_result_cases out with ⟨a,h⟩ | ⟨error,h⟩ | h
    · exact ⟨a,h,by simpa only [h,bind_ok] using returned⟩
    · simp [h] at returned
    · simp [h] at returned
  · rintro ⟨a,h,hn⟩
    simpa only [h,bind_ok] using hn

def ledgerModelKind {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (out : core.result.Result Bool Err) : Result (Option Kind) :=
  match out with
  | .Ok _ => ok none
  | .Err error => do let k ← fs.error_kind error; ok (some k)

def ledgerModelAccepted {Err : Type} : core.result.Result Bool Err → Bool
  | .Ok reserved => reserved
  | .Err _ => false

def ledgerModelAfter {F Err Kind : Type} (state : LedgerModelState F Err Kind)
    (digest nonce : Array U8 32#usize) (out : core.result.Result Bool Err)
    (final : F) (kind : Option Kind) : LedgerModelState F Err Kind :=
  { fs := final, lastError := kind,
    history := state.history ++ [⟨digest,nonce,state.fs,final,out,kind⟩] }

/-- Every returning callback has one recorded protocol step, including a
filesystem error and its classifier. Outer failure/divergence cannot satisfy it. -/
def LedgerModelStep {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize)
    (reserved : Bool) (next : LedgerModelState F Err Kind) : Prop :=
  ∃ out final kind,
    ledgerReservation fs state.fs digest nonce = ok (out,final) ∧
    ledgerModelKind fs out = ok kind ∧
    reserved = ledgerModelAccepted out ∧
    next = ledgerModelAfter state digest nonce out final kind

theorem ledger_model_return_iff {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize)
    (reserved : Bool) (next : LedgerModelState F Err Kind) :
    ledgerModelReserve fs state digest nonce = ok (reserved,next) ↔
      LedgerModelStep fs state digest nonce reserved next := by
  constructor
  · intro returned
    obtain ⟨⟨out,final⟩,protocol,rest⟩ :=
      (effect_bind_ok_iff (ledgerReservation fs state.fs digest nonce) _ _).mp returned
    change (do
      let kind ← ledgerModelKind fs out
      ok (ledgerModelAccepted out,
        ledgerModelAfter state digest nonce out final kind)) = ok (reserved,next) at rest
    obtain ⟨kind,classified,eq⟩ := (effect_bind_ok_iff _ _ _).mp rest
    have pair := Result.ok_injective eq
    exact ⟨out,final,kind,protocol,classified,
      (congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · rintro ⟨out,final,kind,protocol,classified,rfl,rfl⟩
    unfold ledgerModelReserve
    rw [protocol]
    simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
    change (do
      let kind' ← ledgerModelKind fs out
      ok (ledgerModelAccepted out,
        ledgerModelAfter state digest nonce out final kind')) = _
    rw [classified]
    simp only [bind_tc_eq,bind_ok]

/-- The single new record retains a complete underlying create/write/sync trace,
not just the successful/failed Boolean projected into the native store. -/
theorem ledger_model_step_trace {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize)
    (reserved : Bool) (next : LedgerModelState F Err Kind)
    (returned : ledgerModelReserve fs state digest nonce = ok (reserved,next)) :
    ∃ event events,
      next.history = state.history ++ [event] ∧ event.before = state.fs ∧
      event.after = next.fs ∧ event.digest = digest ∧ event.nonce = nonce ∧
      LedgerReservationTrace fs state.fs digest nonce events (ok (event.outcome,event.after)) := by
  obtain ⟨out,final,kind,protocol,_,_,rfl⟩ :=
    (ledger_model_return_iff fs state digest nonce reserved next).mp returned
  obtain ⟨events,trace⟩ := (ledger_reservation_trace_iff fs state.fs digest nonce _).mpr protocol
  exact ⟨⟨digest,nonce,state.fs,final,out,kind⟩,events,rfl,rfl,rfl,rfl,rfl,trace⟩

#print axioms effect_bind_ok_iff
#print axioms ledger_model_return_iff
#print axioms ledger_model_step_trace
end PTOP.R2L
end
