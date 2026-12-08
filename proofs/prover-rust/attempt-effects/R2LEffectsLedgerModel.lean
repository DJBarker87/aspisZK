import R2LEffectsReserveMap

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false

/-- A returning reservation record keeps the raw error and partial state.
This is local instrumentation, not a chain-visible error or an OS success law. -/
structure LedgerModelEvent (F Err Kind : Type) where
  digest : Array U8 32#usize
  nonce : Array U8 32#usize
  before : F
  after : F
  outcome : core.result.Result Bool Err
  kind : Option Kind

structure LedgerModelState (F Err Kind : Type) where
  fs : F
  lastError : Option Kind
  history : List (LedgerModelEvent F Err Kind)

/-- Concrete error-inclusive operational interpretation. The finite protocol
runs the supplied filesystem callbacks; errors are never turned into a fresh
reservation. Outer failure/divergence stays in Result, so has no returned log. -/
def ledgerModelReserve {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize) :
    Result (Bool × LedgerModelState F Err Kind) := do
  let (out,final) ← ledgerReservation fs state.fs digest nonce
  let kind ← match out with
    | .Ok _ => ok none
    | .Err error => do let k ← fs.error_kind error; ok (some k)
  ok ((match out with | .Ok reserved => reserved | .Err _ => false),
    { fs := final, lastError := kind,
      history := state.history ++ [⟨digest,nonce,state.fs,final,out,kind⟩] })

def ledgerModelStore {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    StateOnlyMaskNonceStore (LedgerModelState F Err Kind) := { reserve := ledgerModelReserve fs }

def ledgerModelNative {F File Err Kind : Type} (state : LedgerModelState F Err Kind) :
    NonceLedger F File Err Kind := { fs := state.fs, last_error := state.lastError }

/-- The concrete model supplies the store-map law outright. No six-equation
filesystem simulation bundle, returningness or filesystem correctness is assumed. -/
theorem ledger_model_callback {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : LedgerModelState F Err Kind) (digest nonce : Array U8 32#usize) :
    (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore fs).reserve
        (ledgerModelNative state) digest nonce =
      storeResultMap ledgerModelNative ((ledgerModelStore fs).reserve state digest nonce) := by
  change NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve
    fs (ledgerModelNative state) digest nonce = _
  rw [ledger_store_adapter]
  simp only [ledgerModelStore,ledgerModelReserve,storeResultMap,ledgerModelNative,bind_tc_eq,Std.bind_assoc]
  apply effect_bind_congr
  rintro ⟨out,final⟩
  cases out with
  | Ok reserved => simp only [Aeneas.Std.uncurry,bind_ok]
  | Err error =>
      simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]

#print axioms ledger_model_callback
end PTOP.R2L
end
