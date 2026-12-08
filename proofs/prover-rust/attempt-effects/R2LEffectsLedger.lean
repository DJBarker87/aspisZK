import R2LEffectsBoundary

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Fail-fast file writes followed by file and directory synchronization.
Every returned filesystem state and outer Aeneas failure is retained. -/
def ledgerWriteSync {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind) :
    F → File → List (Slice U8) → Result ((core.result.Result Unit Err) × F)
  | state,file,[] => do
      let (result,next) ← fs.sync_file state file
      match result with
      | .Err error => ok (.Err error,next)
      | .Ok _ => fs.sync_dir next
  | state,file,bytes :: tail => do
      let (result,next,file') ← fs.write_all state file bytes
      match result with
      | .Err error => ok (.Err error,next)
      | .Ok _ => ledgerWriteSync fs next file' tail

/-- Finite-state reservation protocol. A duplicate is false; all other errors
remain errors. No assumption of atomic rollback or crash durability is made.
The source SHA filename operation remains an explicit monadic computation. -/
def ledgerReservation {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (state : F) (digest nonce : Array U8 32#usize) :
    Result ((core.result.Result Bool Err) × F) := do
  let filename ← reservation_name nonce
  let (created,next) ← fs.create_new state filename RESERVATION_FILE_MODE
  match created with
  | .Err error => do
      let duplicate ← fs.already_exists error
      ok ((if duplicate then .Ok false else .Err error),next)
  | .Ok file => do
      let (result,final) ← ledgerWriteSync fs next file
        [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce]
      ok ((match result with | .Ok _ => .Ok true | .Err error => .Err error),final)

/-- Exact whole reserve_fallible equation, covering create/write/sync errors
and preserving the state at the failure site. It is not a proof of OS behavior. -/
theorem ledger_reservation_refines {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (self : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize) :
    NonceLedger.reserve_fallible fs self digest nonce = (do
      let (result,final) ← ledgerReservation fs self.fs digest nonce
      ok (result, ({ fs := final, last_error := none } : NonceLedger F File Err Kind))) := by
  simp only [NonceLedger.reserve_fallible,ledgerReservation,ledgerWriteSync,
    lift,bind_tc_eq,Std.bind_assoc]
  apply congrArg (fun cont => Aeneas.Std.bind (reservation_name nonce) cont)
  funext filename
  apply congrArg (fun cont => Aeneas.Std.bind (fs.create_new self.fs filename RESERVATION_FILE_MODE) cont)
  funext created
  rcases created with ⟨result,next⟩
  cases result with
  | Err error =>
    simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
    apply congrArg (fun cont => Aeneas.Std.bind (fs.already_exists error) cont)
    funext duplicate
    cases duplicate <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,bind_ok,Aeneas.Std.uncurry]
  | Ok file =>
    simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
    apply congrArg (fun cont => Aeneas.Std.bind (fs.write_all next file (Array.to_slice RESERVATION_MAGIC)) cont)
    funext written
    rcases written with ⟨result,next,file⟩
    cases result with
    | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
    | Ok unit =>
      simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind (fs.write_all next file (Array.to_slice digest)) cont)
      funext written
      rcases written with ⟨result,next,file⟩
      cases result with
      | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
      | Ok unit =>
        simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
        apply congrArg (fun cont => Aeneas.Std.bind (fs.write_all next file (Array.to_slice nonce)) cont)
        funext written
        rcases written with ⟨result,next,file⟩
        cases result with
        | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
        | Ok unit =>
          simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
          apply congrArg (fun cont => Aeneas.Std.bind (fs.sync_file next file) cont)
          funext synced
          rcases synced with ⟨result,next⟩
          cases result with
          | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
          | Ok unit =>
            simp only [Aeneas.Std.uncurry,bind_ok,Std.bind_assoc]
            apply congrArg (fun cont => Aeneas.Std.bind (fs.sync_dir next) cont)
            funext synced
            rcases synced with ⟨result,next⟩
            cases result <;> simp only [Aeneas.Std.uncurry,bind_ok]

/-- The Boolean nonce-store adapter collapses both duplicates and filesystem
errors to false, but retains filesystem error kind in its native state. -/
theorem ledger_store_adapter {F File Err Kind : Type} (fs : NonceLedgerFs F File Err Kind)
    (self : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize) :
    NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve fs self digest nonce = (do
      let (result,final) ← ledgerReservation fs self.fs digest nonce
      match result with
      | .Ok reserved => ok (reserved, ({ fs := final, last_error := none } : NonceLedger F File Err Kind))
      | .Err error => do
          let kind ← fs.error_kind error
          ok (false, ({ fs := final, last_error := some kind } : NonceLedger F File Err Kind))) := by
  rw [NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve,
    ledger_reservation_refines]
  simp only [bind_tc_eq,Std.bind_assoc]
  apply congrArg (fun cont => Aeneas.Std.bind (ledgerReservation fs self.fs digest nonce) cont)
  funext reserved
  rcases reserved with ⟨result,final⟩
  cases result <;> simp only [Aeneas.Std.uncurry,bind_ok]

#print axioms ledger_reservation_refines
#print axioms ledger_store_adapter
end PTOP.R2L
end
