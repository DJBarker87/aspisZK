import R2LEffectsFsMap

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Full reservation transport under explicit callback simulation obligations.
Filename hashing is shared symbolically, and no outcome is excluded. -/
theorem ledger_reservation_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (fileMap : File → File')
    (laws : LedgerFsMap source target stateMap fileMap)
    (state : F) (digest nonce : Array U8 32#usize) :
    ledgerReservation target (stateMap state) digest nonce =
      ledgerMapState stateMap (ledgerReservation source state digest nonce) := by
  simp only [ledgerReservation,laws.create,ledgerMapCreate,ledgerMapState,bind_tc_eq,Std.bind_assoc]
  apply congrArg (fun cont => Aeneas.Std.bind (reservation_name nonce) cont)
  funext filename
  apply congrArg (fun cont => Aeneas.Std.bind (source.create_new state filename RESERVATION_FILE_MODE) cont)
  funext returned
  rcases returned with ⟨result,next⟩
  cases result with
  | Err error =>
      simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapValue,laws.duplicate,Std.bind_assoc]
  | Ok file =>
      simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapValue]
      rw [ledger_write_map source target stateMap fileMap laws]
      simp only [ledgerMapState,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind
        (ledgerWriteSync source next file [Array.to_slice RESERVATION_MAGIC,Array.to_slice digest,Array.to_slice nonce]) cont)
      funext returned
      rcases returned with ⟨result,final⟩
      cases result <;> simp only [Aeneas.Std.uncurry,bind_ok]

def ledgerMapStore {F G File File' Err Kind : Type} (stateMap : F → G)
    (store : NonceLedger F File Err Kind) : NonceLedger G File' Err Kind :=
  { fs := stateMap store.fs, last_error := store.last_error }

def ledgerMapNative {F G File File' Err Kind : Type} (stateMap : F → G)
    (out : Result (Bool × NonceLedger F File Err Kind)) :
    Result (Bool × NonceLedger G File' Err Kind) := do
  let (result,store) ← out
  ok (result,ledgerMapStore stateMap store)

theorem ledger_adapter_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (fileMap : File → File')
    (laws : LedgerFsMap source target stateMap fileMap)
    (out : Result ((core.result.Result Bool Err) × F)) :
    ledgerAdapt target (ledgerMapState stateMap out) = ledgerMapNative stateMap (ledgerAdapt source out) := by
  simp only [ledgerAdapt,ledgerMapState,ledgerMapNative,bind_tc_eq,Std.bind_assoc]
  apply congrArg (fun cont => Aeneas.Std.bind out cont)
  funext returned
  rcases returned with ⟨result,final⟩
  cases result with
  | Ok reserved => simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapStore]
  | Err error =>
      simp only [Aeneas.Std.uncurry,bind_ok,laws.errorKind,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind (source.error_kind error) cont)
      funext kind
      simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapStore]

/-- A native-store abstraction theorem, conditional only on the explicit
callback equations of LedgerFsMap. Constructing those equations for a model
store with local failures is still required; this is not a top premise. -/
theorem native_ledger_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (fileMap : File → File')
    (laws : LedgerFsMap source target stateMap fileMap)
    (self : NonceLedger F File Err Kind) (digest nonce : Array U8 32#usize) :
    NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve target
        (ledgerMapStore stateMap self) digest nonce =
      ledgerMapNative stateMap
        (NonceLedger.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore.reserve source self digest nonce) := by
  rw [ledger_store_adapter,ledger_store_adapter]
  change ledgerAdapt target (ledgerReservation target (stateMap self.fs) digest nonce) =
    ledgerMapNative stateMap (ledgerAdapt source (ledgerReservation source self.fs digest nonce))
  rw [ledger_reservation_map source target stateMap fileMap laws]
  exact ledger_adapter_map source target stateMap fileMap laws _

#print axioms ledger_reservation_map
#print axioms ledger_adapter_map
#print axioms native_ledger_map
end PTOP.R2L
end
