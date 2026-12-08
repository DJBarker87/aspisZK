import R2LEffectsStoreMap
import R2LEffectsOpenTrace

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- Explicit directory callback equations. They preserve errors and outer
outcomes; construction for a chosen interpretation is an internal obligation. -/
structure LedgerDirectoryMap {D D' F G Err : Type}
    (source : NonceLedgerDirectory D F Err) (target : NonceLedgerDirectory D' G Err)
    (dirMap : D → D') (stateMap : F → G) : Prop where
  create : ∀ d, target.create (dirMap d) = ledgerMapState dirMap (source.create d)
  status : ∀ d, target.directory_status (dirMap d) = ledgerMapState dirMap (source.directory_status d)
  convert : ∀ d, target.into_fs (dirMap d) = (do let s ← source.into_fs d; ok (stateMap s))

structure LedgerFsOpenMap {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) : Prop where
  create : ∀ s, target.create_dir_all (stateMap s) = ledgerMapState stateMap (source.create_dir_all s)
  status : ∀ s, target.is_dir (stateMap s) = ledgerMapState stateMap (source.is_dir s)
  invalid : ∀ message, target.not_a_directory message = source.not_a_directory message

def ledgerMapOpen {F G File File' Err Kind : Type} (stateMap : F → G)
    (out : Result (core.result.Result (NonceLedger F File Err Kind) Err)) :
    Result (core.result.Result (NonceLedger G File' Err Kind) Err) := do
  let result ← out
  ok (ledgerMapValue (ledgerMapStore stateMap) result)

/-- Generic directory protocol transport, with no returningness premise. -/
theorem ledger_open_protocol_map {D D' F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (directory : NonceLedgerDirectory D F Err) (directory' : NonceLedgerDirectory D' G Err)
    (dirMap : D → D') (stateMap : F → G)
    (laws : LedgerDirectoryMap directory directory' dirMap stateMap)
    (invalid : ∀ message, target.not_a_directory message = source.not_a_directory message)
    (initial : D) :
    ledgerOpenProtocol target directory' (dirMap initial) =
      ledgerMapOpen stateMap (ledgerOpenProtocol source directory initial) := by
  simp only [ledgerOpenProtocol,laws.create,ledgerMapState,ledgerMapOpen,bind_tc_eq,Std.bind_assoc]
  apply congrArg (fun cont => Aeneas.Std.bind (directory.create initial) cont)
  funext returned
  rcases returned with ⟨result,next⟩
  cases result with
  | Err error => simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapValue]
  | Ok unit =>
      simp only [Aeneas.Std.uncurry,bind_ok,laws.status,ledgerMapState,bind_tc_eq,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind (directory.directory_status next) cont)
      funext returned
      rcases returned with ⟨status,final⟩
      cases status with
      | Err error => simp only [Aeneas.Std.uncurry,bind_ok,ledgerMapValue]
      | Ok isDir =>
          cases isDir <;>
            simp only [Aeneas.Std.uncurry,bind_ok,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
              ledgerOpenState,ledgerOpenError,laws.convert,invalid,bind_tc_eq,Std.bind_assoc,
              ledgerMapValue,ledgerMapStore]

/-- Transport of the exact emitted directory entry. -/
theorem native_open_map {D D' F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (directory : NonceLedgerDirectory D F Err) (directory' : NonceLedgerDirectory D' G Err)
    (dirMap : D → D') (stateMap : F → G)
    (laws : LedgerDirectoryMap directory directory' dirMap stateMap)
    (invalid : ∀ message, target.not_a_directory message = source.not_a_directory message)
    (initial : D) :
    NonceLedger.open target directory' (dirMap initial) =
      ledgerMapOpen stateMap (NonceLedger.open source directory initial) := by
  rw [ledger_open_eq_protocol,ledger_open_eq_protocol]
  exact ledger_open_protocol_map source target directory directory' dirMap stateMap laws invalid initial

theorem ledger_fs_directory_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (laws : LedgerFsOpenMap source target stateMap) :
    LedgerDirectoryMap (ledgerFsDirectory source) (ledgerFsDirectory target) stateMap stateMap := by
  refine ⟨laws.create,laws.status,?_⟩
  intro state
  simp only [ledgerFsDirectory,bind_tc_eq,bind_ok]

/-- The source open_in entry uses the same all-outcome transport. -/
theorem native_open_in_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (laws : LedgerFsOpenMap source target stateMap) (initial : F) :
    NonceLedger.open_in target (stateMap initial) =
      ledgerMapOpen stateMap (NonceLedger.open_in source initial) := by
  rw [ledger_open_in_eq_protocol,ledger_open_in_eq_protocol]
  exact ledger_open_protocol_map source target _ _ stateMap stateMap
    (ledger_fs_directory_map source target stateMap laws) laws.invalid initial

#print axioms ledger_open_protocol_map
#print axioms native_open_map
#print axioms ledger_fs_directory_map
#print axioms native_open_in_map
end PTOP.R2L
end
