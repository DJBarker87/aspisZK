import R2LEffectsStoreOutcomes

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_entropy
set_option autoImplicit false

/-- State mapping preserves native error payloads and outer outcomes. -/
def ledgerMapState {F G A Err : Type} (stateMap : F → G)
    (out : Result ((core.result.Result A Err) × F)) : Result ((core.result.Result A Err) × G) := do
  let (result,final) ← out
  ok (result,stateMap final)

def ledgerMapValue {A B Err : Type} (f : A → B) : core.result.Result A Err → core.result.Result B Err
  | .Ok a => .Ok (f a)
  | .Err e => .Err e

def ledgerMapCreate {F G File File' Err : Type} (stateMap : F → G) (fileMap : File → File')
    (out : Result ((core.result.Result File Err) × F)) : Result ((core.result.Result File' Err) × G) := do
  let (result,final) ← out
  ok (ledgerMapValue fileMap result,stateMap final)

def ledgerMapWrite {F G File File' Err : Type} (stateMap : F → G) (fileMap : File → File')
    (out : Result ((core.result.Result Unit Err) × F × File)) :
    Result ((core.result.Result Unit Err) × G × File') := do
  let (result,final,file) ← out
  ok (result,stateMap final,fileMap file)

/-- Internal simulation obligations for a proposed filesystem abstraction.
Every outcome is preserved; none of these laws asserts callback success. They
must be proved for a chosen interpretation, never added as top-level premises. -/
structure LedgerFsMap {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (fileMap : File → File') : Prop where
  create : ∀ s filename mode, target.create_new (stateMap s) filename mode =
    ledgerMapCreate stateMap fileMap (source.create_new s filename mode)
  write : ∀ s f bytes, target.write_all (stateMap s) (fileMap f) bytes =
    ledgerMapWrite stateMap fileMap (source.write_all s f bytes)
  fileSync : ∀ s f, target.sync_file (stateMap s) (fileMap f) =
    ledgerMapState stateMap (source.sync_file s f)
  dirSync : ∀ s, target.sync_dir (stateMap s) = ledgerMapState stateMap (source.sync_dir s)
  duplicate : ∀ e, target.already_exists e = source.already_exists e
  errorKind : ∀ e, target.error_kind e = source.error_kind e

/-- A callback simulation transports the complete finite write/sync protocol,
including partial state changes, errors and outer failure/divergence. -/
theorem ledger_write_map {F G File File' Err Kind : Type}
    (source : NonceLedgerFs F File Err Kind) (target : NonceLedgerFs G File' Err Kind)
    (stateMap : F → G) (fileMap : File → File')
    (laws : LedgerFsMap source target stateMap fileMap)
    (state : F) (file : File) (bytes : List (Slice U8)) :
    ledgerWriteSync target (stateMap state) (fileMap file) bytes =
      ledgerMapState stateMap (ledgerWriteSync source state file bytes) := by
  induction bytes generalizing state file with
  | nil =>
      simp only [ledgerWriteSync,laws.fileSync,ledgerMapState,bind_tc_eq,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind (source.sync_file state file) cont)
      funext returned
      rcases returned with ⟨result,next⟩
      cases result with
      | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
      | Ok unit =>
          simp only [Aeneas.Std.uncurry,bind_ok]
          exact laws.dirSync next
  | cons bytes tail ih =>
      simp only [ledgerWriteSync,laws.write,ledgerMapWrite,ledgerMapState,bind_tc_eq,Std.bind_assoc]
      apply congrArg (fun cont => Aeneas.Std.bind (source.write_all state file bytes) cont)
      funext returned
      rcases returned with ⟨result,next,file'⟩
      cases result with
      | Err error => simp only [Aeneas.Std.uncurry,bind_ok]
      | Ok unit =>
          simp only [Aeneas.Std.uncurry,bind_ok]
          exact ih next file'

#print axioms ledger_write_map
end PTOP.R2L
end
