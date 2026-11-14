/-
F2 fidelity harness (test-only, not a proof): the driver. It runs ONE instruction of the fixture named by the
environment variable F2_FIXTURE through the emitted entry point `AspisX2.processor.process_instruction` (the
unedited emission), with the realisations of AspisX2/TypesExternal.lean and AspisX2/FunsExternal.lean, and
prints the outcome and the complete post-state in the format the comparison script reads:

  result ok | result err <InstructionError name, Custom(n) for a custom code>
  return_data <hex program id> <hex data>
  account <hex key> <lamports> <hex owner> <executable 0|1> <hex data or ->      (every account of the fixture)
  event <text>                                                                    (effects in call order)
  wall_ms <n>

Outcome rules (the runtime's): an error returned by the program, a panic (`fail` of the emitted code, the
Rust panic), an aborted cross-program call, or a runtime error recorded by a write discards every change: the
post-state is the pre-state. A program panic is the runtime's `ProgramFailedToComplete`.

`--probe-init`: after the run, evaluate the emitted `pair_forest.require_initialize_accounts_zeroed_v1` on the
instruction's AccountInfo values as given (the values the emitted handler holds after its CPIs) and on
AccountInfo values rebuilt from the run's state at that point (what the runtime shows the Rust program after
the same CPIs). Diagnostic only.
-/
import AspisX2.Funs
open Aeneas Aeneas.Std Result AspisX2

def peName : solana_program_error.ProgramError → String
  | .Custom n => s!"Custom({n.val})"
  | .InvalidArgument => "InvalidArgument"
  | .InvalidInstructionData => "InvalidInstructionData"
  | .InvalidAccountData => "InvalidAccountData"
  | .AccountDataTooSmall => "AccountDataTooSmall"
  | .InsufficientFunds => "InsufficientFunds"
  | .IncorrectProgramId => "IncorrectProgramId"
  | .MissingRequiredSignature => "MissingRequiredSignature"
  | .AccountAlreadyInitialized => "AccountAlreadyInitialized"
  | .UninitializedAccount => "UninitializedAccount"
  | .NotEnoughAccountKeys => "NotEnoughAccountKeys"
  | .AccountBorrowFailed => "AccountBorrowFailed"
  | .MaxSeedLengthExceeded => "MaxSeedLengthExceeded"
  | .InvalidSeeds => "InvalidSeeds"
  | .BorshIoError _ => "BorshIoError"
  | .AccountNotRentExempt => "AccountNotRentExempt"
  | .UnsupportedSysvar => "UnsupportedSysvar"
  | .IllegalOwner => "IllegalOwner"
  | .MaxAccountsDataAllocationsExceeded => "MaxAccountsDataAllocationsExceeded"
  | .InvalidRealloc => "InvalidRealloc"
  | .MaxInstructionTraceLengthExceeded => "MaxInstructionTraceLengthExceeded"
  | .BuiltinProgramsMustConsumeComputeUnits => "BuiltinProgramsMustConsumeComputeUnits"
  | .InvalidAccountOwner => "InvalidAccountOwner"
  | .ArithmeticOverflow => "ArithmeticOverflow"
  | .Immutable => "Immutable"
  | .IncorrectAuthority => "IncorrectAuthority"

def lookupAcct (l : List (ByteArray × F2.Acct)) (k : ByteArray) : F2.Acct :=
  ((l.find? (fun p => F2.bytesEq p.1 k)).map (·.2)).getD default

def mkInfo (l : List (ByteArray × F2.Acct)) (ia : F2.InstrAcct) : Result solana_account_info.AccountInfo := do
  let a := lookupAcct l ia.key
  let data ← F2X.sliceOfBytes a.data
  ok { key := F2X.key ia.key, lamports := F2X.mkU64 a.lamports, data := data, owner := F2X.key a.owner,
       rent_epoch := F2X.mkU64 a.rentEpoch, is_signer := ia.isSigner, is_writable := ia.isWritable,
       executable := a.executable }

def mkInfos (fx : F2.Fixture) (l : List (ByteArray × F2.Acct)) : Result (Slice solana_account_info.AccountInfo) := do
  let infos ← fx.accounts.toList.mapM (mkInfo l)
  F2X.sliceOfList infos

/-- (kind, text): kind 0 ok, 1 program error, 2 panic (`fail`), 3 divergence -/
def outcomeOf (r : Result (core.result.Result Unit solana_program_error.ProgramError)) : Nat × String :=
  match Result.match r with
  | .ok (.Ok ()) => (0, "ok")
  | .ok (.Err e) => (1, s!"err {peName e}")
  | .div => (3, "div")
  | .vis (.fail e) _ => (2, s!"fail {repr e}")

def accountLine (k : ByteArray) (a : F2.Acct) : String :=
  s!"account {F2.hex k} {a.lamports} {F2.hex a.owner} {if a.executable then 1 else 0} {if a.data.size == 0 then "-" else F2.hex a.data}"

def main (args : List String) : IO UInt32 := do
  let fx := F2.theFixture
  if fx.loadError != "" then
    IO.eprintln s!"fixture: {fx.loadError}"
    return 2
  if fx.programId.size != 32 then
    IO.eprintln "fixture: no program_id"
    return 2
  F2.stateRef.set (F2.initialState fx)
  match Result.match (do
      let infos ← mkInfos fx fx.pre
      let d ← F2X.sliceOfBytes fx.data
      ok (infos, d)) with
  | .ok (infos, data) =>
    let t0 ← IO.monoMsNow
    let r ← IO.lazyPure (fun _ => processor.process_instruction (F2X.key fx.programId) infos data)
    let (kind, outcome) := outcomeOf r
    IO.println s!"raw_outcome {outcome}"
    let t1 ← IO.monoMsNow
    let st ← F2.stateRef.get
    -- the runtime's outcome
    let final : String :=
      match st.abort with
      | some e => s!"err {e}"
      | none =>
        if kind == 0 then
          match st.runtimeError with
          | some e => s!"err {e}"
          | none => "ok"
        else if kind == 2 then "err ProgramFailedToComplete"
        else if kind == 3 then "err F2-divergence"
        else outcome
    let post := if final == "ok" then st.accts else fx.pre
    IO.println s!"result {final}"
    let (rp, rd) := if final == "ok" then st.returnData else (ByteArray.empty, ByteArray.empty)
    IO.println s!"return_data {F2.hex rp} {F2.hex rd}"
    for (k, a) in post do
      IO.println (accountLine k a)
    for e in st.events do
      IO.println s!"event {e}"
    IO.println s!"wall_ms {t1 - t0}"
    if args.contains "--probe-init" then
      match Result.match solana_rent.Rent.Insts.Solana_sysvarSysvar.get with
      | .ok (.Ok rent) =>
        let stale := pair_forest.require_initialize_accounts_zeroed_v1 (F2X.key fx.programId) infos rent
        IO.println s!"probe require_initialize_accounts_zeroed_v1 on the AccountInfo values of the call: {(outcomeOf stale).2}"
        match Result.match (mkInfos fx st.accts) with
        | .ok fresh =>
          let r2 := pair_forest.require_initialize_accounts_zeroed_v1 (F2X.key fx.programId) fresh rent
          IO.println s!"probe require_initialize_accounts_zeroed_v1 on AccountInfo values rebuilt from the state after the run's CPIs: {(outcomeOf r2).2}"
          -- the vault check of initialize_vault_account (accounts: master 0, mint 9, vault 10; pool = master key)
          if fx.accounts.size > 10 then
            let master := F2X.key fx.accounts[0]!.key
            let mint := F2X.key fx.accounts[9]!.key
            match Result.match (mkInfo fx.pre fx.accounts[10]!), Result.match (mkInfo st.accts fx.accounts[10]!) with
            | .ok v0, .ok v1 =>
              let a := processor.require_initialized_empty_vault (F2X.key fx.programId) master mint v0
              let b := processor.require_initialized_empty_vault (F2X.key fx.programId) master mint v1
              IO.println s!"probe require_initialized_empty_vault on the vault's AccountInfo value of the call: {(outcomeOf a).2}"
              IO.println s!"probe require_initialized_empty_vault on the vault rebuilt from the state after the run's CPIs: {(outcomeOf b).2}"
            | _, _ => IO.println "probe: could not build the vault"
        | _ => IO.println "probe: could not rebuild"
      | _ => IO.println "probe: no rent"
    return 0
  | _ =>
    IO.eprintln "could not build the AccountInfo values"
    return 3
