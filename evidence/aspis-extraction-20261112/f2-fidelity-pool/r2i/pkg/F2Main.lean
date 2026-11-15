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

(The `--probe-init` diagnostic of the 4dceeaab48e run is not in this copy: the round 2f emission's check
functions take values.)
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


/-! ## `--unit`: one CPI read boundary on its own

The fixture's `ix_account` lines are the caller's account infos and its `account` lines their state; extra lines
name the boundary, the callee instruction and the indices:
`unit_boundary <name>`, `unit_callee <hex program id> <hex data | ->`, `unit_meta <hex key> <signer 0|1> <writable 0|1>`
(callee accounts, in order), `unit_indices <i> [<j>]` (for the owner-and-account boundary: owner index, account index).
The realisation of the boundary is called directly (no signer seeds: the fixture marks signers in the caller's
accounts) and its result printed: `result ok` with one `copy <index> <hex owner> <lamports> <hex data | ->` per copy
(and `owner <index> <hex owner>`), or `result err <error>` (an aborted call), or `result panic`. -/

def unitLines (text : String) (tag : String) : List (List String) :=
  ((text.splitOn "\n").map F2.words).filter (fun ws => ws.head? == some tag)

def copyLine (i : Nat) (c : account_write.AccountCopyV1) : String :=
  let d := F2X.bytesOfVec c.copied_data
  s!"copy {i} {F2.hex c.copied_owner.bytes} {c.copied_lamports.val} {if d.size == 0 then "-" else F2.hex d}"

def unitMain : IO UInt32 := do
  let fx := F2.theFixture
  let some path ← IO.getEnv "F2_FIXTURE" | return 2
  let text ← IO.FS.readFile path
  let boundary := match unitLines text "unit_boundary" with
    | [[_, b]] => b
    | _ => ""
  let (prog, data) := match unitLines text "unit_callee" with
    | [[_, p, d]] => (F2.hexOr p, if d == "-" then ByteArray.empty else F2.hexOr d)
    | _ => (ByteArray.empty, ByteArray.empty)
  let metas := (unitLines text "unit_meta").filterMap (fun ws => match ws with
    | [_, k, s, w] => some (F2X.mkMeta (F2X.key (F2.hexOr k)) (s == "1") (w == "1"))
    | _ => none)
  let idx : List Nat := match unitLines text "unit_indices" with
    | [_ :: rest] => rest.map String.toNat!
    | _ => []
  F2.stateRef.set { (F2.initialState fx) with returnData := (fx.programId, F2.hexOr "deadbeef") }
  let i := idx.headD 0
  let j := (idx.drop 1).headD 0
  let run : Result (List String) := do
    let infos ← mkInfos fx fx.pre
    let ix ← F2X.mkInstruction (F2X.key prog) metas data
    let noSeeds ← F2X.sliceOfList ([] : List (Slice (Slice Std.U8)))
    if boundary == "invoke_for_return_data_v1" then
      let r ← account_write.invoke_for_return_data_v1 ix infos
      match r with
      | .Ok none => ok ["boundary-return none"]
      | .Ok (some (p, d)) => ok [s!"boundary-return {F2.hex p.bytes} {F2.hex (F2X.bytesOfVec d)}"]
      | .Err e => ok [s!"program-error {peName e}"]
    else if boundary == "invoke_copy_v1" then
      let r ← account_write.invoke_copy_v1 ix infos (F2X.mkUsize i)
      match r with
      | .Ok c => ok [copyLine i c]
      | .Err e => ok [s!"program-error {peName e}"]
    else if boundary == "invoke_signed_copy_v1" then
      let r ← account_write.invoke_signed_copy_v1 ix infos noSeeds (F2X.mkUsize i)
      match r with
      | .Ok c => ok [copyLine i c]
      | .Err e => ok [s!"program-error {peName e}"]
    else if boundary == "invoke_copy_two_v1" then
      let r ← account_write.invoke_copy_two_v1 ix infos (F2X.mkUsize i) (F2X.mkUsize j)
      match r with
      | .Ok (c1, c2) => ok [copyLine i c1, copyLine j c2]
      | .Err e => ok [s!"program-error {peName e}"]
    else if boundary == "invoke_signed_copy_two_v1" then
      let r ← account_write.invoke_signed_copy_two_v1 ix infos noSeeds (F2X.mkUsize i) (F2X.mkUsize j)
      match r with
      | .Ok (c1, c2) => ok [copyLine i c1, copyLine j c2]
      | .Err e => ok [s!"program-error {peName e}"]
    else if boundary == "invoke_signed_copy_owner_and_account_v1" then
      let r ← account_write.invoke_signed_copy_owner_and_account_v1 ix infos noSeeds (F2X.mkUsize i) (F2X.mkUsize j)
      match r with
      | .Ok (o, c) => ok [s!"owner {i} {F2.hex o.bytes}", copyLine j c]
      | .Err e => ok [s!"program-error {peName e}"]
    else fail .undef
  let r ← IO.lazyPure (fun _ => run)
  -- Force the run before the state is read: the compiler treats `run` as a pure value and may otherwise move its
  -- evaluation after `stateRef.get` (the first unit run, F2-fix43-unit, read the state before the call ran).
  let kindText := match Result.match r with
    | .ok _ => "ok"
    | .div => "div"
    | .vis _ _ => "fail"
  IO.eprintln s!"unit raw {kindText}"
  let st ← F2.stateRef.get
  match Result.match r with
  | .ok lines =>
    IO.println "result ok"
    for l in lines do IO.println l
  | _ =>
    match st.abort with
    | some e => IO.println s!"result err {e}"
    | none => IO.println "result panic"
  for e in st.events do
    IO.println s!"event {e}"
  return 0

def main (args : List String) : IO UInt32 := do
  if args.contains "--unit" then
    return (← unitMain)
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
    return 0
  | _ =>
    IO.eprintln "could not build the AccountInfo values"
    return 3
