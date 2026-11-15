/-
F1 (fidelity run, test only). The observable side of the runtime items whose emitted signature returns only
`Result Unit` (or a value with no input): the program log (`sol_log`), the return data (`set_return_data`),
the account writes of the two write boundaries, and the digest calls (`hashv`, for the intermediate-value run),
plus the clock sysvar.

Each observation is written to standard error as one line `F1REC\t<kind>\t<payload>` by `dbgTrace`
(`@[extern "lean_dbg_trace", never_extract]` in Lean core), whose result the realisation branches on, so the
compiler neither drops nor hoists the call. A first version recorded into `IO.Ref`s through `unsafeBaseIO`; the
generated C (F1-s1b, c/F1/Env.c) showed that the compiler had removed those updates, whose result is `Unit`
(the S1 run returned no return data and the self-test saw no write); that version is replaced by this one.
The driver runs one fixture per process when it needs these lines, and the run script keeps standard error.

`F1_CLOCK` ("slot,epoch_start_timestamp,epoch,leader_schedule_epoch,unix_timestamp") is read once at module
initialisation; when it is unset `Clock::get` returns `UnsupportedSysvar`, as the Rust host build's default
syscall stubs do. `F1_DIGESTS` set: every `hashv` call is recorded. Never imported by a proof.
-/
module
@[expose] public section

namespace F1

/-- One account write through a boundary: the account key, then either new lamports or a zeroed data
length. `ok = false` when the borrow failed (nothing written). -/
structure WriteEvent where
  key : ByteArray
  kind : String
  value : Nat
  ok : Bool

initialize clockVal : Option (Array Int) ← do
  match (← IO.getEnv "F1_CLOCK") with
  | none => return none
  | some s =>
    let parts := (s.splitOn ",").map (fun t => t.toInt?)
    if parts.length == 5 && parts.all Option.isSome then
      return some (parts.map (·.getD 0)).toArray
    else
      throw (IO.userError s!"F1_CLOCK malformed: {s}")

initialize digestOn : Bool ← do return (← IO.getEnv "F1_DIGESTS").isSome

def hexOf (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList
  b.foldl (fun s x => s.push (d[(x.toNat / 16)]!) |>.push (d[(x.toNat % 16)]!)) ""

/-- Writes `F1REC\t<kind>\t<payload>` to standard error and returns `true`. -/
def record (kind payload : String) : Bool := dbgTrace s!"F1REC\t{kind}\t{payload}" (fun _ => true)

def recordLog (s : String) : Bool := record "log" s
def recordReturn (b : ByteArray) : Bool := record "return" (hexOf b)
def recordWrite (e : WriteEvent) : Bool :=
  record "write" s!"{hexOf e.key}\t{e.kind}\t{e.value}\t{e.ok}"
def recordDigest (parts : Array ByteArray) (out : ByteArray) : Bool :=
  if digestOn then record "digest" s!"{String.intercalate "," (parts.toList.map hexOf)}\t{hexOf out}" else true

def clock (_u : Unit) : Option (Array Int) := clockVal

end F1
