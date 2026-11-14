/-
F1 (fidelity run, test only). The observable side of the runtime items whose emitted signature returns only
`Result Unit` (or a value with no input): the program log (`sol_log`), the return data (`set_return_data`),
the account writes of the two write boundaries, the digest calls (`hashv`, for the intermediate-value run),
and the clock sysvar. The realisations in `AspisX1.FunsExternal` record into these references through
`implemented_by` functions marked `never_extract` and `noinline`, so the compiler neither hoists nor drops
the calls; the driver `F1.Main` clears them before a run and reads them after it. This mirrors what the Rust
host harness does with `solana_program::program_stubs::set_syscall_stubs` and a logging `Digest32`.
The clock is read once, at module initialisation, from the environment variable `F1_CLOCK`
("slot,epoch_start_timestamp,epoch,leader_schedule_epoch,unix_timestamp"); when it is unset `Clock::get`
returns `UnsupportedSysvar`, as the Rust host build's default syscall stubs do. Never imported by a proof.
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

initialize logRef : IO.Ref (Array String) ← IO.mkRef #[]
initialize returnRef : IO.Ref (Array ByteArray) ← IO.mkRef #[]
initialize writeRef : IO.Ref (Array WriteEvent) ← IO.mkRef #[]
initialize digestOnRef : IO.Ref Bool ← IO.mkRef false
initialize digestRef : IO.Ref (Array (Array ByteArray × ByteArray)) ← IO.mkRef #[]
initialize clockRef : IO.Ref (Option (Array Int)) ← do
  match (← IO.getEnv "F1_CLOCK") with
  | none => IO.mkRef none
  | some s =>
    let parts := (s.splitOn ",").map (fun t => t.toInt?)
    if parts.length == 5 && parts.all Option.isSome then
      IO.mkRef (some (parts.map (·.getD 0)).toArray)
    else
      throw (IO.userError s!"F1_CLOCK malformed: {s}")

@[noinline, never_extract] unsafe def recordLogImpl (s : String) : Bool :=
  match unsafeBaseIO (logRef.modify (·.push s)) with | () => true
@[implemented_by recordLogImpl] def recordLog (_s : String) : Bool := true

@[noinline, never_extract] unsafe def recordReturnImpl (b : ByteArray) : Bool :=
  match unsafeBaseIO (returnRef.modify (·.push b)) with | () => true
@[implemented_by recordReturnImpl] def recordReturn (_b : ByteArray) : Bool := true

@[noinline, never_extract] unsafe def recordWriteImpl (e : WriteEvent) : Bool :=
  match unsafeBaseIO (writeRef.modify (·.push e)) with | () => true
@[implemented_by recordWriteImpl] def recordWrite (_e : WriteEvent) : Bool := true

@[noinline, never_extract] unsafe def recordDigestImpl (parts : Array ByteArray) (out : ByteArray) : Bool :=
  match unsafeBaseIO (do if (← digestOnRef.get) then digestRef.modify (·.push (parts, out))) with
  | () => true
@[implemented_by recordDigestImpl] def recordDigest (_parts : Array ByteArray) (_out : ByteArray) : Bool := true

@[noinline, never_extract] unsafe def clockImpl (_u : Unit) : Option (Array Int) :=
  unsafeBaseIO clockRef.get
@[implemented_by clockImpl] def clock (_u : Unit) : Option (Array Int) := none

def reset : IO Unit := do
  logRef.set #[]
  returnRef.set #[]
  writeRef.set #[]
  digestRef.set #[]

end F1
