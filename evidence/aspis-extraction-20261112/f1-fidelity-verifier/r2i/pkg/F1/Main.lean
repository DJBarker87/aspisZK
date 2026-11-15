/-
F1 (fidelity run, test only). The driver of the native executable `f1run`:

  f1run selftest <out>                      the external-realisation test lines (F1.SelfTest)
  f1run program <fixture.f1px>              the emitted entry `AspisX1.process_r1_cost_probe_instruction`
                                            on one program-level fixture (clock from F1_CLOCK); the program's
                                            log, return data and account writes are F1REC lines on stderr
  f1run trace <list> <dir>                  the S3 intermediate values (F1.Trace) per verify-level fixture
  f1run scan <out>                          the crafted-block test of `queries_from_pairs` (F1.ScanTest)
  f1run verify <list> <out>                 the emitted `one_tx.verify_unobserved` at the program's digest
                                            instance (`SolanaDigest`) on each verify-level fixture listed; with
                                            F1_DIGESTS set every `hashv` call is an F1REC line on stderr

One JSON object per line on stdout (or <out>). The pure evaluation is forced by an IO action that takes its
printed outcome, so the measured time covers it.
Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.Funs
public import F1.Fixture
public import F1.Print
public import F1.SelfTest
public import F1.Trace
public import F1.ScanTest
@[expose] public section
open Aeneas Aeneas.Std AspisX1

namespace F1.Main

@[noinline] def force (s : String) : IO Nat := do
  if s.length == 0 then IO.print ""
  return s.length

def baseName (p : String) : String := (p.splitOn "/").getLast!

def runProgram (path : String) : IO String := do
  let b ← IO.FS.readBinFile path
  match F1.Fx.run F1.Fx.programInput b with
  | .error e => return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"program\",\"fixture_error\":{F1.Pr.jsonString e}}"
  | .ok inp =>
    let accounts := F1.sliceOfList inp.accounts
    let data := F1.sliceOfBytes inp.data
    let t0 ← IO.monoNanosNow
    let res := F1.Pr.outcome (process_r1_cost_probe_instruction inp.programId accounts data)
      (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.programError)
    let _ ← force res
    let t1 ← IO.monoNanosNow
    return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"program\",\"result\":{F1.Pr.jsonString res},\"ms\":{(t1 - t0) / 1000000}}"

def runLink (path : String) : IO String := do
  let b ← IO.FS.readBinFile path
  match F1.Fx.run F1.Fx.programInput b with
  | .error e => return e
  | .ok inp =>
    let res := F1.Pr.outcome
      (r1_pool_adapter.process inp.programId (F1.sliceOfList inp.accounts) (F1.sliceOfBytes inp.data))
      (fun x => F1.Pr.rustResult x (fun o => match o with
        | none => "None"
        | some v => "Some(" ++ F1.Pr.hex (F1.bytesOfList v.val) ++ ")") F1.Pr.programError)
    let _ ← force res
    return res

def runVerify (path : String) : IO String := do
  let b ← IO.FS.readBinFile path
  match F1.Fx.run F1.Fx.verifyInput b with
  | .error e => return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"verify\",\"fixture_error\":{F1.Pr.jsonString e}}"
  | .ok inp =>
    let proof := F1.sliceOfBytes inp.proof
    let t0 ← IO.monoNanosNow
    let res := F1.Pr.outcome
      (aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved SolanaDigest.Insts.Aspis_coreDigestDigest32
        inp.stmt proof ())
      (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.verifierError)
    let _ ← force res
    let t1 ← IO.monoNanosNow
    return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"verify\",\"result\":{F1.Pr.jsonString res},\"ms\":{(t1 - t0) / 1000000}}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["selftest", out] =>
    let ls ← F1.Test.lines
    IO.FS.writeFile out (String.join (ls.toList.map (· ++ "\n")))
    IO.println s!"selftest lines {ls.size}"
    return 0
  | ["scan", out] =>
    IO.FS.writeFile out (String.join (F1.Scan.lines.map (· ++ "\n")))
    IO.println s!"scan lines {F1.Scan.lines.length}"
    return 0
  | ["link", path] =>
    IO.println (← runLink path)
    return 0
  | "program" :: paths =>
    for p in paths do
      IO.println (← runProgram p)
      (← IO.getStdout).flush
    return 0
  | ["trace", list, dir] =>
    let files := ((← IO.FS.readFile list).splitOn "\n").filter (· != "")
    for f in files do
      let b ← IO.FS.readBinFile f
      match F1.Fx.run F1.Fx.verifyInput b with
      | .error e => IO.FS.writeFile s!"{dir}/{baseName f}.trace" s!"fixture_error\t{e}\n"
      | .ok inp =>
        let text ← try
            let ls ← F1.Trace.lines inp.stmt (F1.sliceOfBytes inp.proof)
            pure (String.join (ls.map (· ++ "\n")))
          catch e => pure s!"trace_error\t{e}\n"
        IO.FS.writeFile s!"{dir}/{baseName f}.trace" text
    return 0
  | ["verify", list, out] =>
    let files := ((← IO.FS.readFile list).splitOn "\n").filter (· != "")
    let h ← IO.FS.Handle.mk out .write
    for f in files do
      let line ← runVerify f
      h.putStrLn line
      h.flush
    return 0
  | _ =>
    IO.eprintln "usage: f1run selftest <out> | scan <out> | program <fixture>... | trace <list> <dir> | verify <list> <out>"
    return 2

end F1.Main

def main (args : List String) : IO UInt32 := F1.Main.main args
