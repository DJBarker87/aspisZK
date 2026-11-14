/-
F1 (fidelity run, test only). The driver of the native executable `f1run`:

  f1run selftest <out>                      the external-realisation test lines (F1.SelfTest)
  f1run program <fixture.f1px>...           the emitted entry `AspisX1.process_r1_cost_probe_instruction`
                                            on each program-level fixture (clock from F1_CLOCK)
  f1run trace <list> <dir>                  the S3 intermediate values (F1.Trace) per verify-level fixture
  f1run verify <list> <out> [digests-dir]   the emitted `one_tx.verify_unobserved` at the program's digest
                                            instance (`SolanaDigest`) on each verify-level fixture listed;
                                            with a directory, every `hashv` call is written there per fixture

One JSON object per line. The pure evaluation is forced by an IO action that takes its printed outcome
before the recorded logs, return data, writes and digests are read, so no code motion can read them first.
Never imported by a proof.
-/
module
public import Aeneas
public import AspisX1.Funs
public import F1.Fixture
public import F1.Print
public import F1.SelfTest
public import F1.Trace
@[expose] public section
open Aeneas Aeneas.Std AspisX1

namespace F1.Main

@[noinline] def force (s : String) : IO Nat := do
  if s.length == 0 then IO.print ""
  return s.length

def jsonList (l : List String) : String := "[" ++ String.intercalate "," (l.map F1.Pr.jsonString) ++ "]"

def writeJson (w : F1.WriteEvent) : String :=
  s!"\{\"key\":\"{F1.Pr.hex w.key}\",\"kind\":\"{w.kind}\",\"value\":{w.value},\"ok\":{w.ok}}"

def baseName (p : String) : String := (p.splitOn "/").getLast!

def runProgram (path : String) : IO String := do
  let b ← IO.FS.readBinFile path
  match F1.Fx.run F1.Fx.programInput b with
  | .error e => return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"program\",\"fixture_error\":{F1.Pr.jsonString e}}"
  | .ok inp =>
    F1.reset
    let accounts := F1.sliceOfList inp.accounts
    let data := F1.sliceOfBytes inp.data
    let t0 ← IO.monoNanosNow
    let res := F1.Pr.outcome (process_r1_cost_probe_instruction inp.programId accounts data)
      (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.programError)
    let _ ← force res
    let t1 ← IO.monoNanosNow
    let logs ← F1.logRef.get
    let rets ← F1.returnRef.get
    let writes ← F1.writeRef.get
    let ret := match rets.back? with
      | some r => s!"\"{F1.Pr.hex r}\""
      | none => "null"
    let retTooLong := rets.any (fun r => r.size > 1024)
    return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"program\",\"result\":{F1.Pr.jsonString res}," ++
      s!"\"logs\":{jsonList logs.toList},\"return_data\":{ret},\"return_data_sets\":{rets.size}," ++
      s!"\"return_data_over_1024\":{retTooLong},\"writes\":[{String.intercalate "," (writes.toList.map writeJson)}]," ++
      s!"\"ms\":{(t1 - t0) / 1000000}}"

def digestLines (ds : Array (Array ByteArray × ByteArray)) : String :=
  String.join (ds.toList.map (fun (ps, h) => String.intercalate "," (ps.toList.map F1.Pr.hex) ++ "\t" ++ F1.Pr.hex h ++ "\n"))

def runVerify (path : String) (digestDir : Option String) : IO String := do
  let b ← IO.FS.readBinFile path
  match F1.Fx.run F1.Fx.verifyInput b with
  | .error e => return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"verify\",\"fixture_error\":{F1.Pr.jsonString e}}"
  | .ok inp =>
    F1.reset
    F1.digestOnRef.set digestDir.isSome
    let proof := F1.sliceOfBytes inp.proof
    let t0 ← IO.monoNanosNow
    let res := F1.Pr.outcome
      (aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved SolanaDigest.Insts.Aspis_coreDigestDigest32
        inp.stmt proof ())
      (fun x => F1.Pr.rustResult x (fun _ => "()") F1.Pr.verifierError)
    let _ ← force res
    let t1 ← IO.monoNanosNow
    let ds ← F1.digestRef.get
    F1.digestOnRef.set false
    let mut extra := ""
    if let some dir := digestDir then
      let text := digestLines ds
      IO.FS.writeFile s!"{dir}/{baseName path}.digests" text
      extra := s!",\"digests\":{ds.size},\"digests_sha256\":\"{F1.Pr.hex (F1.Sha256.hash text.toUTF8)}\""
    return s!"\{\"fixture\":{F1.Pr.jsonString (baseName path)},\"mode\":\"verify\",\"result\":{F1.Pr.jsonString res}{extra},\"ms\":{(t1 - t0) / 1000000}}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["selftest", out] =>
    let ls ← F1.Test.lines
    IO.FS.writeFile out (String.join (ls.toList.map (· ++ "\n")))
    IO.println s!"selftest lines {ls.size}"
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
        let r := F1.Trace.lines inp.stmt (F1.sliceOfBytes inp.proof)
        let text := F1.Pr.outcome r (fun ls => String.join (ls.map (· ++ "\n")))
        let _ ← force text
        IO.FS.writeFile s!"{dir}/{baseName f}.trace" text
    return 0
  | "verify" :: list :: out :: rest =>
    let dir := rest.head?
    let files := ((← IO.FS.readFile list).splitOn "\n").filter (· != "")
    let h ← IO.FS.Handle.mk out .write
    for f in files do
      let line ← runVerify f dir
      h.putStrLn line
      h.flush
    return 0
  | _ =>
    IO.eprintln "usage: f1run selftest <out> | program <fixture>... | trace <list> <dir> | verify <list> <out> [digests-dir]"
    return 2

end F1.Main

def main (args : List String) : IO UInt32 := F1.Main.main args
