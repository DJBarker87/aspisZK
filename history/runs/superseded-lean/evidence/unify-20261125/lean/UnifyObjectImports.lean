import Lean

/-! Read actual object imports without importing the project environment.
The two codec constants are inspected in each defining object's own data. -/
open Lean

def codecNames : Array Name := #[
  `AspisR1.PublicCodecAgreement.u64_emit_eq_index_encode,
  `AspisR1.PublicCodecAgreement.encode_toPublic_eq_wire_encode,
  `AspisR1.PublicCodecAgreement.toPublic_wireOK]

def constantSummary (data : ModuleData) : Json :=
  toJson <| data.constants.toList.filterMap fun info =>
    if codecNames.contains info.name then
      some (Json.mkObj [
        ("name", toJson info.name.toString),
        ("kind", toJson (if info.isTheorem then "theorem" else "other")),
        ("type", toJson (reprStr info.type)),
        ("levels", toJson (info.levelParams.map Name.toString)),
        ("all", toJson (match info with
          | .thmInfo t => t.all.map Name.toString
          | _ => []))])
    else none

def readSummary (root : System.FilePath) (moduleName : String) : IO Json := do
  let path := root / (moduleName.replace "." "/" ++ ".olean")
  if !(← path.pathExists) then
    return Json.mkObj [("module", toJson moduleName), ("available", toJson false)]
  let (data, _region) ← readModuleData path
  return Json.mkObj [
    ("module", toJson moduleName), ("available", toJson true),
    ("imports", toJson (data.imports.toList.map (·.module.toString))),
    ("codec_constants", constantSummary data)]

def main (args : List String) : IO UInt32 := do
  let [objects, order] := args | do
    IO.eprintln "expected OBJECT_DIRECTORY ORDER_TSV"
    return 2
  let lines := (← IO.FS.readFile order).splitOn "\n"
  for line in lines.drop 1 do
    let fields := line.splitOn "\t"
    if fields.length ≥ 2 then
      let result ← readSummary objects fields[1]!
      IO.println result.compress
  return 0
