#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import pathlib,re,sys
w=pathlib.Path(sys.argv[1]); d=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else w/'x19/dump'; d.mkdir(exist_ok=False)
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
    raw=w/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}'
    names=[]
    for m in ['TypesExternal','FunsExternal']:
        names+=re.findall(r'^axiom\s+(\S+)',(raw/f'{m}_Template.lean').read_text(),re.M)
    code='''module
public import NS.FunsExternal
open Lean Elab Command Meta
set_option pp.fullNames true
set_option format.width 100000
run_cmd do
  let env ← getEnv
  let names : List Name := [NAMES]
  for n in names do
    let some ci := env.find? n | throwError "missing {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let deps := ci.type.getUsedConstants.toList.map fun c =>
      let mod := match env.getModuleIdxFor? c with
        | some i => (env.header.moduleNames[i]!).toString
        | none => "CURRENT"
      Json.mkObj [("name", toJson c.toString), ("module", toJson mod)]
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty), ("expr", toJson (repr ci.type).pretty), ("deps", toJson deps)]
    logInfo m!"X19JSON {row.compress}"
  for (n, ci) in env.constants.toList do
    if !(n.toString.startsWith "NS.") then
      if let some i := env.getModuleIdxFor? n then
        let mod := env.header.moduleNames[i]!
        if mod == `NS.Types then
          let ty ← liftTermElabM <| Meta.ppExpr ci.type
          let row := Json.mkObj [("name", toJson n.toString), ("module", toJson mod.toString), ("type", toJson ty.pretty)]
          logInfo m!"X19GLOBAL {row.compress}"
'''.replace('NS',ns).replace('NAMES',', '.join('`'+n for n in names))
    (d/f'{prog}.lean').write_text(code)
