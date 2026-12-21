import model4.Probe
import Lean

open Lean
namespace V2Model.Model4
/-- The import cache predates this profile. Recheck consumers of the changed
constants in a disposable kernel environment. Keep the imported declarations
and discard the result of each fresh check. -/
def roots : List Name := [
  ``V2.Sound.RO.Exchange.header,
  ``V2.Sound.RO.Exchange.Strict.Sequential.format,
  ``V2.Cost2.replayTranscriptM,
  ``V2.Cost3.magicPrefix,
  ``V2.Cost3.replayByteTranscriptCost,
  ``V2.ZK.Campaign.Seeded.Online.Wire.headerBytes,
  ``V2.ZK3.Campaign.Seeded.Online.Wire.headerBytes,
  ``V2.SimSound.header_length,
  ``V2.SimSound.shape_props,
  ``V2.SimSound3.shape_props,
  ``V2.SimSound3.header_length]

def consumers (env : Environment) : Array ConstantInfo := Id.run do
  let mut result := #[]
  for mod in env.header.moduleData do
    for ci in mod.constants do
      if ci.name.getRoot == `V2 || ci.name.getRoot == `V2Model ||
          ci.name.getRoot == `_private && (ci.name.toString.contains ".V2.") then
        if ci.getUsedConstantsAsSet.toList.any (roots.contains ·) then
          result := result.push ci
  return result

set_option maxHeartbeats 1600000 in
run_cmd do
  let targets := consumers (← getEnv)
  logInfo m!"Direct wire consumers: {targets.size}"
  let env := (← getEnv).toKernelEnv
  let fresh := `V2Model.Model4.disposable
  let mut checked : Nat := 0
  for ci in targets do
    let decl : Declaration ← match ci with
      | .thmInfo t => pure (Declaration.thmDecl {t with «name» := fresh, «all» := [fresh]})
      | .defnInfo d => pure (Declaration.defnDecl {d with «name» := fresh, «all» := [fresh]})
      | .opaqueInfo o => pure (Declaration.opaqueDecl {o with «name» := fresh, «all» := [fresh]})
      | _ => throwError "unexpected declaration {ci.name}"
    let limit := (← IO.getNumHeartbeats) + 50000000
    match env.addDeclCore limit.toUSize 4096 decl (cancelTk? := none) with
    | .ok _ => checked := checked + 1
    | .error _ => logError m!"kernel rejected {ci.name}"
  logInfo m!"Kernel checks: {checked}"
end V2Model.Model4
