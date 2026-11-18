import AspisRR62RecoveryResidual
import AspisRR63MissingLabelBoundary
import AspisRR64MissingLabelSHA2
import AspisRR65AllOpeningCoverage
import AspisRR67DuplicateHonestLeaf
import AspisRR68SavesStructured
import AspisRR69AcceptedPositions
import AspisRR69DecodedPaths
import AspisRR69PositionInterface
import AspisRR69VisibleSave
import AspisRR70AcceptedCarrier
import AspisRR70CarrierTransport
import AspisRR71AcceptedCap
import AspisRR71HistoricalCap
import AspisRR71SourceEnvelope
import AspisRR72ChronologicalCandidates
import AspisRR72PriorCutAudit
import AspisRR73QueryOccurrences
import AspisRR73TranscriptQueries
import AspisRR75BindingAudit
import AspisRR75SamplerCharge
import AspisRR76PrefixSourceStop
import AspisRR77AcceptedPrefix
import AspisRR77ActualCalls
import AspisRR77CanonicalReads
import AspisRR77CanonicalRecorded
import AspisRR77CanonicalState
import AspisRR77ChainBinding
import AspisRR77ChainedGuard
import AspisRR77ChallengeBinding
import AspisRR77QueriedOrCollision
import AspisRR77QueryReceipts
import AspisRR77TranscriptChained
import AspisRR79FreshPrediction
import AspisRR79PublicationAudit
import AspisRR80DescentAudit
import AspisRR80Outside
import AspisRR81HonestChildAudit
import AspisRR82ReadClassificationAudit
import AspisRR83FrameOverlap
import AspisRR84HonestRunsClassified
import AspisRR84SourceWidths
import AspisRR85PublicationBoundary
import Lean

/-! Reproducible declaration dependency census; no new mathematical theorem. -/
open Lean
namespace AspisRR.Round86.Census
partial def rootPath (env : Environment) (name : Name) (active : List Name) :
    StateM (Std.HashMap Name (Option (List Name))) (Option (List Name)) := do
  if name == `AspisRR.Round54.RootsBuilt then return some [name]
  if active.contains name then return none
  if !(name.toString.startsWith "AspisRR.") then return none
  if let some cached := (← get).get? name then return cached
  let mut answer := none
  if let some ci := env.find? name then
    let exprs := ci.type :: (ci.value? true).toList
    for expr in exprs do
      for dep in expr.getUsedConstants do
        if answer.isNone then
          if let some path ← rootPath env dep (name :: active) then
            answer := some (name :: path)
  modify (fun cache => cache.insert name answer)
  return answer

run_cmd do
  let env ← getEnv
  let candidates := env.constants.toList.filter fun (name,ci) =>
    match ci with
    | .thmInfo _ =>
      let parts := name.toString.splitOn "."
      name.toString.startsWith "AspisRR.Round" &&
        match ((parts[1]?.getD "").drop 5).toString.toNat? with
        | some n => 62 ≤ n && n ≤ 85
        | none => false
    | _ => false
  let sorted := candidates.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut cache := ({} : Std.HashMap Name (Option (List Name)))
  let mut total := 0
  let mut consumers := 0
  for (name,_) in sorted do
    total := total + 1
    let (path,cache') := (rootPath env name []).run cache
    cache := cache'
    if let some path := path then
      consumers := consumers + 1
      logInfo m!"CONSUMER {name} | {String.intercalate " -> " (path.map Name.toString)}"
  logInfo m!"CENSUS theorems={total} consumers={consumers}"
end AspisRR.Round86.Census
