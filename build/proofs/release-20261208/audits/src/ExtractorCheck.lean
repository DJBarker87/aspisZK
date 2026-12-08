import Lean
import AspisRRKSC5Final
import GSByteJointSpendExtractor
import RawCutWordsFromRunPublicValidBin
open Lean Elab Command

#check @AspisR1.GSByteJointSpendExtractor.returned_valid
#check @AspisR1.RawCutWordsFromRunPublicValidBin.extractFromRun_returned_valid
#print axioms AspisR1.GSByteJointSpendExtractor.returned_valid
#print axioms AspisR1.RawCutWordsFromRunPublicValidBin.extractFromRun_returned_valid

/-- Constants reachable from a constant through types and through the bodies of definitions (not proofs). -/
elab "#defclosure " a:ident : command => do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[a.getId]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | some ci =>
      let body : Array Name := match ci with
        | .defnInfo d => d.value.getUsedConstantsAsSet.toArray
        | _ => #[]
      for u in ci.type.getUsedConstantsAsSet.toArray ++ body do
        if !visited.contains u then stack := stack.push u
    | none => pure ()
  let hits := visited.toArray.filter (fun n => (n.toString.splitOn "xtract").length > 1) |>.qsort (fun x y => x.toString < y.toString)
  logInfo m!"closure of {a.getId}: {visited.size} constants; with 'xtract' in the name ({hits.size}): {hits}"

#defclosure AspisRR.RoundKSC2.nodeCampaignWin
#defclosure AspisRR.RoundKSC5.campaign_D4_final
