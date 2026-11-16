import AspisFinalArithmeticNeeds
import AspisFinalDotPush
import AspisFinalDotRawLoop
import AspisFinalDotReduce
import AspisFinalDotScalar
import AspisFinalDotViews
import AspisFinalEquality
import AspisFinalEqualityAlgebra
import AspisFinalEqualityDigits
import AspisFinalEqualityLoop
import AspisFinalEqualityOuter
import AspisFinalEqualityStage
import AspisFinalEqualityStep
import AspisFinalKOf
import AspisFinalMessage
import AspisFinalMessageAlgebra
import AspisFinalMessageLoop
import AspisFinalMessageRead
import AspisFinalMessageStep
import AspisFinalPairAlgebra
import AspisFinalPairArithmetic
import AspisFinalPairCapture
import AspisFinalPairInner
import AspisFinalPairNoWrap
import AspisFinalPairStep
import AspisFinalPublicDots
import AspisFinalQuery
import AspisFinalQueryBasis
import AspisFinalQueryExtension
import AspisFinalQueryLoop
import AspisFinalQueryModel
import AspisFinalQueryStep
import AspisFinalRange
import AspisFinalRoundScalar
import AspisFinalRoundSchedule
import AspisFinalRoundStep
import AspisFinalRoundUpdate
import AspisFinalRounds
import AspisFinalRoundsAlgebra
import AspisFinalRoundsLoop
import AspisFinalRoundsParse
import AspisFinalSumcheckStagesCut
import AspisFinalSumcheckValue
import AspisGeometryRound3Audit
import AspisGeometryRound4Audit
import AspisResultTupleCut
import AspisSecondCoefficientAllocation
import AspisSecondCoefficientChannels
import AspisSecondCoefficients
import AspisSecondCoefficientsArithmetic
import AspisSecondCoefficientsLoop
import AspisSecondCoefficientsStep
import AspisSecondFoldAlgebra
import AspisSecondFoldArithmetic
import AspisSecondFoldConflict
import AspisSecondFoldConsistency
import AspisSecondFoldCubic
import AspisSecondFoldCut
import AspisSecondFoldFinish
import AspisSecondFoldLoop
import AspisSecondFoldModel
import AspisSecondFoldRead
import AspisSecondFoldRecord
import AspisSecondFoldRhs2
import AspisSecondFoldStep

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let m := names[i]!
    let md := env.header.moduleData[i]!
    if md.imports.isEmpty then out := out.push s!"{m}\t"
    for imp in md.imports do
      out := out.push s!"{m}\t{imp.module}"
  IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/geom/r7/import-graph.tsv.new" (String.intercalate "\n" out.toList ++ "\n")
  logInfo m!"modules {names.size} edges {out.size}"
