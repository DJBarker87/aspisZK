import GuardChartPivot
import Lean

#check PTOP.GuardChartPivot.chart_rank
#print axioms PTOP.GuardChartPivot.chart_rank
#check PTOP.GuardChartPivot.support_transpose
#print axioms PTOP.GuardChartPivot.support_transpose

-- Constant traversal follows the prior code rebuild's native-sharing audit.
open Lean Elab Command

elab "#unify_no_rejected_row" : command => do
  let env ← getEnv
  let roots := [``PTOP.GuardChartPivot.chart_rank,
    ``PTOP.GuardChartPivot.support_transpose]
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if !seen.contains n then
        seen := seen.insert n
        if let some info := env.find? n then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if seen.contains `I2.StdVecReserveRows72Success then
      throwError "{root}: rejected row occurs in the type/proof constant closure"
    logInfo m!"NO_REJECTED_ROW\t{root}\t{seen.toList.length}"

#unify_no_rejected_row
