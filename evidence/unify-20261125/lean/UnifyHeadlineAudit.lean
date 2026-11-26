import ValidJoin49ay
import ComposeDegree42
import Never38m
import Reach38k
import CompilerRowBindEntry32b
import ModelJoin39a
import ComposeFinalWr
import ComposeReplayXvr
import ComposeStop46P
import ComposeInterface21P
import ComposeWidths35P
import ComposeReplayXuo
import FieldInstanceW
import PivotInstanceTop
import SearchRankIsLinearRank
import GuardChartPivot
import GuardChartSubblock
import EarlyTraceGuard
import LaneAcceptEquality
import Lean

#check I3.validCov_join49_literal
#print axioms I3.validCov_join49_literal
#check I3.composeFinalV_degree42
#print axioms I3.composeFinalV_degree42
#check I3.checks_never_fire38
#print axioms I3.checks_never_fire38
#check I3.entry_sumcheck_corollary38
#print axioms I3.entry_sumcheck_corollary38
#check I3.bind_entry32
#print axioms I3.bind_entry32
#check I3.hpre_join39
#print axioms I3.hpre_join39
#check PTOP.ComposeReplayX.compose_finalW
#print axioms PTOP.ComposeReplayX.compose_finalW
#check PTOP.ComposeReplayX.compose_finalX
#print axioms PTOP.ComposeReplayX.compose_finalX
#check PTOP.ComposeStop46P.total_numeric46
#print axioms PTOP.ComposeStop46P.total_numeric46
#check PVSim.Causal.class_count21
#print axioms PVSim.Causal.class_count21
#check PTOP.ComposeWidths35P.different_kinds35
#print axioms PTOP.ComposeWidths35P.different_kinds35
#check PTOP.ComposeReplayX.replayLogX_member
#print axioms PTOP.ComposeReplayX.replayLogX_member
#check FieldInstanceW.instW
#print axioms FieldInstanceW.instW
#check PTOP.SpecAttemptPivot.top_code_pivot
#print axioms PTOP.SpecAttemptPivot.top_code_pivot
#check PTOP.SearchRank.searchColumns_rank_eq
#print axioms PTOP.SearchRank.searchColumns_rank_eq
#check PTOP.GuardChartPivot.chart_rank
#print axioms PTOP.GuardChartPivot.chart_rank
#check PTOP.GuardChartPivot.support_transpose
#print axioms PTOP.GuardChartPivot.support_transpose
#check PTOP.GuardChartPivot.subblock_surjective
#print axioms PTOP.GuardChartPivot.subblock_surjective
#check PTOP.GuardChartPivot.G4aAt_full_carrier_surjective
#print axioms PTOP.GuardChartPivot.G4aAt_full_carrier_surjective
#check PTOP.GuardChartPivot.early_guard_of_full_guard
#print axioms PTOP.GuardChartPivot.early_guard_of_full_guard
#check PTOP.GuardChartPivot.lane_accept_iff_rank_eq
#print axioms PTOP.GuardChartPivot.lane_accept_iff_rank_eq

-- Constant traversal follows the prior code rebuild's native-sharing audit.
open Lean Elab Command

elab "#unify_no_rejected_row" : command => do
  let env ← getEnv
  let roots := [``I3.validCov_join49_literal,
    ``I3.composeFinalV_degree42,
    ``I3.checks_never_fire38,
    ``I3.entry_sumcheck_corollary38,
    ``I3.bind_entry32,
    ``I3.hpre_join39,
    ``PTOP.ComposeReplayX.compose_finalW,
    ``PTOP.ComposeReplayX.compose_finalX,
    ``PTOP.ComposeStop46P.total_numeric46,
    ``PVSim.Causal.class_count21,
    ``PTOP.ComposeWidths35P.different_kinds35,
    ``PTOP.ComposeReplayX.replayLogX_member,
    ``FieldInstanceW.instW,
    ``PTOP.SpecAttemptPivot.top_code_pivot,
    ``PTOP.SearchRank.searchColumns_rank_eq,
    ``PTOP.GuardChartPivot.chart_rank,
    ``PTOP.GuardChartPivot.support_transpose,
    ``PTOP.GuardChartPivot.subblock_surjective,
    ``PTOP.GuardChartPivot.G4aAt_full_carrier_surjective,
    ``PTOP.GuardChartPivot.early_guard_of_full_guard,
    ``PTOP.GuardChartPivot.lane_accept_iff_rank_eq]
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
