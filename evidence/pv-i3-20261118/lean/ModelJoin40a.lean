import ModelJoin39a
import ModelJoin39b
import I3FixedRoundDegree

#check I3.hpre_join39
#check I3.TerminalIsEmitted39
#check I3.fixed_round_degree
#check I3.terminal_cube_sum_zero33
#check PTOP.SpecAttemptPivot.terminalDegree

/- Lane audit, model revision 59dfd9aeb98. Pre is deterministic BEFORE
   sourceColumns; it is not built.columns. Each row cites the model read and
   the emitted object. W42: ComposeInstance42P.lean:129-132 delegates to
   instanceWitness22; witnessAt23 is ComposeArithmetic23P.lean:557-565.
   lane | model read | corresponding emitted object
   0 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[0] (trace; digest uses these same trace lanes)
   1 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[1] (trace; digest uses these same trace lanes)
   2 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[2] (trace; digest uses these same trace lanes)
   3 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[3] (trace; digest uses these same trace lanes)
   4 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[4] (trace; digest uses these same trace lanes)
   5 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[5] (trace; digest uses these same trace lanes)
   6 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[6] (trace; digest uses these same trace lanes)
   7 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[7] (trace; digest uses these same trace lanes)
   8 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[8] (trace; digest uses these same trace lanes)
   9 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[9] (trace; digest uses these same trace lanes)
  10 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[10] (trace; digest uses these same trace lanes)
  11 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[11] (trace; digest uses these same trace lanes)
  12 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[12] (trace; digest uses these same trace lanes)
  13 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[13] (trace; digest uses these same trace lanes)
  14 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[14] (trace; digest uses these same trace lanes)
  15 | TraceModelP.lean:71-80; EarlyRows.lean:35-41 | compiled.semantic_c1.c1[15] (trace; digest uses these same trace lanes)
  16 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[0] via A; pre cell is zero
  17 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[1] via A; pre cell is zero
  18 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[2] via A; pre cell is zero
  19 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[3] via A; pre cell is zero
  20 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[4] via A; pre cell is zero
  21 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[5] via A; pre cell is zero
  22 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[6] via A; pre cell is zero
  23 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[7] via A; pre cell is zero
  24 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[8] via A; pre cell is zero
  25 | ConcreteSources.lean:90-97; EarlyRows.lean:60-63 | sampled mask_only_c1[9] via A; pre cell is zero
   26 | witnessAt23:557-559; EarlyRows.lean:35-41 | padded H1 from helperR; pre ignored
   27 | ConcreteSources.lean:95-97; EarlyRows.lean:60-63 | sampled g via A; pre zero
   28 | ConcreteSources.lean:95-97; EarlyRows.lean:68-73 | sampled d via A; pre zero
   TraceValidityP.lean:256-258 adjusts only lanes 0..15, passing other
   pre lanes through; witnessAt23 overwrites 26. sourceColumns adds A/B.
   The digest constraints use trace columns, not separate pre digest lanes
   (I3CompleteCompositionModel:24-30). preOf39 is right for the deterministic
   lane assignment, conditional on the still-unproved source/column matching
   and on the dependent-cell adjustment: it is not a map of built.columns. -/
