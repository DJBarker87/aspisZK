import Priv.P12.TraceSample

namespace V2.ZK.Packed.Eval
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem BasisTo1 : check 119 Trace.lhs Five.trCell 0 1 = true := firstTrace
theorem BasisAt1 : check 119 Trace.lhs Five.trCell 1 3 = true := by decide +kernel
theorem BasisTo4 : check 119 Trace.lhs Five.trCell 0 4 = true :=
  append 119 Trace.lhs Five.trCell 1 3 BasisTo1 BasisAt1
theorem BasisAt4 : check 119 Trace.lhs Five.trCell 4 1 = true := firstCircle
theorem BasisTo5 : check 119 Trace.lhs Five.trCell 0 5 = true :=
  append 119 Trace.lhs Five.trCell 4 1 BasisTo4 BasisAt4
theorem BasisAt5 : check 119 Trace.lhs Five.trCell 5 2 = true := by decide +kernel
theorem BasisTo7 : check 119 Trace.lhs Five.trCell 0 7 = true :=
  append 119 Trace.lhs Five.trCell 5 2 BasisTo5 BasisAt5
theorem BasisAt7 : check 119 Trace.lhs Five.trCell 7 3 = true := by decide +kernel
theorem BasisTo10 : check 119 Trace.lhs Five.trCell 0 10 = true :=
  append 119 Trace.lhs Five.trCell 7 3 BasisTo7 BasisAt7
theorem BasisAt10 : check 119 Trace.lhs Five.trCell 10 4 = true := by decide +kernel
theorem BasisTo14 : check 119 Trace.lhs Five.trCell 0 14 = true :=
  append 119 Trace.lhs Five.trCell 10 4 BasisTo10 BasisAt10
theorem BasisAt14 : check 119 Trace.lhs Five.trCell 14 3 = true := by decide +kernel
theorem BasisTo17 : check 119 Trace.lhs Five.trCell 0 17 = true :=
  append 119 Trace.lhs Five.trCell 14 3 BasisTo14 BasisAt14
theorem BasisAt17 : check 119 Trace.lhs Five.trCell 17 4 = true := by decide +kernel
theorem BasisTo21 : check 119 Trace.lhs Five.trCell 0 21 = true :=
  append 119 Trace.lhs Five.trCell 17 4 BasisTo17 BasisAt17
theorem BasisAt21 : check 119 Trace.lhs Five.trCell 21 3 = true := by decide +kernel
theorem BasisTo24 : check 119 Trace.lhs Five.trCell 0 24 = true :=
  append 119 Trace.lhs Five.trCell 21 3 BasisTo21 BasisAt21
theorem BasisAt24 : check 119 Trace.lhs Five.trCell 24 4 = true := by decide +kernel
theorem BasisTo28 : check 119 Trace.lhs Five.trCell 0 28 = true :=
  append 119 Trace.lhs Five.trCell 24 4 BasisTo24 BasisAt24
theorem BasisAt28 : check 119 Trace.lhs Five.trCell 28 3 = true := by decide +kernel
theorem BasisTo31 : check 119 Trace.lhs Five.trCell 0 31 = true :=
  append 119 Trace.lhs Five.trCell 28 3 BasisTo28 BasisAt28
theorem BasisAt31 : check 119 Trace.lhs Five.trCell 31 4 = true := by decide +kernel
theorem BasisTo35 : check 119 Trace.lhs Five.trCell 0 35 = true :=
  append 119 Trace.lhs Five.trCell 31 4 BasisTo31 BasisAt31
theorem BasisAt35 : check 119 Trace.lhs Five.trCell 35 32 = true := by decide +kernel
theorem BasisTo67 : check 119 Trace.lhs Five.trCell 0 67 = true :=
  append 119 Trace.lhs Five.trCell 35 32 BasisTo35 BasisAt35
theorem BasisAt67 : check 119 Trace.lhs Five.trCell 67 28 = true := by decide +kernel
theorem BasisTo95 : check 119 Trace.lhs Five.trCell 0 95 = true :=
  append 119 Trace.lhs Five.trCell 67 28 BasisTo67 BasisAt67
theorem BasisAt95 : check 119 Trace.lhs Five.trCell 95 24 = true := by decide +kernel
theorem BasisTo119 : check 119 Trace.lhs Five.trCell 0 119 = true :=
  append 119 Trace.lhs Five.trCell 95 24 BasisTo95 BasisAt95

#print axioms BasisTo119
end V2.ZK.Packed.Eval
