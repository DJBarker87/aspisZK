import Priv.P12.Fast

namespace V2.ZK.Packed.Eval
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem DirectAt255 : check 319 D.lhs fastD 255 2 = true := by decide +kernel
theorem DirectAt257 : check 319 D.lhs fastD 257 2 = true := by decide +kernel
theorem DirectAt259 : check 319 D.lhs fastD 259 2 = true := by decide +kernel
theorem DirectAt261 : check 319 D.lhs fastD 261 2 = true := by decide +kernel
theorem DirectAt263 : check 319 D.lhs fastD 263 2 = true := by decide +kernel
theorem DirectAt265 : check 319 D.lhs fastD 265 2 = true := by decide +kernel
theorem DirectAt267 : check 319 D.lhs fastD 267 2 = true := by decide +kernel

#print axioms DirectAt255
end V2.ZK.Packed.Eval
