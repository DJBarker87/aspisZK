import Priv.P12.LastD

namespace V2.ZK.Packed.Eval
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem DirectTo8 : check 319 D.lhs fastD 0 8 = true := by rw [fastD_eq]; exact initial
theorem DirectAt8 : check 319 D.lhs fastD 8 32 = true := by decide +kernel
theorem DirectTo40 : check 319 D.lhs fastD 0 40 = true :=
  append 319 D.lhs fastD 8 32 DirectTo8 DirectAt8
theorem DirectAt40 : check 319 D.lhs fastD 40 32 = true := by decide +kernel
theorem DirectTo72 : check 319 D.lhs fastD 0 72 = true :=
  append 319 D.lhs fastD 40 32 DirectTo40 DirectAt40
theorem DirectAt72 : check 319 D.lhs fastD 72 29 = true := by decide +kernel
theorem DirectTo101 : check 319 D.lhs fastD 0 101 = true :=
  append 319 D.lhs fastD 72 29 DirectTo72 DirectAt72
theorem DirectAt101 : check 319 D.lhs fastD 101 35 = true := by decide +kernel
theorem DirectTo136 : check 319 D.lhs fastD 0 136 = true :=
  append 319 D.lhs fastD 101 35 DirectTo101 DirectAt101
theorem DirectAt136 : check 319 D.lhs fastD 136 8 = true := by rw [fastD_eq]; exact terminal
theorem DirectTo144 : check 319 D.lhs fastD 0 144 = true :=
  append 319 D.lhs fastD 136 8 DirectTo136 DirectAt136
theorem DirectAt144 : check 319 D.lhs fastD 144 36 = true := by decide +kernel
theorem DirectTo180 : check 319 D.lhs fastD 0 180 = true :=
  append 319 D.lhs fastD 144 36 DirectTo144 DirectAt144
theorem DirectAt180 : check 319 D.lhs fastD 180 40 = true := by decide +kernel
theorem DirectTo220 : check 319 D.lhs fastD 0 220 = true :=
  append 319 D.lhs fastD 180 40 DirectTo180 DirectAt180
theorem DirectAt220 : check 319 D.lhs fastD 220 35 = true := by decide +kernel
theorem DirectTo255 : check 319 D.lhs fastD 0 255 = true :=
  append 319 D.lhs fastD 220 35 DirectTo220 DirectAt220
theorem DirectTo257 : check 319 D.lhs fastD 0 257 = true :=
  append 319 D.lhs fastD 255 2 DirectTo255 DirectAt255
theorem DirectTo259 : check 319 D.lhs fastD 0 259 = true :=
  append 319 D.lhs fastD 257 2 DirectTo257 DirectAt257
theorem DirectTo261 : check 319 D.lhs fastD 0 261 = true :=
  append 319 D.lhs fastD 259 2 DirectTo259 DirectAt259
theorem DirectTo263 : check 319 D.lhs fastD 0 263 = true :=
  append 319 D.lhs fastD 261 2 DirectTo261 DirectAt261
theorem DirectTo265 : check 319 D.lhs fastD 0 265 = true :=
  append 319 D.lhs fastD 263 2 DirectTo263 DirectAt263
theorem DirectTo267 : check 319 D.lhs fastD 0 267 = true :=
  append 319 D.lhs fastD 265 2 DirectTo265 DirectAt265
theorem DirectTo269 : check 319 D.lhs fastD 0 269 = true :=
  append 319 D.lhs fastD 267 2 DirectTo267 DirectAt267
theorem DirectAt269 : check 319 D.lhs fastD 269 25 = true := by decide +kernel
theorem DirectTo294 : check 319 D.lhs fastD 0 294 = true :=
  append 319 D.lhs fastD 269 25 DirectTo269 DirectAt269
theorem DirectAt294 : check 319 D.lhs fastD 294 25 = true := by decide +kernel
theorem DirectTo319 : check 319 D.lhs fastD 0 319 = true :=
  append 319 D.lhs fastD 294 25 DirectTo294 DirectAt294

#print axioms DirectTo319
end V2.ZK.Packed.Eval
