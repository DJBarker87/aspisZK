import Pair11_5
namespace V2.Prover11.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2 V2.ProverRefine4
open V2.Prover10.Frames V2.Prover9
open scoped V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

attribute [local irreducible] vector fixture part u0 v0 u1 v1 u2 v2 u3 v3 u4 v4 u5 v5

theorem coefficients_ok {w : Series} (hw : Represents 64 w u0) :
    Checks fixture vector w := by
  have hv0 : Represents (Size 0) (V2.Prover10.Frames.folded fixture vector 0) v0 := initialV
  have hu0 : Represents (Size 0) (V2.Prover10.Frames.folded fixture w 0) u0 := hw
  have hv1 := next (by decide) hv0 c0_ok v0_ok
  have hu1 := next (by decide) hu0 c0_ok u0_ok
  have hv2 := next (by decide) hv1 c1_ok v1_ok
  have hu2 := next (by decide) hu1 c1_ok u1_ok
  have hv3 := next (by decide) hv2 c2_ok v2_ok
  have hu3 := next (by decide) hu2 c2_ok u2_ok
  have hv4 := next (by decide) hv3 c3_ok v3_ok
  have hu4 := next (by decide) hu3 c3_ok u3_ok
  have hv5 := next (by decide) hv4 c4_ok v4_ok
  have hu5 := next (by decide) hu4 c4_ok u4_ok
  intro k hk
  interval_cases k
  · exact frame (k := 0) (by decide) hv0 hu0 total0
  · exact frame (k := 1) (by decide) hv1 hu1 total1
  · exact frame (k := 2) (by decide) hv2 hu2 total2
  · exact frame (k := 3) (by decide) hv3 hu3 total3
  · exact frame (k := 4) (by decide) hv4 hu4 total4
  · exact frame (k := 5) (by decide) hv5 hu5 total5

theorem fixed : Checks fixture vector supplied := coefficients_ok initialU

def Matches (r : AspisV2Prover.ReplayIn) : Prop :=
  Represents 64 (V2.Prover10.Frames.weights r (draw fixture 0)) u0

#print axioms coefficients_ok
#print axioms fixed
end
end V2.Prover11.Arith
