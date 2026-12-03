import AdaptiveFullLaw
import AbstractCutBound

/-! The public kernel is an expectation over the public tape law of an
indicator: hence it lies in [0,1], and it vanishes for the empty event. -/
noncomputable section
open Classical
namespace ManySpend.FullPublication
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open PVSim.Causal PVSim.Prelude PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
set_option synthInstance.maxSize 4096
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)

theorem kernel_tape {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (v : PublicView) (c : PC50) (anchor : State)
    (test : RawObservation Pi → Prop) :
    publicKernel P publish0 v c anchor test =
      expectation (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint)
        (fun tape => indicator (test (callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
          P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v c anchor publish0 tape))) := by
  unfold publicKernel
  rw [← callDraw_law]
  unfold publicTapeLaw
  rw [expectation_tapeLaw]
  have h : expectation (publicSeedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint) = seedExpect pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint := by
    funext f
    exact expectation_publicSeedLaw _ _ _ _ _ _ _ _ _ _ f
  rw [h]

theorem kernel_bounds {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (v : PublicView) (c : PC50) (anchor : State)
    (test : RawObservation Pi → Prop) :
    0 ≤ publicKernel P publish0 v c anchor test ∧ publicKernel P publish0 v c anchor test ≤ 1 := by
  rw [kernel_tape]
  constructor
  · exact expectation_nonneg _ _ (fun t => by unfold indicator; split <;> norm_num)
  · exact expectation_le_const _ _ 1 (fun t => by unfold indicator; split <;> norm_num)

theorem kernel_false {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi) (v : PublicView) (c : PC50) (anchor : State)
    (test : RawObservation Pi → Prop) (never : ∀ o, ¬ test o) :
    publicKernel P publish0 v c anchor test = 0 := by
  rw [kernel_tape]
  have z : (fun tape => indicator (test (callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v c anchor publish0 tape))) =
      fun _ => 0 := by
    funext t; unfold indicator; rw [if_neg (never _)]
  rw [z, expectation_const]

end ManySpend.FullPublication
end
#print axioms ManySpend.FullPublication.kernel_tape
#print axioms ManySpend.FullPublication.kernel_bounds
#print axioms ManySpend.FullPublication.kernel_false
