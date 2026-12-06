import AspisPrivacyCertificate63_68ai
import AspisPrivacyCertificate63_68aj

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Low-rank words take the computed source fallback, with no assumed
circle-distinctness row. -/
theorem circle_sample_low68 (b : State) (second : Bool)
    (low_added : Semantic.rank b < 2147483647^2) :
    circleSample4 second b = circleMap4 (fallbackParameter4 second) := by
  rw [circleSample4,circle_try_low68 b low_added]
  simp only [Option.getD_none,fallback_try68,Option.getD_some]

/-- This discharges the circle gate for the exact source hash of the
all-index test. Its query scanner is a separate obligation. -/
theorem plainHash_circles_distinct68 {C D : Type} (s0 : CallInputs21 C D)
    (store : Store) (coins : PC50) (a b : Bytes) :
    circleSample4 false (plainHash68 s0 store coins a) ≠
      circleSample4 true (plainHash68 s0 store coins b) := by
  rw [circle_sample_low68 _ false (plainHash_rank68 s0 store coins a),
    circle_sample_low68 _ true (plainHash_rank68 s0 store coins b)]
  exact fallback_circles_distinct68

#print axioms circle_sample_low68
#print axioms plainHash_circles_distinct68
end PTOP.AspisPrivacyCertificate62
