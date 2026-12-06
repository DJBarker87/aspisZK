import AspisPrivacyCertificate63_64w12
import AspisPrivacyCertificate63_64x2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor38P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The explicit common tape fits the original NATIVE call, not just the
standalone stream. ADDED hypotheses are admission and availability only. -/
theorem collision_native_fits64 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 [] (fun _ => word36s 7))
      (tapeOf58 collisionTape64) (fun _ => none) 0
      (eval (collisionHash64 s0.publicInput)
        (honestCallGuarded21 (withCoins50 s0 (jointCoins62 collisionTape64)) [])).1 := by
  have coins : jointCoins62 collisionTape64 = collisionCoins64 := rfl
  rw [coins,native_collision_explicit_log64 s0 precheck_added available0_added available1_added]
  exact collisionTape_fits64 s0.publicInput s0.variant (Bool.and_eq_true_iff.mp precheck_added).2

/-- Exact ORIGINAL simulator log for the cached-stream candidate. -/
theorem sim_collision_log64 {C D Pi : Type} (s0 : CallInputs21 C D) (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    (sim62 s0 [] publish0 (sharedHash62 s0 [] (fun _ => word36s 7)) collisionTape64).1 =
      collisionLog64 s0.publicInput s0.variant := by
  rw [sim_fits_log64 s0 [] publish0 (fun _ => word36s 7) collisionTape64 (collisionHash64 s0.publicInput)
    (collision_native_fits64 s0 precheck_added available0_added available1_added)]
  exact native_collision_explicit_log64 s0 precheck_added available0_added available1_added

/-- The actual class reconstruction has the intended three tags on the
original tape, including its cached expansion reads. -/
theorem collision_source_pattern64 {C D : Type} (s0 : CallInputs21 C D)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    let s := withCoins50 s0 (jointCoins62 collisionTape64)
    patternTrace21 (evaluatedPattern21
      (sourceHash35 s [] (cut38 []) (fun t => collisionTape64 (.inl t)) (fun _ => word36s 7)) s 8 0 []) =
      [.inl .maskExhausted,.inl .maskExhausted,.inr (.inl .entropyZero)] := by
  have pattern := native_pattern_fits64 s0 [] (fun _ => word36s 7) collisionTape64
    (collisionHash64 s0.publicInput) precheck_added
    (collision_native_fits64 s0 precheck_added available0_added available1_added)
  exact pattern.trans (native_collision_call64 s0 precheck_added available0_added available1_added).2.2

#print axioms collision_native_fits64
#print axioms sim_collision_log64
#print axioms collision_source_pattern64
end PTOP.AspisPrivacyCertificate62
