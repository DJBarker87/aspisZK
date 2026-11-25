import AspisPrivacyCertificate63_64y2

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33 sourceHash35

/-- Concrete class equality from two fitting native runs' receipt tags.
No shared-value, path-length or address-only conclusion is assumed. -/
theorem classMap_fits_congr64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (native native' : Hash)
    (precheck_added : publicPrecheck21 s0 = true)
    (fits_u_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (fun _ => none) 0
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1)
    (fits_v_added : memoFits64 (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 v) (fun _ => none) 0
      (eval native' (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).1)
    (tags_added :
      (eval native (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.attempts.map
          (fun a => pathClass21 a.result.outcome) =
      (eval native' (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).2.attempts.map
          (fun a => pathClass21 a.result.outcome)) :
    classMap62 s0 store x u = classMap62 s0 store x v := by
  have a := native_pattern_fits64 s0 store x u native precheck_added fits_u_added
  have b := native_pattern_fits64 s0 store x v native' precheck_added fits_v_added
  have patterns := patternTrace_injective64 8 (a.trans (tags_added.trans b.symm))
  unfold classMap62 guardedPattern21
  simp only [patterns]
  rfl

#print axioms classMap_fits_congr64
end PTOP.AspisPrivacyCertificate62
