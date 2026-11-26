import AspisPrivacyCertificate63_69dr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Actual native history attachment at any reached attempt. ADDED facts
are precheck and reachability only; predecessor lengths remain explicit
when this supplier is used in a two-endpoint comparison. -/
theorem native_reached_attempt_segment69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k target) :
    ∃ before after, nativeHistory68 s0 store x u = before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (attempt33 (withCoins50 s0 (jointCoins62 u)) k target)).1 ++ after := by
  change ∃ before after, (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
    (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).1 = before ++ _ ++ after
  rw [guarded33,if_pos (show publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true from precheck_added)]
  exact reached_labelled_segment69 _ _ 8 0 store k target reached_added

#print axioms native_reached_attempt_segment69
end PTOP.AspisPrivacyCertificate62
