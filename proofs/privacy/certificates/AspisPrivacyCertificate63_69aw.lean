import AspisPrivacyCertificate63_69au

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Same class fixes the entire chronological tag list, with no Good,
inventory, complementary-coordinate or output equality assumption. -/
theorem native_tags_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    (eval (nativeHash68 s0 store x u) (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.attempts.map
      (fun r => pathClass21 r.result.outcome) =
    (eval (nativeHash68 s0 store x v) (honestCallGuarded21 (withCoins50 s0 (jointCoins62 v)) store)).2.attempts.map
      (fun r => pathClass21 r.result.outcome) := by
  have left_added := guarded_tags69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
  have right_added := guarded_tags69 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) store
  exact left_added.trans ((congrArg (guardedTags69 s0) class_added).trans right_added.symm)

#print axioms native_tags_same_class69
end PTOP.AspisPrivacyCertificate62
