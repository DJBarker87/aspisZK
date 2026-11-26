import AspisPrivacyCertificate63_69el
import AspisPrivacyCertificate63_69bo
import AspisPrivacyCertificate63_69ba
import AspisPrivacyCertificate63_69dx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33 material33

/-- The actual native class fixes the attempt tag at every pair of
reached stores at the SAME index. ADDED facts are precheck, class equality
and the two original reached receipts; no label/length/answer premise. -/
theorem native_reached_tags_pair69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (k : Nat) (left_store right_store : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (left_reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k left_store)
    (right_reached_added : Reached35 (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 v)) 8 0 store k right_store) :
    pathClass21 (eval (nativeHash68 s0 store x u)
      (attemptCode21 (withCoins50 s0 (jointCoins62 u)) k left_store)).2.outcome =
    pathClass21 (eval (nativeHash68 s0 store x v)
      (attemptCode21 (withCoins50 s0 (jointCoins62 v)) k right_store)).2.outcome := by
  have tags_added := native_tags_same_class69 s0 store x u v class_added
  have left_precheck_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true := precheck_added
  have right_precheck_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 v)) = true := precheck_added
  simp only [honestCallGuarded_eval21,left_precheck_added,right_precheck_added,ite_true] at tags_added
  exact reached_tags_pair69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v)
    (withCoins50 s0 (jointCoins62 u)) (withCoins50 s0 (jointCoins62 v)) 8 0 store store tags_added
    k left_store right_store left_reached_added right_reached_added

#print axioms native_reached_tags_pair69
end PTOP.AspisPrivacyCertificate62
