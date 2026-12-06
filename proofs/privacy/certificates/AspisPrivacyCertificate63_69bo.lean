import AspisPrivacyCertificate63_69bn
import AspisPrivacyCertificate63_69aw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Same native class fixes reached material-entry existence at every attempt.
ADDED facts are the public precheck and actual class equality only. -/
theorem native_material_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (k : Fin 8)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    (∃ target, Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
      8 0 store k.val target ∧ Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
        (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k.val target) s0.publicInput)) ↔
    (∃ target, Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v))
      8 0 store k.val target ∧ Nonempty (MaterialEntry35 (nativeHash68 s0 store x v)
        (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k.val target) s0.publicInput)) := by
  have tags_added := native_tags_same_class69 s0 store x u v class_added
  have precheck_u_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true := precheck_added
  have precheck_v_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 v)) = true := precheck_added
  simp only [honestCallGuarded_eval21,precheck_u_added,precheck_v_added,ite_true] at tags_added
  constructor
  · rintro ⟨target,reached_added,entry_added⟩
    exact reached_material_tags_transport69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 u)) (withCoins50 s0 (jointCoins62 v)) 8 0 store store
      tags_added k.val target reached_added entry_added
  · rintro ⟨target,reached_added,entry_added⟩
    exact reached_material_tags_transport69 (nativeHash68 s0 store x v) (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 v)) (withCoins50 s0 (jointCoins62 u)) 8 0 store store
      tags_added.symm k.val target reached_added entry_added

#print axioms native_material_same_class69
end PTOP.AspisPrivacyCertificate62
