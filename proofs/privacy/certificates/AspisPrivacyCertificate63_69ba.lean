import AspisPrivacyCertificate63_69az
import AspisPrivacyCertificate63_69aw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Same native class fixes reached entropy success at EVERY attempt.
All tag, receipt and entropy suppliers are discharged internally. ADDED
facts are the public precheck and the actual class equality only. -/
theorem native_live_same_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (k : Fin 8)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v) :
    (∃ target sec, Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
      8 0 store k.val target ∧ getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
        ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec) ↔
    (∃ target sec, Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v))
      8 0 store k.val target ∧ getSecrets ((withCoins50 s0 (jointCoins62 v)).data k.val).coins
        ((withCoins50 s0 (jointCoins62 v)).data k.val).available = .ok sec) := by
  have tags_added := native_tags_same_class69 s0 store x u v class_added
  have precheck_u_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 u)) = true := precheck_added
  have precheck_v_added : publicPrecheck21 (withCoins50 s0 (jointCoins62 v)) = true := precheck_added
  simp only [honestCallGuarded_eval21,precheck_u_added,precheck_v_added,ite_true] at tags_added
  constructor
  · rintro ⟨target,sec,reached_added,entropy_added⟩
    exact reached_entropy_tags_transport69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v)
      (withCoins50 s0 (jointCoins62 u)) (withCoins50 s0 (jointCoins62 v)) 8 0 store store
      tags_added k.val target sec reached_added entropy_added
  · rintro ⟨target,sec,reached_added,entropy_added⟩
    exact reached_entropy_tags_transport69 (nativeHash68 s0 store x v) (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 v)) (withCoins50 s0 (jointCoins62 u)) 8 0 store store
      tags_added.symm k.val target sec reached_added entropy_added

#print axioms native_live_same_class69
end PTOP.AspisPrivacyCertificate62
