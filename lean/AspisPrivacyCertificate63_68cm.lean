import AspisPrivacyCertificate63_68ci
import AspisPrivacyCertificate63_68cj
import AspisPrivacyCertificate63_68ck

noncomputable section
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
attribute [local irreducible] sourceHash35 sim62

/-- The complete original first prelude, including both streams and both
salt tables, at the two adversarial sanity points. -/
def publicationPrelude68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool) :
    List ((Occurrence33 × Bytes) × State) :=
  let t := publicationFixture68 s0 enabled
  (eval (nativeLabelHash36s (switchedHash68 t [] changed))
    (labelledPrelude36s (withCoins50 t (publicationCoins68 changed)) 0 [])).1

/-- Actual root-switch sanity for the COMPLETE first-prelude prefix, at both
publishing settings: cache patterns and every answer agree through their
producers. All path/count/cache/answer facts are discharged internally. The
ADDED antecedents are only the original guard and first entropy availability.
The remaining call suffix and full simulator output are separate obligations. -/
theorem publication_prelude_pair68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    let left := (publicationPrelude68 s0 enabled false).map unlabelRead36s
    let right := (publicationPrelude68 s0 enabled true).map unlabelRead36s
    logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none) left =
        logConsumed66 (fun a => a = s0.publicInput.pubBytes) (fun _ => none) right ∧
      left.map Prod.snd = right.map Prod.snd := by
  let t := publicationFixture68 s0 enabled
  let x : ↥(AD57 t []) → State := fun _ => zero
  have left_prefix_added : ∃ tail, nativeHistory68 t [] x (switchedPoint68 false) =
      publicationPrelude68 s0 enabled false ++ tail :=
    labelled_prelude_prefix68 (switchedHash68 t [] false) (withCoins50 t (publicationCoins68 false)) []
      (publicationFixture_precheck68 s0 enabled guard_added)
  have right_prefix_added : ∃ tail, nativeHistory68 t [] x (switchedPoint68 true) =
      publicationPrelude68 s0 enabled true ++ tail :=
    labelled_prelude_prefix68 (switchedHash68 t [] true) (withCoins50 t (publicationCoins68 true)) []
      (publicationFixture_precheck68 s0 enabled guard_added)
  exact native_prefix_pair68 t [] (fun p : Publication => p) x (switchedPoint68 false) (switchedPoint68 true)
    guard_added (publicationFixture_precheck68 s0 enabled guard_added) (publicationFixture_width68 s0 enabled)
    (switchedPoint_good68 t [] (fun p : Publication => p) x false)
    (switchedPoint_good68 t [] (fun p : Publication => p) x true)
    _ _ left_prefix_added right_prefix_added (publication_prelude_labels68 s0 enabled available_added)
    (fun _ => rfl)

#print axioms publication_prelude_pair68
end PTOP.AspisPrivacyCertificate62
