import AspisPrivacyCertificate63_68bw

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

open AspisV8R19.OracleProgramOps

open PTOP.ComposeArithmetic24P

/-- OPEN paired sanity obligation, not an adopted row or a premise of a
claimed native bound. Use identity publication to compare the entire output,
including carried replay entries. Cache-pattern equality is the mandatory
sanity diagnostic; it is not added to the Hit transport interface. -/
def PublicationPairRemaining68 {C D : Type} (s0 : CallInputs21 C D) : Prop :=
  ∀ enabled : Bool,
    let t := publicationFixture68 s0 enabled
    let x : ↥(AD57 t []) → State := fun _ => zero
    let H := sharedHash62 t [] x
    let left := sim62 t [] (fun p : Publication => p) H (switchedPoint68 false)
    let right := sim62 t [] (fun p : Publication => p) H (switchedPoint68 true)
    classMap62 t [] x (switchedPoint68 false) = classMap62 t [] x (switchedPoint68 true) ∧
      left.2 = right.2 ∧
      logConsumed66 (fun a => a = t.publicInput.pubBytes) (fun _ => none) left.1 =
        logConsumed66 (fun a => a = t.publicInput.pubBytes) (fun _ => none) right.1

#check PublicationPairRemaining68
#check publication_native68
#check publication_same_class68
#check HitInterface68
#check CellOutputGood68
end PTOP.AspisPrivacyCertificate62
