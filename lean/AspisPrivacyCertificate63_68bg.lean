import AspisPrivacyCertificate63_68bf

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- The original six-slice body at the actual first-attempt input/padding.
The accepted pointwise factorization in arithmetic_call_prefix68 identifies
its prefix with the original call. -/
def publicationBody68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool) : Result6 :=
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  let d := attemptData7 (backbone21 s).data 0 []
  let fixed := fixedPublication68 s0 enabled (publicationCoins68 changed)
  (eval H (honestCode6 (fun _ : Unit => d) () fixed.publicInput fixed.history
    fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4 fixed.arith5)).2

/-- OPEN native attachment obligation, not an assertion, adopted row, or
construction premise. Prove it under the original guard/availability input
conditions. The accepted scanPairs_wide_success68 discharges the scanner
once its actual first three squeeze slots are attached. -/
def NativeScannerRemaining68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool) : Prop :=
  ∀ changed, ∃ op qr positions selected,
    (publicationBody68 s0 enabled changed).opening = some op ∧
    op.queries = some qr ∧ qr.outcome = .accepted positions selected

#check publicationBody68
#check NativeScannerRemaining68
#check PublicationSanityRemaining68
#check publication_arithmetic_success68
#check publication_late_value68
#check scanPairs_wide_success68
end PTOP.AspisPrivacyCertificate62
