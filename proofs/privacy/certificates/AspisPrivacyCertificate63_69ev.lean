import AspisPrivacyCertificate63_69er

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- Native result projection isolated from all retry recursion. -/
theorem labelled_attempt_result69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (st : Store) :
    (eval (nativeLabelHash36s H) (attempt33 s k st)).2 =
      (eval H (attemptCode21 s k st)).2 :=
  (congrArg Prod.snd (labelled_attempt_native36s H s k st)).symm

#print axioms labelled_attempt_result69
end PTOP.AspisPrivacyCertificate62
