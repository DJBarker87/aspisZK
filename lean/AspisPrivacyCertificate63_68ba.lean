import AspisPrivacyCertificate63_68ao

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

def fixedPublication68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool)
    (coins : PC50) : CallInputs7 Unit Unit :=
  {backbone21 (withCoins50 (publicationFixture68 s0 enabled) coins) with padding := zeroPadding68}

theorem publication_padding68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool) (coins : PC50)
    (H : Hash) (d : AttemptData) :
    let s := withCoins50 (publicationFixture68 s0 enabled) coins
    paddingAt14m H (backbone21 s) (padding21 s) d = zeroPadding68 := by
  simp only [paddingAt14m,selectPadding14m]
  split <;> rfl

theorem publication_fixed_input68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool) (coins : PC50)
    (H : Hash) (d : AttemptData) :
    let s := withCoins50 (publicationFixture68 s0 enabled) coins
    {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d} =
      fixedPublication68 s0 enabled coins := by
  dsimp only
  rw [publication_padding68]
  rfl

theorem publication_semantic68 {C D : Type} (s0 : CallInputs21 C D) (enabled : Bool) (coins : PC50)
    (H : Hash) (d : AttemptData) (ready : Ready) :
    ∃ sem, (semanticRun26 H (fixedPublication68 s0 enabled coins) d ready).2.outcome = .success sem := by
  unfold semanticRun26
  exact zero_semantic_success68 _ _ _ _ _ _ _ _ _ _

#print axioms publication_padding68
#print axioms publication_fixed_input68
#print axioms publication_semantic68
end PTOP.AspisPrivacyCertificate62
