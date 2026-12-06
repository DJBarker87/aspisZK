import AspisPrivacyCertificate63_68bb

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

theorem switched_native_prelude68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let s := withCoins50 t (publicationCoins68 changed)
    let H := switchedHash68 t [] changed
    let d := attemptData7 (backbone21 s).data 0 []
    ∃ ready, (preludeRun26 H (fixedPublication68 s0 enabled (publicationCoins68 changed)) d).2.outcome = .Accepted ready := by
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  obtain ⟨ready,accepted_added⟩ := switched_prelude68 s0 enabled changed available_added
  refine ⟨finiteReady ready,?_⟩
  simp only [preludeRun26,preludeCode_eval]
  change finiteOutcome (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins H
    (eraseEncoder (s.data 0).encoder) (s.data 0).available []).outcome = .Accepted (finiteReady ready)
  rw [accepted_added]
  rfl

/-- The actual first arithmetic execution succeeds at both root choices.
Only the original public guard and first entropy availability are ADDED
input antecedents; material, semantic and circle success are discharged. -/
theorem publication_arithmetic_success68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let s := withCoins50 t (publicationCoins68 changed)
    let H := switchedHash68 t [] changed
    (eval H (arithmeticProgram68 H s [])).2.cut = .success := by
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  let fixed := fixedPublication68 s0 enabled (publicationCoins68 changed)
  let d := attemptData7 (backbone21 s).data 0 []
  obtain ⟨ready,accepted_added⟩ := switched_native_prelude68 s0 enabled changed available_added
  have cases_added := publication_arithmetic_cases68 s0 enabled (publicationCoins68 changed) H d ready accepted_added
  have program_added : arithmeticProgram68 H s [] = honestCode4 (fun _ : Unit => d) ()
      fixed.publicInput fixed.history fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4 := by
    dsimp only [arithmeticProgram68]
    have pad_added := publication_padding68 s0 enabled (publicationCoins68 changed) H d
    change paddingAt14m H (backbone21 s) (padding21 s) d = zeroPadding68 at pad_added
    rw [pad_added]
    rfl
  change (eval H (honestCode4 (fun _ : Unit => d) () fixed.publicInput fixed.history
      fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2.cut = .equalCirclePoints ∨
    (eval H (honestCode4 (fun _ : Unit => d) () fixed.publicInput fixed.history
      fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2.cut = .success at cases_added
  rw [← program_added] at cases_added
  rcases cases_added with equal_added | success_added
  · exact False.elim (switched_arithmetic_not_equal68 t [] changed
      (publicationFixture_precheck68 s0 enabled guard_added) equal_added)
  · exact success_added

#print axioms switched_native_prelude68
#print axioms publication_arithmetic_success68
end PTOP.AspisPrivacyCertificate62
