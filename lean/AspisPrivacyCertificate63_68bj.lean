import AspisPrivacyCertificate63_68bi

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

theorem publication_arithmetic_program68 {C D : Type} (s0 : CallInputs21 C D)
    (enabled changed : Bool) :
    let t := publicationFixture68 s0 enabled
    let s := withCoins50 t (publicationCoins68 changed)
    let H := switchedHash68 t [] changed
    let d := attemptData7 (backbone21 s).data 0 []
    let f := fixedPublication68 s0 enabled (publicationCoins68 changed)
    arithmeticProgram68 H s [] = honestCode4 (fun _ : Unit => d) ()
      f.publicInput f.history f.helper f.padding f.encodeC2 f.maskSum f.arith4 := by
  dsimp only [arithmeticProgram68]
  rw [publication_padding68]
  rfl

/-- The actual six-slice body reaches the opening program, with its original
recovered material, context and state. Only the public guard and initial
entropy availability are ADDED input antecedents. -/
theorem publication_opening_reached68 {C D : Type} (s0 : CallInputs21 C D)
    (enabled changed : Bool) (guard_added : sourcePublicCheck s0.publicInput = true)
    (available_added : (s0.data 0).available 0 = true) :
    let t := publicationFixture68 s0 enabled
    let s := withCoins50 t (publicationCoins68 changed)
    let H := switchedHash68 t [] changed
    let d := attemptData7 (backbone21 s).data 0 []
    let f := fixedPublication68 s0 enabled (publicationCoins68 changed)
    ∃ m ctx seed st,
      (publicationBody68 s0 enabled changed).opening =
        some (eval H (openingCode f.arith5 m f.publicInput d.variant st
          (nonceId d.coins.1) ctx seed)).2 := by
  let t := publicationFixture68 s0 enabled
  let s := withCoins50 t (publicationCoins68 changed)
  let H := switchedHash68 t [] changed
  let d := attemptData7 (backbone21 s).data 0 []
  let f := fixedPublication68 s0 enabled (publicationCoins68 changed)
  obtain ⟨ready,accepted_added⟩ := switched_native_prelude68 s0 enabled changed available_added
  obtain ⟨sem,semantic_added⟩ := publication_semantic68 s0 enabled (publicationCoins68 changed) H d ready
  have success_added := publication_arithmetic_success68 s0 enabled changed guard_added available_added
  dsimp only at success_added
  rw [publication_arithmetic_program68] at success_added
  obtain ⟨m,ctx,seed,st,material_added⟩ := arithmetic_opening_material68 H f d ready sem
    accepted_added semantic_added success_added
  refine ⟨m,ctx,seed,st,?_⟩
  dsimp only [publicationBody68]
  rw [honestCode6_closed]
  change (closedAfter6 f.arith5 d f.publicInput H f.helper f.padding f.encodeC2 f.maskSum
    (eval H (honestCode4 (fun _ : Unit => d) () f.publicInput f.history f.helper f.padding
      f.encodeC2 f.maskSum f.arith4))).2.opening = _
  unfold closedAfter6
  rw [material_added,openingCode_eval]

#print axioms publication_arithmetic_program68
#print axioms publication_opening_reached68
end PTOP.AspisPrivacyCertificate62
