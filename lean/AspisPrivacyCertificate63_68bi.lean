import AspisPrivacyCertificate63_68bg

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

/-- Recover opening material from the actual arithmetic success and accepted
prefix. All three ADDED local antecedents are discharged at the fixture. -/
theorem arithmetic_opening_material68 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (ready : Ready) (sem : Semantic.Success)
    (accepted_added : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (semantic_added : (semanticRun26 H s d ready).2.outcome = .success sem)
    (success_added : (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.cut = .success) :
    let p := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    ∃ m ctx seed st,
      openingMaterial6 d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum p.2 =
        some (m,ctx,seed,st) := by
  have materials_added := prefix_materials26 H s d ready sem accepted_added semantic_added
  have shape_added : ∃ sc circ,
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.sumcheck = some sc ∧
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.circle = some circ := by
    rw [honestCode4_eval] at success_added ⊢
    simp only [afterPrefix4,materials_added.1] at success_added ⊢
    exact suffix_success_shape10 _ _ _ _ _ _ success_added
  obtain ⟨sc,circ,sum_added,circle_added⟩ := shape_added
  have entropy_added : ∃ sec, getSecrets d.coins d.available = .ok sec := by
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted ready at accepted_added
    rw [preludeCode_eval] at accepted_added
    cases hs : getSecrets d.coins d.available with
    | ok sec => exact ⟨sec,rfl⟩
    | error why => simp [prelude,hs,finiteResult,finiteOutcome] at accepted_added
  obtain ⟨sec,secrets_added⟩ := entropy_added
  dsimp only
  simp only [openingMaterial6,success_added,sum_added,circle_added,materials_added.2,secrets_added]
  exact ⟨_,_,_,_,rfl⟩

#print axioms arithmetic_opening_material68
end PTOP.AspisPrivacyCertificate62
