import V1EnteredPrefix
import SatEpsHelper

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- The selected padding is recovered from the SAME accepted prelude. -/
theorem accepted_padding {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (d : AttemptData) (ready : Ready)
    (ha : (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready) :
    paddingAt14m H (backbone21 s) (padding21 s) d = s.padding (restrictReady21 ready) := by
  change selectPadding14m s.fallbackPadding (padding21 s)
    (eval H (preludeProgram14m d s.publicInput)).2 = _
  simp only [selectPadding14m,ha,padding21]
  rfl

/-- Entry supplies recovered material at BOTH arithmetic boundaries, with
the helper-success fact needed by the original clear-material cube premise.
No material existence, distinct-address, or suffix-success premise is added. -/
theorem entered_material {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (helper : HelperReachable s) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Ready) (sem : Semantic.Success),
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
      (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      prefixMaterial4 d s.publicInput
        (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
          s.helper fixed.padding fixed.encodeC2 fixed.maskSum)).1
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum = some m ∧
      prefixMaterial4 d s.publicInput
        (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
          s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).1
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum = some m ∧
      ∃ raw, s.helper m.semantic.lambda m.semantic.chi = .ok raw := by
  intro d
  obtain ⟨H,ready,ha,hs⟩ := entered_consistent_prefix s store guard entry helper
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  have hp := accepted_padding H s d ready ha
  obtain ⟨sem,hsem⟩ := hs ((preludeRun26 H fixed d).2.trace.map EEvent.read ++
    (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2.events.map
      (fun e => .structured (relocate (preludeRun26 H fixed d).2.trace.length e)))
  have hsem' : (semanticRun26 H fixed d ready).2.outcome = .success sem := by
    dsimp only [semanticRun26,fixed]
    rw [hp]
    simpa only [fixed,preludeRun26,backbone21,preludeProgram14m,d] using hsem
  have ha' : (preludeRun26 H fixed d).2.outcome = .Accepted ready := ha
  obtain ⟨hm3,hm4⟩ := prefix_materials26 H fixed d ready sem ha' hsem'
  refine ⟨H,ready,sem,ha',hsem',hm3,hm4,?_⟩
  exact prefixMaterial4_helper_ok _ _ _ _ _ _ _ _ hm3

#print axioms accepted_padding
#print axioms entered_material
end V1Close
