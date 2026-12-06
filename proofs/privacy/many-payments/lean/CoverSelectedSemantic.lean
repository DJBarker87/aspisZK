import CoverSemanticProgram
import CoverStatementEarlyMasks

/-! Preserve the selected field-mask pair while prescribing the helper pair,
all13 later values, and the final state in ONE actual byte-oracle execution. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeWidths35P PTOP.ComposeCheckZero
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeObligations26P
open PTOP.ComposeInstance44P PTOP.LinkModelPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] preludeCode treeCode semanticCode

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

theorem selected_semantic {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store)
    (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (later : List Q4) (laterLength : later.length = 13) (next : State) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Prelude.Ready),
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Accepted ready ∧
      readySources23 pivot g base layout words tower (restrictReady21 ready) = some masks ∧
      ∀ prior, ∃ sem,
        (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
          (eval H (preludeProgram14m d s.publicInput)).2.store ready
          (lastState3 (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2)
          prior s.helper (Semantic.applyPadding (s.padding (restrictReady21 ready)))
          (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success sem ∧
        sem.lambda = lambda ∧ sem.chi = chi ∧ sem.later = later ∧ sem.state = next := by
  intro d
  obtain ⟨H,ready,ha,hm⟩ := selected_masks_prelude pivot g base words layout tower s store hpre entry u success masks
  obtain ⟨raw,hs,hh,hpad,hlen,hsum⟩ := helper (restrictReady21 ready)
  obtain ⟨K,hkeep,_,hsem⟩ := semantic_program d s.publicInput guard H ready ha s.helper
    (Semantic.applyPadding (s.padding (restrictReady21 ready))) (backbone21 s).encodeC2
    (backbone21 s).maskSum lambda chi raw hs hh hpad hlen hsum width later laterLength next
  exact ⟨K,ready,by rw [hkeep]; exact ha,hm,hsem⟩

theorem selected_semantic_material {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (later : List Q4) (laterLength : later.length = 13) (next : State) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (ready : Ready) (sem : Semantic.Success),
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
      prefixMaterial4 d s.publicInput
        (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
          s.helper fixed.padding fixed.encodeC2 fixed.maskSum)).1
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum = some m ∧
      readySources23 pivot g base layout words tower (restrictReady21 m.ready) = some masks ∧
      m.semantic.lambda = lambda ∧ m.semantic.chi = chi ∧
      m.semantic.later = later ∧ m.semantic.state = next ∧
      ∃ raw, s.helper m.semantic.lambda m.semantic.chi = .ok raw := by
  intro d
  obtain ⟨H,ready,ha,hm,hs⟩ := selected_semantic pivot g base words layout tower s store
    hpre guard entry u success masks lambda chi helper width later laterLength next
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  have hp := accepted_padding H s d ready ha
  obtain ⟨sem,hsem,hl,hc,hlater,hstate⟩ := hs ((preludeRun26 H fixed d).2.trace.map EEvent.read ++
    (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2.events.map
      (fun e => .structured (relocate (preludeRun26 H fixed d).2.trace.length e)))
  have hsem' : (semanticRun26 H fixed d ready).2.outcome = .success sem := by
    dsimp only [semanticRun26,fixed]
    rw [hp]
    simpa only [fixed,preludeRun26,backbone21,preludeProgram14m,d] using hsem
  obtain ⟨hm3,_⟩ := prefix_materials26 H fixed d ready sem ha hsem'
  refine ⟨H,ready,sem,hm3,?_,hl,hc,hlater,hstate,?_⟩
  · change readySources23 pivot g base layout words tower (restrictReady21 (restrictReady ready)) = some masks
    rw [restrictReady21_twice]
    exact hm
  · exact prefixMaterial4_helper_ok _ _ _ _ _ _ _ _ hm3

end ManySpend.Cover
end
#print axioms ManySpend.Cover.selected_semantic
#print axioms ManySpend.Cover.selected_semantic_material
