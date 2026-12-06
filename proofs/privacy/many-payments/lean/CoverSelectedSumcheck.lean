import CoverMaskPayload
import V1EnteredSumcheck

/-! Retain chosen field masks and helper outputs through one actual successful
prefix and a prescribed passing sumcheck. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.LinkModelPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- Recovered material retains the selected source pair and the prescribed
helper values. No suffix/publication success is assumed. -/
theorem selected_material {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi) :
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
      ∃ raw, s.helper m.semantic.lambda m.semantic.chi = .ok raw := by
  intro d
  obtain ⟨H,ready,ha,hm,hs⟩ := selected_masks_prefix pivot g base words layout tower s store
    hpre guard entry u success masks lambda chi helper
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  have hp := accepted_padding H s d ready ha
  obtain ⟨sem,hsem,hl,hc⟩ := hs ((preludeRun26 H fixed d).2.trace.map EEvent.read ++
    (eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)).2.events.map
      (fun e => .structured (relocate (preludeRun26 H fixed d).2.trace.length e)))
  have hsem' : (semanticRun26 H fixed d ready).2.outcome = .success sem := by
    dsimp only [semanticRun26,fixed]
    rw [hp]
    simpa only [fixed,preludeRun26,backbone21,preludeProgram14m,d] using hsem
  obtain ⟨hm3,_⟩ := prefix_materials26 H fixed d ready sem ha hsem'
  refine ⟨H,ready,sem,hm3,?_,hl,hc,?_⟩
  · change readySources23 pivot g base layout words tower (restrictReady21 (restrictReady ready)) = some masks
    rw [restrictReady21_twice]
    exact hm
  · exact prefixMaterial4_helper_ok _ _ _ _ _ _ _ _ hm3

/-- A successful sumcheck at chosen alpha preserves those same masks and
helper values. All oracle programming is consistent with the retained prefix. -/
theorem selected_passing_sumcheck {C D : Type} (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : LinkModel.TowerBasis base) (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (u : ReceivedTape18 42690 8192)
    (success : publicJoint pivot g base words layout tower u ≠ none)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (lambda chi : Q4) (helper : FixedHelperReachable s lambda chi)
    (boundaries : ClearBoundaries s) (terminal : ClearTerminal s)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (alpha : List Q4) (length : alpha.length = 10) (pass : s.arith4.extraMaskOk alpha = true) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ (H : Hash) (m : Material4) (o : SumResult4),
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      prefixMaterial4 d s.publicInput
        (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
          s.helper fixed.padding fixed.encodeC2 fixed.maskSum)).1
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum = some m ∧
      SumPath4 fixed.arith4 (fixed.arith4.columns (restrictMaterial4 m)) m.semantic s.publicInput H
        10 0 (initialCursor4 fixed.arith4 (fixed.arith4.columns (restrictMaterial4 m)) m.semantic) o ∧
      o.cut = none ∧ o.cursor.alpha = alpha ∧
      readySources23 pivot g base layout words tower (restrictReady21 m.ready) = some masks ∧
      m.semantic.lambda = lambda ∧ m.semantic.chi = chi := by
  intro d
  obtain ⟨H,ready,sem,hm,hsource,hl,hc,hok⟩ := selected_material pivot g base words layout tower
    s store hpre guard entry u success masks lambda chi helper
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
  let z := fixed.arith4.columns (restrictMaterial4 m)
  let p := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixed.padding fixed.encodeC2 fixed.maskSum
  obtain ⟨K,o,hkeep,hpath,hcut,halpha⟩ := consistent_passing_sumcheck s.arith4 z m.semantic
    s.publicInput H p
    (fun qs hlen => boundaries m qs hok hlen)
    (fun qs hlen => terminal m qs hok hlen) alpha length pass
    (honest_prefix_before_arithmetic d s.publicInput s.history H guard s.helper fixed.padding
      fixed.encodeC2 fixed.maskSum width)
    (by have h := prefix_room d s.publicInput s.history s.helper fixed.padding
          fixed.encodeC2 fixed.maskSum H
        change 2*((eval H p).1.length+36) < 2^128 at h
        omega)
  have hprelude := prefix_keeps_prelude d s.publicInput s.history s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum H K hkeep
  have hpad : paddingAt14m K (backbone21 s) (padding21 s) d = fixed.padding := by
    change selectPadding14m s.fallbackPadding (padding21 s)
      (eval K (preludeProgram14m d s.publicInput)).2 =
      selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m d s.publicInput)).2
    rw [hprelude]
  refine ⟨K,m,o,?_⟩
  dsimp only
  rw [hpad]
  refine ⟨?_,hpath,hcut,halpha,hsource,hl,hc⟩
  change prefixMaterial4 d s.publicInput (eval K p).1 s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum = some m
  rw [hkeep]
  exact hm

end ManySpend.Cover
end
#print axioms ManySpend.Cover.selected_material
#print axioms ManySpend.Cover.selected_passing_sumcheck
