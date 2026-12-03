import CoverSelectedSemantic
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

theorem selected_rounds {C D : Type} (pivot : Fin 10 → Bool)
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
    (later : List Q4) (laterLength : later.length = 13) (next : State)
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
      m.semantic.lambda = lambda ∧ m.semantic.chi = chi ∧
      m.semantic.later = later ∧ m.semantic.state = next := by
  intro d
  obtain ⟨H,ready,sem,hm,hsource,hl,hc,hlater,hstate,hok⟩ := selected_semantic_material pivot g base words layout tower
    s store hpre guard entry u success masks lambda chi helper width later laterLength next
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
  refine ⟨?_,hpath,hcut,halpha,hsource,hl,hc,hlater,hstate⟩
  change prefixMaterial4 d s.publicInput (eval K p).1 s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum = some m
  rw [hkeep]
  exact hm

end ManySpend.Cover
end
#print axioms ManySpend.Cover.selected_rounds
