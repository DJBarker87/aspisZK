import V1PrefixPreservation

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Compose the entered prefix and a prescribed passing sumcheck under ONE
Hash. Padding is reselected by that Hash, not retained as an extra input.
The intermediate helper and clear hypotheses have installed discharges. -/
theorem entered_passing_sumcheck {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (helper : HelperReachable s)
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
      o.cut = none ∧ o.cursor.alpha = alpha := by
  intro d
  obtain ⟨H,ready,sem,ha,hs,hm,_,hok⟩ := entered_material s store guard entry helper
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  let m := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
  let z := fixed.arith4.columns (restrictMaterial4 m)
  let p := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixed.padding fixed.encodeC2 fixed.maskSum
  obtain ⟨K,o,hkeep,hpath,hcut,halpha⟩ := consistent_passing_sumcheck s.arith4 z m.semantic
    s.publicInput H p
    (fun qs hl => boundaries m qs hok hl)
    (fun qs hl => terminal m qs hok hl) alpha length pass
    (honest_prefix_before_arithmetic d s.publicInput s.history H guard s.helper fixed.padding
      fixed.encodeC2 fixed.maskSum width)
    (by have h := prefix_room d s.publicInput s.history s.helper fixed.padding
          fixed.encodeC2 fixed.maskSum H
        change 2*((eval H p).1.length+36) < 2^128 at h
        omega)
  have hpre := prefix_keeps_prelude d s.publicInput s.history s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum H K hkeep
  have hpad : paddingAt14m K (backbone21 s) (padding21 s) d = fixed.padding := by
    change selectPadding14m s.fallbackPadding (padding21 s)
      (eval K (preludeProgram14m d s.publicInput)).2 =
      selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m d s.publicInput)).2
    rw [hpre]
  refine ⟨K,m,o,?_⟩
  dsimp only
  rw [hpad]
  refine ⟨?_,hpath,hcut,halpha⟩
  change prefixMaterial4 d s.publicInput (eval K p).1 s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum = some m
  rw [hkeep]
  exact hm

#print axioms entered_passing_sumcheck
end V1Close
