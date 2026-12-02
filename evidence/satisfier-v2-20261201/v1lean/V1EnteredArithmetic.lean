import V1EnteredSumcheck
import V1PassingSuffix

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

/-- A passing public early-guard input suffices to reach the actual opening
boundary. This is an execution existence result, not a success-probability
claim. All helper and arithmetic premises have installed discharges. -/
theorem entered_arithmetic_success {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (helper : HelperReachable s)
    (boundaries : ClearBoundaries s) (terminal : ClearTerminal s)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (alpha : List Q4) (length : alpha.length = 10) (pass : s.arith4.extraMaskOk alpha = true) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ H : Hash,
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2.cut = .success := by
  intro d
  obtain ⟨H,m,o,hm,hpath,hcut,halpha⟩ := entered_passing_sumcheck s store guard entry helper
    boundaries terminal width alpha length pass
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  let z := fixed.arith4.columns (restrictMaterial4 m)
  let p := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixed.padding fixed.encodeC2 fixed.maskSum
  obtain ⟨K,hkeep,_,hsuffix⟩ := passing_suffix_extension fixed.arith4 z m.semantic s.publicInput H p o
    hpath hcut
    (honest_prefix_before_arithmetic d s.publicInput s.history H guard s.helper fixed.padding
      fixed.encodeC2 fixed.maskSum width)
    (prefix_room d s.publicInput s.history s.helper fixed.padding fixed.encodeC2 fixed.maskSum H)
  have hpre := prefix_keeps_prelude d s.publicInput s.history s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum H K hkeep
  have hpad : paddingAt14m K (backbone21 s) (padding21 s) d = fixed.padding := by
    change selectPadding14m s.fallbackPadding (padding21 s)
      (eval K (preludeProgram14m d s.publicInput)).2 =
      selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m d s.publicInput)).2
    rw [hpre]
  refine ⟨K,?_⟩
  dsimp only
  rw [hpad,honestCode4_eval]
  change (eval K (afterPrefix4 fixed.arith4 d s.publicInput s.helper fixed.padding
    fixed.encodeC2 fixed.maskSum (eval K p))).2.cut = .success
  rw [hkeep,afterPrefix4,hm]
  exact hsuffix _

#print axioms entered_arithmetic_success
end V1Close
