import V1PassingSuffix
import V1EnteredArithmetic
import V1PrefixPreservation
import AspisPrivacyCertificate63_68ai

noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close
open PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] circleMap4 qpow4

/-- Prescribe the final received circle state while preserving the earlier
execution and the distinct fallback circles. No public tape is conditioned. -/
theorem circle_state_extension {O Z : Type} (a : Arith4 Z) (z : Z)
    (x : AspisRR.Public) (c : Cursor4) (next : State) (H : Hash) (p : Program Bytes State O)
    (fresh : BeforeSemanticRow 25 (eval H p).1)
    (room : 2*((eval H p).1.length+6) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (circleCode a z x c)).2.equalPoints = false ∧
      (eval K (circleCode a z x c)).2.state = next := by
  let payload0 := (a.encodeClaims (a.claimsRecord z c.alpha)).1
  let row0 := rowCode4 x c.state 25 4 payload0
  obtain ⟨K,hp,hq,hs⟩ := extend_row_preserving H p x c.state 0 25 4 payload0 Semantic.zero
    (fresh 25 (by omega) (by omega) c.state 4 payload0
      (by exact (a.encodeClaims _).2)) (by omega)
  let u := (eval K row0).2
  have hu : circleSample4 false u.squeezed = circleMap4 (fallbackParameter4 false) :=
    circle_of_zero_sample _ false hq
  let payload1 := (a.encodeEndpoint (a.endpointRecord z (circleSample4 false u.squeezed))).1
  let prior := bind p (fun _ => row0)
  have hf : BeforeSemanticRow 26 (eval K prior).1 :=
    row_extension_fresh K p x c.state 25 4 payload0 (by rw [hp]; exact fresh) (by omega)
  have plen : (eval K prior).1.length = (eval H p).1.length+3 := by
    rw [eval_bind,hp,List.length_append,row_eval_length]
  obtain ⟨L,hprior,hv,hnext⟩ := extend_row_preserving K prior x u.advanced next 26 5 payload1 Semantic.zero
    (hf 26 (by omega) (by omega) u.advanced 5 payload1
      (by exact (a.encodeEndpoint _).2)) (by rw [plen]; omega)
  have htrace := congrArg Prod.fst hprior
  have hleft : eval L p = eval K p := contained_eval_preserved K L p prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hrow : eval L row0 = eval K row0 := contained_eval_preserved K L row0 prior
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨L,hleft.trans hp,?_⟩
  have hv' := circle_of_zero_sample (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed true hv
  constructor
  · simp only [circleCode,eval_bind]
    change decide (circleSample4 false (eval L row0).2.squeezed =
      circleSample4 true (eval L (rowCode4 x (eval L row0).2.advanced 26 5
        (a.encodeEndpoint (a.endpointRecord z (circleSample4 false (eval L row0).2.squeezed))).1)).2.squeezed) = false
    rw [hrow]
    change decide (circleSample4 false u.squeezed =
      circleSample4 true (eval L (rowCode4 x u.advanced 26 5 payload1)).2.squeezed) = false
    rw [hu,hv']
    exact decide_eq_false fallback_circles_distinct68
  · simp only [circleCode,eval_bind,eval]
    change (eval L (rowCode4 x (eval L row0).2.advanced 26 5
      (a.encodeEndpoint (a.endpointRecord z
        (circleSample4 false (eval L row0).2.squeezed))).1)).2.advanced = next
    rw [hrow]
    exact hnext


/-- The prescribed final state survives the complete successful suffix. -/
theorem suffix_state_extension {O Z : Type} (a : Arith4 Z) (z : Z)
    (sem : Semantic.Success) (x : AspisRR.Public) (next : State)
    (H : Hash) (p : Program Bytes State O) (o : SumResult4)
    (path : SumPath4 a z sem x H 10 0 (initialCursor4 a z sem) o) (cut : o.cut = none)
    (fresh : BeforeSemanticRow 15 (eval H p).1)
    (room : 2*((eval H p).1.length+36) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      eval K (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) =
        eval H (sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)) ∧
      ∀ prior, (eval K (suffixCode4 a z sem x prior)).2.cut = .success ∧
        ∃ circ, (eval K (suffixCode4 a z sem x prior)).2.circle = some circ ∧
          circ.state = next := by
  let sum := sumcheckCode a z sem x 10 0 (initialCursor4 a z sem)
  let before := bind p (fun _ => sum)
  have he := sumcheckCode_path a z sem x H 10 0 _ o path
  have length : (eval H sum).1.length ≤ 30 := by
    rw [he,rows_length4]
    have hc := (sumcheck_count4 a z sem x H 10 0 _ o path).2.1
    omega
  have hf : BeforeSemanticRow 25 (eval H before).1 := by
    rw [eval_bind]
    exact beforeSemanticRow_append (beforeSemanticRow_mono fresh (by omega))
      (sumcheck_before_circles a z sem x H _)
  obtain ⟨K,hbefore,hcircle,hstate⟩ := circle_state_extension a z x o.cursor next H before hf
    (by rw [eval_bind,List.length_append]
        change 2*((eval H p).1.length+(eval H sum).1.length+6) < 2^128
        omega)
  have htrace := congrArg Prod.fst hbefore
  have hp : eval K p = eval H p := contained_eval_preserved H K p before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
  have hsum : eval K sum = eval H sum := contained_eval_preserved H K sum before
    (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
  refine ⟨K,hp,hsum,?_⟩
  intro prior
  dsimp only [sum] at hsum
  refine ⟨?_,(eval K (circleCode a z x o.cursor)).2,?_,hstate⟩
  · simp only [suffixCode4,eval_bind,hsum,he,cut,eval,finishCircle4,
      hcircle,Bool.false_eq_true,ite_false]
  · simp only [suffixCode4,eval_bind,hsum,he,cut,eval,finishCircle4]

open PTOP.ComposeInstance44P PTOP.ComposeObligations26P PTOP.ComposeCheckZero
open PVSim.PreludeJoin

/-- Actual entered arithmetic can finish at any received state while keeping
all source checks successful. These intermediate helper/clear premises have
existing installed discharges. -/
theorem entered_arithmetic_state {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (entry : EntersMaterial44 s store) (helper : HelperReachable s)
    (boundaries : ClearBoundaries s) (terminal : ClearTerminal s)
    (width : ∀ r hs i, ((backbone21 s).encodeC2 r hs i).length = 128)
    (alpha : List Q4) (length : alpha.length = 10) (pass : s.arith4.extraMaskOk alpha = true)
    (next : State) :
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ H : Hash,
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      let run := (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2
      run.cut = .success ∧ ∃ circ, run.circle = some circ ∧ circ.state = next := by
  intro d
  obtain ⟨H,m,o,hm,hpath,hcut,halpha⟩ := entered_passing_sumcheck s store guard entry helper
    boundaries terminal width alpha length pass
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  let z := fixed.arith4.columns (restrictMaterial4 m)
  let p := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper fixed.padding fixed.encodeC2 fixed.maskSum
  obtain ⟨K,hkeep,_,hsuffix⟩ := suffix_state_extension fixed.arith4 z m.semantic s.publicInput next H p o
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
    fixed.encodeC2 fixed.maskSum (eval K p))).2.cut = .success ∧ _
  rw [hkeep,afterPrefix4,hm]
  exact hsuffix _

end ManySpend.Cover
end
#print axioms ManySpend.Cover.circle_state_extension
#print axioms ManySpend.Cover.suffix_state_extension
#print axioms ManySpend.Cover.entered_arithmetic_state
