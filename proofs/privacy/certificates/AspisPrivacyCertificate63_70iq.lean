import AspisPrivacyCertificate63_70ip

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] PModel.offset

theorem opening_some_cut70 (d : AttemptData) (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (q : Result4) (m : Material5) (ctx : Context) (seed state : State)
    (opened_added : openingMaterial6 d x rs helper pad enc mask q = some (m,ctx,seed,state)) : q.cut = .success := by
  cases hc : q.cut <;> simp only [openingMaterial6,hc] at opened_added
  all_goals first | rfl | contradiction

/-- Complete original body scalar summary; source shape and suffix counts
are derived here. No length supplier is assumed. -/
theorem original_body_count70 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (H : Hash) (pad : Semantic.Padding) :
    let b := backbone21 s
    let p := (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2
    let r := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    r.1.length = (eval H (preludeProgram14m d s.publicInput)).1.length + prefixExtra70 p +
      arithmeticCount70 r.2.priorResult.cut + openingCount70 r.2.opening ∧
    (materialOfPrefix10 d s.publicInput p = none → r.2.priorResult.cut = .prefix) ∧
    (∀ n, r.2.priorResult.cut = .sumcheck (.extraMask n) → n = 9) ∧
    (r.2.opening ≠ none → r.2.priorResult.cut = .success) := by
  let b := backbone21 s
  let p := (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2
  let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum)
  let q := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4)
  have ar := recovered_arithmetic_count70 s.arith4 d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum
  change q.1.length = p3.1.length + arithmeticCount70 q.2.cut ∧
    (materialOfPrefix10 d s.publicInput p = none → q.2.cut = .prefix) ∧
    (∀ n, q.2.cut = .sumcheck (.extraMask n) → n = 9) at ar
  have pl := prefix_execution_length70 d s.publicInput H s.helper pad b.encodeC2 b.maskSum
  dsimp only at pl
  rw [prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum] at pl
  change p3.1.length = (eval H (preludeProgram14m d s.publicInput)).1.length + prefixExtra70 p at pl
  dsimp only
  rw [honestCode6_closed]
  let t := closedAfter6 b.arith5 d s.publicInput H s.helper pad b.encodeC2 b.maskSum q
  change (q.1 ++ t.1).length = (eval H (preludeProgram14m d s.publicInput)).1.length + prefixExtra70 p +
      arithmeticCount70 t.2.priorResult.cut + openingCount70 t.2.opening ∧
    (materialOfPrefix10 d s.publicInput p = none → t.2.priorResult.cut = .prefix) ∧
    (∀ n, t.2.priorResult.cut = .sumcheck (.extraMask n) → n = 9) ∧
    (t.2.opening ≠ none → t.2.priorResult.cut = .success)
  cases om : openingMaterial6 d s.publicInput q.1 s.helper pad b.encodeC2 b.maskSum q.2 with
  | none =>
    simp only [t,closedAfter6,om,List.length_append,List.length_nil,openingCount70,Nat.add_zero]
    exact ⟨ar.1.trans (by rw [pl]),ar.2.1,ar.2.2,by intro h; exact False.elim (h rfl)⟩
  | some tuple =>
    rcases tuple with ⟨m,ctx,seed,state⟩
    have cut := opening_some_cut70 d s.publicInput q.1 s.helper pad b.encodeC2 b.maskSum q.2 m ctx seed state om
    have ol := opening_exit_length70 b.arith5 m s.publicInput H d.variant state (nonceId d.coins.1) ctx seed
    dsimp only at ol
    simp only [t,closedAfter6,om,List.length_append]
    refine ⟨?_,ar.2.1,ar.2.2,fun _ => cut⟩
    change q.1.length + _ = _
    rw [ar.1,pl]
    exact congrArg (fun n => (eval H (preludeProgram14m d s.publicInput)).1.length + prefixExtra70 p + arithmeticCount70 q.2.cut + n) ol

#print axioms opening_some_cut70
#print axioms original_body_count70
end PTOP.AspisPrivacyCertificate62
