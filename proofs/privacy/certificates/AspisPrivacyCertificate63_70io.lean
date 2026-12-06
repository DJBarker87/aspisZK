import AspisPrivacyCertificate63_70ii

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] PModel.offset

def prefixExtra70 (p : Prelude.Result × Option Semantic.Run) : Nat :=
  match p.2 with
  | none => 0
  | some run => match run.outcome with
    | .stopped _ => PModel.offset 18 19 + 7
    | .success _ => 2*PModel.offset 18 19 + 46

def arithmeticCount70 : Cut4 → Nat
  | .prefix => 0
  | .sumcheck why => 3*sumCount4 10 0 (some why)
  | _ => 36

def openingCount70 : Option OpeningResult6 → Nat
  | none => 0
  | some o => match o.cut with
    | .variant => 0 | .weightsAllocation => 7 | .evaluationAllocation => 10
    | .queryExhausted => PModel.offset 18 19 + 2*2^18 + 30
    | .success => PModel.offset 18 19 + 2*2^18 + 33

theorem prelude_refusal_tail_zero70 (r : Rejection) (why : Refusal21)
    (refused_added : preludeFailure21 r = .refused why) : refusalTailLength70 why = 0 := by
  cases r <;> cases refused_added <;> rfl

theorem arithmetic_extra_count70 (r : Nat) (round_added : r = 9) :
    arithmeticCount70 (.sumcheck (.extraMask r)) = 30 := by
  rw [round_added]
  rfl

theorem extra_tail_polynomial70 (N : Nat) :
    (2*N+46)+30+0 = 2*N+76 := by omega

theorem equal_tail_polynomial70 (N : Nat) :
    (2*N+46)+36+0 = 2*N+82 := by omega

theorem query_tail_polynomial70 (N T : Nat) :
    (2*N+46)+36+(N+2*T+30) = 3*N+2*T+112 := by omega

theorem post_tail_polynomial70 (N T : Nat) :
    (2*N+46)+36+(N+2*T+33) = 3*N+2*T+115 := by omega

/-- Pure exit classification. ADDED premises are local source-shape facts,
not class counts or assumptions about either endpoint's read length. -/
theorem refusal_scalar70 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State))
    (p : Prelude.Result × Option Semantic.Run) (q : Result4) (op : Option OpeningResult6)
    (why : Refusal21)
    (prefix_added : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p)
    (shape_added : (∃ r, p.1.outcome = .Rejected r ∧ p.2 = none) ∨
      (∃ ready run, p.1.outcome = .Accepted ready ∧ p.2 = some run ∧
        ∀ r, run.outcome ≠ .stopped (.prelude r)))
    (absent_added : materialOfPrefix10 d s.publicInput p = none → q.cut = .prefix)
    (extra_added : ∀ r, q.cut = .sumcheck (.extraMask r) → r = 9)
    (opening_added : op ≠ none → q.cut = .success)
    (refused_added : (finishAttempt21 s d pad rs ⟨q,op⟩).outcome = .refused why) :
    prefixExtra70 p + arithmeticCount70 q.cut + openingCount70 op = refusalTailLength70 why := by
  simp only [finishAttempt21,prefix_added] at refused_added
  rcases shape_added with ⟨r,pr,pnone⟩ | ⟨ready,run,pr,psome,noPrelude⟩
  · have qc : q.cut = .prefix := by
      apply absent_added
      unfold materialOfPrefix10
      rw [pr,pnone]
    have onone : op = none := by by_contra h; have := opening_added h; rw [qc] at this; cases this
    have tag : preludeFailure21 r = .refused why := by
      simpa only [pr,pnone] using refused_added
    have tail := prelude_refusal_tail_zero70 r why tag
    simp only [prefixExtra70,pnone,qc,arithmeticCount70,onone,openingCount70,tail]
  · simp only [pr,psome] at refused_added
    cases hr : run.outcome with
    | stopped stop =>
      have qc := absent_added (by simp only [materialOfPrefix10,pr,psome,hr])
      have onone : op = none := by by_contra h; have := opening_added h; rw [qc] at this; cases this
      simp only [hr] at refused_added
      cases stop with
      | prelude r => exact False.elim (noPrelude r hr)
      | helper e =>
        cases e <;> simp only [semanticFailure21,AttemptOutcome21.refused.injEq] at refused_added
        · subst why
          simp only [prefixExtra70,psome,hr,qc,arithmeticCount70,onone,openingCount70]
          change (PModel.offset 18 19 + 7) + 0 + 0 = PModel.offset 18 19 + 7
          rfl
        · cases refused_added
      | padding => cases refused_added
      | helperLength => cases refused_added
      | helperSum => cases refused_added
    | success sem =>
      have prefixValue : prefixExtra70 p = 2*PModel.offset 18 19 + 46 := by
        simp only [prefixExtra70,psome,hr]
      rw [prefixValue]
      simp only [hr] at refused_added
      cases qc : q.cut with
      | «prefix» => simp only [qc] at refused_added; cases refused_added
      | sumcheck cut =>
        simp only [qc] at refused_added
        cases cut with
        | boundary r => cases refused_added
        | terminal => cases refused_added
        | extraMask r =>

          have r9 := extra_added r qc

          have cnt := arithmetic_extra_count70 r r9

          have onone : op = none := by by_contra h; have := opening_added h; rw [qc] at this; cases this

          simp only [AttemptOutcome21.refused.injEq] at refused_added

          subst why

          rw [cnt,onone]
          exact extra_tail_polynomial70 (PModel.offset 18 19)
      | equalCirclePoints =>
        simp only [qc] at refused_added
        have onone : op = none := by by_contra h; have := opening_added h; rw [qc] at this; cases this
        simp only [AttemptOutcome21.refused.injEq] at refused_added
        subst why
        rw [onone]
        exact equal_tail_polynomial70 (PModel.offset 18 19)
      | success =>
        simp only [qc] at refused_added
        cases ho : op with
        | none => simp only [ho] at refused_added; cases refused_added
        | some o =>
          simp only [ho] at refused_added
          cases oc : o.cut <;> simp only [oc] at refused_added
          all_goals try (solve | cases refused_added)
          · simp only [AttemptOutcome21.refused.injEq] at refused_added
            subst why
            have ocnt : openingCount70 (some o) = PModel.offset 18 19 + 2*2^18 + 30 := by
              simp only [openingCount70,oc]
            rw [ocnt]
            exact query_tail_polynomial70 (PModel.offset 18 19) (2^18)
          · cases hs : q.sumcheck <;> simp only [hs] at refused_added
            · cases refused_added
            · cases hc : q.circle <;> simp only [hc] at refused_added
              · cases refused_added
              · split at refused_added
                · cases refused_added
                · unfold postQuery21 at refused_added
                  split_ifs at refused_added <;> try (solve | cases refused_added)
                  all_goals simp only [AttemptOutcome21.refused.injEq] at refused_added
                  all_goals subst why
                  all_goals have ocnt : openingCount70 (some o) = PModel.offset 18 19 + 2*2^18 + 33 := by simp only [openingCount70,oc]
                  all_goals rw [ocnt]
                  all_goals exact post_tail_polynomial70 (PModel.offset 18 19) (2^18)

#print axioms refusal_scalar70
end PTOP.AspisPrivacyCertificate62
