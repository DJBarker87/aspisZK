import CausalRecovery10
import CausalClosedCall8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- No internal missing-data result on an actual unguarded attempt. All
arithmetic and environmental failures remain possible and retain their tags. -/
theorem actual_no_missingData10 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) :
    let r := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)
    (finishAttempt7 s.pass d s.publicInput s.helper s.padding s.encodeC2 s.maskSum
      r.1 r.2).outcome ≠ .privateCheckFailed .missingData := by
  let x := s.publicInput
  let c3 := honestCode3 (fun _ : Unit => d) () x s.history s.helper s.padding s.encodeC2 s.maskSum
  let c4 := honestCode4 (fun _ : Unit => d) () x s.history s.helper s.padding s.encodeC2 s.maskSum s.arith4
  let c6 := honestCode6 (fun _ : Unit => d) () x s.history s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5
  let p := (eval H (prefixExecution9 d x s.helper s.padding s.encodeC2 s.maskSum)).2
  let r3 := eval H c3
  let r4 := eval H c4
  let r6 := eval H c6
  have sub3 : ∀ av ∈ (eval H (prefixExecution9 d x s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ r3.1 := by
    rw [prefixExecution9_trace d x s.history H s.helper s.padding s.encodeC2 s.maskSum]
    exact fun _ h => h
  have sub4 : ∀ av ∈ (eval H (prefixExecution9 d x s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ r4.1 := by
    intro av hav
    have hm := sub3 av hav
    change av ∈ (eval H c4).1
    simp only [c4,honestCode4,eval_bind,record_eval]
    exact List.mem_append_left _ hm
  have mat3 : prefixMaterial4 d x r3.1 s.helper s.padding s.encodeC2 s.maskSum = materialOfPrefix10 d x p :=
    (prefix_recovery_in_trace10 d x H c3 s.helper s.padding s.encodeC2 s.maskSum sub3).2
  have mat4 : prefixMaterial4 d x r4.1 s.helper s.padding s.encodeC2 s.maskSum = materialOfPrefix10 d x p :=
    (prefix_recovery_in_trace10 d x H c4 s.helper s.padding s.encodeC2 s.maskSum sub4).2
  have rec6 : prefixRun7 d x r6.1 s.helper s.padding s.encodeC2 s.maskSum = p :=
    prefixRun7_identification9 d x s.history H s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5
  have eq4 : r4 =
      (r3.1 ++ (eval H (afterPrefix4 s.arith4 d x s.helper s.padding s.encodeC2 s.maskSum r3)).1,
      (eval H (afterPrefix4 s.arith4 d x s.helper s.padding s.encodeC2 s.maskSum r3)).2) :=
    honestCode4_eval ..
  have eq6 : r6 =
      (r4.1 ++ (closedAfter6 s.arith5 d x H s.helper s.padding s.encodeC2 s.maskSum r4).1,
      (closedAfter6 s.arith5 d x H s.helper s.padding s.encodeC2 s.maskSum r4).2) :=
    honestCode6_closed ..
  change (finishAttempt7 s.pass d x s.helper s.padding s.encodeC2 s.maskSum r6.1 r6.2).outcome ≠ _
  unfold finishAttempt7
  rw [rec6]
  dsimp only
  cases hp : p.1.outcome with
  | Rejected why => cases why <;> simp [hp,preludeFailure7]
  | Accepted ready =>
    have someRun := prefixRun7_accepted_some9 d x r6.1 s.helper s.padding s.encodeC2 s.maskSum ready
      (by rw [rec6]; exact hp)
    rw [rec6] at someRun
    obtain ⟨run,hrun⟩ := someRun
    simp only [hp,hrun]
    cases hs : run.outcome with
    | stopped why =>
      cases why with
      | prelude why => cases why <;> simp [hs,semanticFailure7,preludeFailure7]
      | helper why => cases why <;> simp [hs,semanticFailure7]
      | padding => simp [hs,semanticFailure7]
      | helperLength => simp [hs,semanticFailure7]
      | helperSum => simp [hs,semanticFailure7]
    | success sem =>
      simp only [hs]
      have mm : materialOfPrefix10 d x p = some (restrictMaterial4 ⟨x,d.variant,d.witness,ready,sem⟩) := by
        simp [materialOfPrefix10,hp,hrun,hs]
      rw [mm] at mat3 mat4
      simp only [afterPrefix4,mat3,eval_bind] at eq4
      let m := restrictMaterial4 ⟨x,d.variant,d.witness,ready,sem⟩
      let tail := eval H (suffixCode4 s.arith4 (s.arith4.columns (restrictMaterial4 m)) m.semantic x r3.2)
      have cut4 : r4.2.cut ≠ .prefix := by
        rw [eq4]
        exact suffix_not_prefix10 s.arith4 (s.arith4.columns (restrictMaterial4 m)) m.semantic x H r3.2
      have secrets : ∃ sec, getSecrets d.coins d.available = .ok sec :=
        prefix_accept_secrets10 d x H s.helper s.padding s.encodeC2 s.maskSum ready hp
      obtain ⟨sec,hsec⟩ := secrets
      cases hc : r4.2.cut with
      | «prefix» => exact False.elim (cut4 hc)
      | sumcheck why =>
        have prior : r6.2.priorResult = r4.2 := by
          rw [eq6]
          unfold closedAfter6
          split <;> rfl
        rw [prior,hc]
        cases why <;> simp
      | equalCirclePoints =>
        have prior : r6.2.priorResult = r4.2 := by
          rw [eq6]
          unfold closedAfter6
          split <;> rfl
        simp [prior,hc]
      | success =>
        have shape : ∃ sc circ, r4.2.sumcheck = some sc ∧ r4.2.circle = some circ := by
          rw [eq4] at hc ⊢
          exact suffix_success_shape10 _ _ _ _ _ _ hc
        obtain ⟨sc,circ,hsc,hcirc⟩ := shape
        have om : ∃ z, openingMaterial6 d x r4.1 s.helper s.padding s.encodeC2 s.maskSum r4.2 = some z := by
          simp [openingMaterial6,hc,hsc,hcirc,mat4,hsec]
        obtain ⟨⟨m5,ctx,seed,st⟩,hom⟩ := om
        rw [eq6]
        simp only [closedAfter6,hom]
        try dsimp only
        simp only [hc,hsc,hcirc]
        let op := closedOpening6 s.arith5 m5 x H d.variant st (nonceId d.coins.1) ctx seed
        change (match op.cut with
          | .variant => AttemptOutcome7.refused .variant
          | .weightsAllocation => .environment .weightsAllocation
          | .evaluationAllocation => .environment .evaluationAllocation
          | .queryExhausted => .refused .queryExhausted
          | .success => match challenges7 sem sc circ op with
            | none => .privateCheckFailed .missingData
            | some c => if s.pass c then .published (assemble8 _ op c.queries) else .refused .publicGuard) ≠ _
        cases ho : op.cut <;> try simp [ho]
        obtain ⟨c,hc⟩ := complete_challenges10 sem sc circ op (opening_success_complete10 _ _ _ _ _ _ _ _ _ ho)
        simp [hc]
        split <;> simp

theorem actual_attempt_no_missingData10 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k : Nat) (store : Store) :
    (eval H (attemptCode s.data k store s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum s.arith4 s.arith5 s.pass)).2.outcome ≠
        .privateCheckFailed .missingData := by
  rw [attemptCode_eval]
  exact actual_no_missingData10 H s (attemptData7 s.data k store)

#print axioms actual_attempt_no_missingData10
#print axioms actual_no_missingData10
end PVSim.Causal
end
