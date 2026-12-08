import R2LEffectsGmTimedAttempt
import CausalHonest6

noncomputable section
namespace PTOP.R2L.Exits
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L.Gm
open scoped Classical
set_option autoImplicit false

/-! ## Generic `resultProgram` trace lemma -/

theorem resultProgram_queries_nil {A B : Type} (oracle : Hash) (step : Result A)
    (next : A → Program Bytes State (Result B))
    (hnext : ∀ a, (eval oracle (next a)).1 = []) :
    (eval oracle (resultProgram step next)).1 = [] := by
  unfold resultProgram
  split
  · exact hnext _
  · rfl

/-! ## Structural equality lemmas for `M31`, `CM31`, `QM31`, `SecureCirclePoint` -/

theorem m31_eq_decide (a b : aspis_core.field.M31) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq a b = ok (decide (a = b)) := by
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  rfl

theorem cm31_eq_decide (a b : aspis_core.field.CM31) :
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq a b = ok (decide (a = b)) := by
  cases a with
  | mk a0 a1 =>
    cases b with
    | mk b0 b1 =>
      unfold aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
      rw [m31_eq_decide, bind_ok]
      by_cases h0 : a0 = b0
      · subst h0
        simp [m31_eq_decide]
      · simp [h0]

theorem qm31_eq_decide (a b : aspis_core.field.QM31) :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq a b = ok (decide (a = b)) := by
  cases a with
  | mk a0 a1 =>
    cases b with
    | mk b0 b1 =>
      unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
      rw [cm31_eq_decide, bind_ok]
      by_cases h0 : a0 = b0
      · subst h0
        simp [cm31_eq_decide]
      · simp [h0]

theorem secure_circle_point_eq_decide (p q : aspis_core.circle.SecureCirclePoint) :
    aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq p q =
      ok (decide (p = q)) := by
  cases p with
  | mk px py =>
    cases q with
    | mk qx qy =>
      unfold aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
      rw [qm31_eq_decide, bind_ok]
      by_cases hx : px = qx
      · subst hx
        simp [qm31_eq_decide]
      · simp [hx]

/-! ## Exit 4: `h1_total_balanced` (`prover.is_some_zero`) -/

theorem is_some_zero_eq_decide (o : Option aspis_core.field.QM31) :
    prover.is_some_zero o = ok (decide (o = some aspis_core.field.QM31.ZERO)) := by
  cases o with
  | none => rfl
  | some q =>
    unfold prover.is_some_zero
    dsimp only []
    rw [qm31_eq_decide]
    by_cases hq : q = aspis_core.field.QM31.ZERO
    · subst hq; simp
    · simp [hq]

theorem is_some_zero_some_zero :
    prover.is_some_zero (some aspis_core.field.QM31.ZERO) = ok true := by
  simp [is_some_zero_eq_decide]

/-! ## Exit 5: `EqualCirclePoints` = model event `PVSim.Causal.Cut4.equalCirclePoints` -/

/-- In the privacy model (`PVSim.Causal.finishCircle4` / `afterPrefix6`), when `z.equalPoints = true`
(which `circleCode` sets to `decide (z0 = z1)`), `Result4.cut = .equalCirclePoints`,
`openingMaterial6` returns `none`, and `afterPrefix6` emits zero further oracle queries. -/
theorem equal_circle_points_model_stops_opening {C : Type}
    (a : PVSim.Causal.Arith5 C) (d : PVSim.Causal.AttemptData) (x : AspisRR.Public)
    (H : Hash) (helper : PVSim.Semantic.Helper)
    (padding : PVSim.Semantic.Padding) (enc : PVSim.Semantic.EncodeC2)
    (mask : PVSim.Semantic.MaskSum)
    (rs : List (Bytes × State)) (p : JointCall SRun)
    (sc : PVSim.Causal.SumResult4) (z : PVSim.Causal.CircleResult4)
    (heq : z.equalPoints = true) :
    (PVSim.Causal.finishCircle4 p sc z).cut = .equalCirclePoints ∧
    (eval H (PVSim.Causal.afterPrefix6 a d x helper padding enc mask
      (rs, PVSim.Causal.finishCircle4 p sc z))).1 = [] := by
  have hcut : (PVSim.Causal.finishCircle4 p sc z).cut = .equalCirclePoints := by
    simp [PVSim.Causal.finishCircle4, heq]
  refine ⟨hcut, ?_⟩
  rw [PVSim.Causal.afterPrefix6_eval]
  unfold PVSim.Causal.closedAfter6 PVSim.Causal.openingMaterial6
  rw [hcut]

/-- In `buildHelperTailProgram`, the `EqualCirclePoints` branch condition is exact structural
equality `decide (val42 = val45)`, matching `PVSim.Causal.circleCode`'s `decide (z0 = z1)`. -/
theorem equal_circle_points_emitted_cond (z0 z1 : aspis_core.circle.SecureCirclePoint) :
    aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq z0 z1 =
      ok (decide (z0 = z1)) :=
  secure_circle_point_eq_decide z0 z1

/-! ## Exit 6: `AttemptCheck` (`prover.public_check`) — post-oracle model retry event -/

/-- On variant `.S2`, `prover.public_check` delegates directly to `AttemptCheckInst.accepted`
and maps `false` to `verifier.Error.Rejected` (the exact retry trigger in `R2LCallModel`). -/
theorem public_check_s2 {C : Type} (AttemptCheckInst : prover.AttemptCheck C)
    (challenges : aspis_z4b_probe.probe.z9.z9b.z9c.z9d.z9e.R1PublicChallenges)
    (c1_root : Array U8 32#usize) (check : C) :
    prover.public_check AttemptCheckInst .S2 challenges c1_root check = (do
      let (b1, check1) ← AttemptCheckInst.accepted check challenges
      if b1 then ok (.Ok (), check1)
      else ok (.Err verifier.Error.Rejected, check1)) := by
  unfold prover.public_check core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  simp only [transport.Variant.Insts.CoreCmpPartialEqVariant,
    transport.Variant.Insts.CoreCmpPartialEqVariant.eq,
    read_discriminant, bind_tc_eq, bind_ok]
  simp only [decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `proveSemanticsSuffixProgram` executes `prover.trace_guard`, `prover.guard4.check`,
`prover.public_check` (`AttemptCheck`), and `prover.publish_compact` strictly AFTER the final
oracle call (row 32 `transcriptScalarKProgram`). Consequently, on `.Ok queries`, the oracle query
list of `proveSemanticsSuffixProgram` is completely independent of `AttemptCheckInst`, `check`,
and all post-row-32 guards. -/
theorem prove_semantics_suffix_queries_after_row32 {A C : Type}
    (AttemptCheckInst : prover.AttemptCheck C)
    (oracle : Hash) (variant : transport.Variant) (backend : prover.Backend Hash)
    (sem : host_semantic.BuiltSemantics Hash) (check : C)
    (scp : aspis_core.circle.SecureCirclePoint)
    (y1 : alloc.vec.Vec U8) (val : weights.Weights)
    (inactive : aspis_core.field.wide_exact.WideExact)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (c0bytes c1bytes fbytes : alloc.vec.Vec U8)
    (root : Array U8 32#usize)
    (val2 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (val3 : host_commitment.PrivateSalts) (val4 : multiproof.BinaryTree)
    (queries : Array U32 22#usize) (t5 : transcript.Transcript Hash)
    (next : (core.result.Result (alloc.vec.Vec U8) verifier.Error) × C →
      Program Bytes State (Result A))
    (hnext : ∀ out, (eval oracle (next out)).1 = []) :
    (eval oracle (proveSemanticsSuffixProgram AttemptCheckInst variant backend sem check scp
      y1 val inactive val1 gamma kappa alpha0 alpha1 c0bytes c1bytes fbytes root val2 val3 val4
      (.Ok queries) t5 next)).1 =
    (eval oracle (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8))
      (fun _ => .done (ok ())))).1 := by
  unfold proveSemanticsSuffixProgram transcriptScalarKProgram transcriptBlockProgram
  have htail :
      (eval oracle
        (resultProgram (prover.trace_guard val sem.alpha queries) fun r7 =>
          match r7 with
          | .Err e => next (.Err e, check)
          | .Ok _ =>
            resultProgram
              (prover.guard4.check val sem.alpha (alloc.vec.Vec.deref val1)
                gamma alpha0 alpha1 queries) fun b1 =>
            if b1 then
              resultProgram (Array.index_usize sem.z 0#usize) fun scp1 =>
              resultProgram
                (alloc.slice.Slice.to_vec core.clone.CloneU32 (Array.to_slice queries)) fun v =>
              resultProgram (Array.index_usize sem.roots 0#usize) fun a2 =>
              resultProgram
                (prover.public_check AttemptCheckInst variant
                  { alpha := sem.alpha,
                    z := Array.make 2#usize [
                      Array.make 2#usize [scp1.x, scp1.y],
                      Array.make 2#usize [scp.x, scp.y]
                    ],
                    gamma, kappa, alpha0, alpha1, queries := v } a2 check) fun p6 =>
              match p6.1 with
              | .Err e => next (.Err e, p6.2)
              | .Ok _ =>
                resultProgram
                  (prover.publish_compact
                    { variant, semantic := alloc.vec.Vec.deref sem.bytes,
                      y1 := alloc.vec.Vec.deref y1, inactive,
                      c0bytes := alloc.vec.Vec.deref c0bytes, root,
                      c1bytes := alloc.vec.Vec.deref c1bytes,
                      fbytes := alloc.vec.Vec.deref fbytes, queries,
                      c1 := backend.c1, c2 := backend.c2,
                      folded_word := alloc.vec.Vec.deref val2,
                      folded_salts := val3, tree := val4 }) fun r9 =>
                  next (r9, p6.2)
            else
              resultProgram (prover.semantic_error r1_wire.Error.ActivePole) fun e =>
                next (.Err e, check))).1 = [] := by
    apply resultProgram_queries_nil; intro r7
    cases r7 with
    | Err e => exact hnext _
    | Ok _ =>
      apply resultProgram_queries_nil; intro b1
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply resultProgram_queries_nil; intro e
        exact hnext _
      | true =>
        simp only [↓reduceIte]
        apply resultProgram_queries_nil; intro scp1
        apply resultProgram_queries_nil; intro v
        apply resultProgram_queries_nil; intro a2
        apply resultProgram_queries_nil; intro p6
        cases p6.1 with
        | Err e => exact hnext _
        | Ok _ =>
          apply resultProgram_queries_nil; intro r9
          exact hnext _
  simp only [eval]
  congr 1; congr 1; congr 1
  have hstep : ∀ {X Y : Type} (step : Result X)
      (f : X → Program Bytes State (Result Y)) (g : X → Program Bytes State (Result Unit)),
      (∀ x, (eval oracle (f x)).1 = (eval oracle (g x)).1) →
      (eval oracle (resultProgram step f)).1 = (eval oracle (resultProgram step g)).1 := by
    intro X Y step f g hfg
    unfold resultProgram
    split
    · exact hfg _
    · rfl
  apply hstep; intro out
  apply hstep; intro _
  exact htail

#print axioms m31_eq_decide
#print axioms cm31_eq_decide
#print axioms qm31_eq_decide
#print axioms secure_circle_point_eq_decide
#print axioms is_some_zero_eq_decide
#print axioms is_some_zero_some_zero
#print axioms equal_circle_points_model_stops_opening
#print axioms equal_circle_points_emitted_cond
#print axioms public_check_s2
#print axioms prove_semantics_suffix_queries_after_row32
end PTOP.R2L.Exits
end
