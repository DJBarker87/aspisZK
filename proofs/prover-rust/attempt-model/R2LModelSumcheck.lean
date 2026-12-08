import R2LModelSemantic

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Model
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin

/-! ## Model-side Phase 7: 10 Sumcheck Rounds (rows 15..24) and Circle Points (rows 25..26)

Includes:
- `honestCode4_after_semantic_accepted`
- `attemptCode21_exit_sumcheck_cut` (`boundary`, `terminal`, early guard `extraMask9`)
- `attemptCode21_exit_early_guard`
- `attemptCode21_exit_equal_circle_points`
- `sumcheck_reads_eq_rowsCode3` & `phase7_accepted_reads_eq_rowsCode3` (matching `stage7_whole_eq`). -/

/-- Phase 7 general reduction when `prelude` and `semanticCode` both succeed:
`honestCode4` reads `r3.1 ++ (eval H (suffixCode4 ...)).1` and returns `(eval H (suffixCode4 ...)).2`. -/
theorem honestCode4_after_semantic_accepted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready) (sem : Semantic.Success)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hsem :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .success sem) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)
    let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
    let suf := eval H (suffixCode4 b.arith4 (b.arith4.columns (restrictMaterial4 m)) m.semantic
      s.publicInput r3.2)
    eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4) = (r3.1 ++ suf.1, suf.2) := by
  dsimp only at hsem ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let c3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have hsub3 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).1,
      av ∈ (eval H c3).1 := by
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum]
    exact fun _ h => h
  have hmat3 : prefixMaterial4 d s.publicInput (eval H c3).1 s.helper pad b.encodeC2 b.maskSum =
      some (restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩) := by
    rw [(prefix_recovery_in_trace10 d s.publicInput H c3 s.helper pad b.encodeC2 b.maskSum hsub3).2]
    rw [h3.2]
    simp only [materialOfPrefix10, hacc, hsem]
  unfold honestCode4
  rw [eval_bind, record_eval]
  change ((eval H c3).1 ++ (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad
      b.encodeC2 b.maskSum (eval H c3))).1,
    (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad
      b.encodeC2 b.maskSum (eval H c3))).2) = _
  unfold afterPrefix4
  rw [hmat3]

/-- Early exit 5: sumcheck cut (`boundary r`, `terminal`, or round-9 early guard `extraMask r`).
Stops immediately at the cut with zero circle/opening reads and returns the corresponding outcome. -/
theorem attemptCode21_exit_sumcheck_cut {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready) (sem : Semantic.Success)
    (why : SumCut4)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hsem :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .success sem)
    (hcut :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2.cut = some why) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)
    let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
    let cols := b.arith4.columns (restrictMaterial4 m)
    let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
      (initialCursor4 b.arith4 cols m.semantic))
    (eval H (attemptCode21 s k store)).1 = r3.1 ++ sc.1 ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨ns, match why with
        | .boundary r => .terminal (.boundary ⟨r % 10, Nat.mod_lt _ (by omega)⟩)
        | .terminal => .terminal .terminal
        | .extraMask _ => .refused .extraMask9⟩ := by
  dsimp only at hsem hcut ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum)
  let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
  let cols := b.arith4.columns (restrictMaterial4 m)
  let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
    (initialCursor4 b.arith4 cols m.semantic))
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have h4 := honestCode4_after_semantic_accepted s H store ns k ready sem hacc hstore hsem
  dsimp only at h4
  have hsuf : eval H (suffixCode4 b.arith4 cols m.semantic s.publicInput r3.2) =
      (sc.1, finishSum4 r3.2 sc.2 why) := by
    unfold suffixCode4
    rw [eval_bind]
    change (sc.1 ++ (eval H (match sc.2.cut with | some w => .done (finishSum4 r3.2 sc.2 w) | none => _)).1,
      (eval H (match sc.2.cut with | some w => .done (finishSum4 r3.2 sc.2 w) | none => _)).2) = _
    rw [hcut]
    simp only [eval, List.append_nil]
  have h6eq : eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5) =
      (r3.1 ++ sc.1, ⟨finishSum4 r3.2 sc.2 why, none⟩) := by
    rw [honestCode6_closed]
    rw [h4, hsuf]
    unfold closedAfter6 openingMaterial6
    have hfs : (finishSum4 r3.2 sc.2 why).cut = .sumcheck why := rfl
    dsimp only
    rw [hfs]
    simp only [List.append_nil]
    rfl
  have h6 := attemptCode21_eq_honestCode6 s H store k
  dsimp only at h6
  have hrec := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  rw [h6]
  refine ⟨?_, ?_⟩
  · change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = _
    rw [h6eq]
  · unfold finishAttempt21
    dsimp only
    rw [hrec, h3.2]
    dsimp only
    rw [hstore, hacc]
    dsimp only
    rw [hsem]
    have h62 : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum b.arith4 b.arith5)).2 = ⟨finishSum4 r3.2 sc.2 why, none⟩ := by
      rw [h6eq]
    rw [h62]
    dsimp only [finishSum4]
    cases why <;> rfl

/-- Early exit 5a (early guard): round-9 extra-mask refusal `.extraMask9`. -/
theorem attemptCode21_exit_early_guard {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready) (sem : Semantic.Success)
    (r_idx : Nat)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hsem :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .success sem)
    (hcut :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2.cut = some (.extraMask r_idx)) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)
    let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
    let cols := b.arith4.columns (restrictMaterial4 m)
    let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
      (initialCursor4 b.arith4 cols m.semantic))
    (eval H (attemptCode21 s k store)).1 = r3.1 ++ sc.1 ∧
    (eval H (attemptCode21 s k store)).2 = ⟨ns, .refused .extraMask9⟩ :=
  attemptCode21_exit_sumcheck_cut s H store ns k ready sem (.extraMask r_idx) hacc hstore hsem hcut

/-- Early exit 6: equal circle points (`z0 = z1`).
Reads include all 10 sumcheck rounds AND both circle rows (rows 25 and 26), zero opening reads,
and returns `⟨ns, .refused .equalCirclePoints⟩`. -/
theorem attemptCode21_exit_equal_circle_points {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready) (sem : Semantic.Success)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hsem :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .success sem)
    (hcut :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2.cut = none)
    (heq :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      let sc := (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2
      (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2.equalPoints = true) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)
    let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
    let cols := b.arith4.columns (restrictMaterial4 m)
    let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
      (initialCursor4 b.arith4 cols m.semantic))
    let circ := eval H (circleCode b.arith4 cols s.publicInput sc.2.cursor)
    (eval H (attemptCode21 s k store)).1 = r3.1 ++ sc.1 ++ circ.1 ∧
    (eval H (attemptCode21 s k store)).2 = ⟨ns, .refused .equalCirclePoints⟩ := by
  dsimp only at hsem hcut heq ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let r3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum)
  let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
  let cols := b.arith4.columns (restrictMaterial4 m)
  let sc := eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
    (initialCursor4 b.arith4 cols m.semantic))
  let circ := eval H (circleCode b.arith4 cols s.publicInput sc.2.cursor)
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have h4 := honestCode4_after_semantic_accepted s H store ns k ready sem hacc hstore hsem
  dsimp only at h4
  have hsuf : eval H (suffixCode4 b.arith4 cols m.semantic s.publicInput r3.2) =
      (sc.1 ++ circ.1, finishCircle4 r3.2 sc.2 circ.2) := by
    unfold suffixCode4
    rw [eval_bind]
    have hsc_eq : eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic)) = sc := rfl
    rw [hsc_eq]
    dsimp only
    rw [hcut]
    dsimp only
    rw [eval_bind]
    simp only [eval, List.append_nil]
    rfl
  have hfc : (finishCircle4 r3.2 sc.2 circ.2).cut = .equalCirclePoints := by
    have heq' : circ.2.equalPoints = true := heq
    simp only [finishCircle4, heq', ↓reduceIte]
  have h6eq : eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5) =
      (r3.1 ++ sc.1 ++ circ.1, ⟨finishCircle4 r3.2 sc.2 circ.2, none⟩) := by
    rw [honestCode6_closed]
    rw [h4, hsuf]
    unfold closedAfter6 openingMaterial6
    dsimp only
    rw [hfc]
    simp only [List.append_nil, List.append_assoc]
    rfl
  have h6 := attemptCode21_eq_honestCode6 s H store k
  dsimp only at h6
  have hrec := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  rw [h6]
  refine ⟨?_, ?_⟩
  · change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = _
    rw [h6eq]
  · unfold finishAttempt21
    dsimp only
    rw [hrec, h3.2]
    dsimp only
    rw [hstore, hacc]
    dsimp only
    rw [hsem]
    have h62 : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum b.arith4 b.arith5)).2 = ⟨finishCircle4 r3.2 sc.2 circ.2, none⟩ := by
      rw [h6eq]
    rw [h62]
    dsimp only
    rw [hfc]

/-- Helper: when `SumPath4` completes `n` rounds from row `15 + r` without cutting, its
concatenated reads equal `(eval H (rowsCode3 x payload (15 + r) n c.state)).1` and its final
state equals `(Semantic.rows x H payload (15 + r) n c.state).state`. -/
theorem sumcheck_reads_eq_rowsCode3 {C : Type} (a : Arith4 C) (cols : C) (sem : Semantic.Success)
    (x : Public) (H : Hash) (payload : Nat → Fin 256 × Bytes) :
    ∀ (n r : Nat) (c : Cursor4) (o : SumResult4),
      SumPath4 a cols sem x H n r c o →
      o.cut = none →
      (∀ (i : Nat) (row : Row4), o.rows[i]? = some row →
        payload (15 + r + i) = (2, row.payload)) →
      (eval H (sumcheckCode a cols sem x n r c)).1 =
        (eval H (rowsCode3 x payload (15 + r) n c.state)).1 ∧
      o.cursor.state = (Semantic.rows x H payload (15 + r) n c.state).state := by
  intro n
  induction n with
  | zero =>
    intro r c o hpath _ _
    cases hpath
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro r c o hpath hcut hpay
    cases hpath with
    | boundary _ _ _ _ => simp at hcut
    | extra _ _ _ _ _ => simp at hcut
    | next _ _ _ o' hb he htail =>
      let v := roundPolynomial4 a cols c r
      let z := rowAnswers4 x H c.state (15 + r) 2 (a.encodeRound v).1
      have hcut' : o'.cut = none := hcut
      have hpay0 : payload (15 + r) = (2, (a.encodeRound v).1) := by
        have h0 := hpay 0 z rfl
        simpa [z, rowAnswers4] using h0
      have hpay_tail : ∀ (i : Nat) (row : Row4), o'.rows[i]? = some row →
          payload (15 + (r + 1) + i) = (2, row.payload) := by
        intro i row hi
        have h1 := hpay (i + 1) row (by simpa [prepend4] using hi)
        have hidx : 15 + r + (i + 1) = 15 + (r + 1) + i := by omega
        rwa [← hidx]
      have hih := ih (r + 1) (acceptedRound4 a c v z) o' htail hcut' hpay_tail
      have hstate_acc : (acceptedRound4 a c v z).state =
          (Semantic.step x H c.state (15 + r) (payload (15 + r)).1 (payload (15 + r)).2).state := by
        rw [hpay0]
        rfl
      have hrow_reads : z.reads x =
          (eval H (stepCode3 x c.state (15 + r) (payload (15 + r)).1 (payload (15 + r)).2)).1 := by
        rw [hpay0, ← rowCode4_eq_stepCode3_reads, rowCode4_eval]
      have h15 : 15 + (r + 1) = 15 + r + 1 := by omega
      refine ⟨?_, ?_⟩
      · unfold sumcheckCode
        dsimp only
        rw [hb]
        simp only [↓reduceIte, eval_bind, rowCode4_eval]
        have hhe : a.extraMaskOk r (c.alpha ++ [z.challenge]) = true := he
        rw [hhe]
        simp only [↓reduceIte, eval_bind, eval, List.append_nil]
        rw [hrow_reads, hih.1, hstate_acc, h15]
        simp only [rowsCode3, eval_bind, stepCode3_eval, eval, List.append_nil]
      · simp only [prepend4]
        rw [hih.2, hstate_acc, h15]
        rfl

/-- Phase 7 accepted reads equal `(eval H (rowsCode3 x payload 15 12 sem.state)).1`
(the exact RHS of `stage7_whole_eq`), and circle final state equals
`(Semantic.rows x H payload 15 12 sem.state).state`. -/
theorem phase7_accepted_reads_eq_rowsCode3 {C : Type} (a : Arith4 C) (cols : C)
    (sem : Semantic.Success) (x : Public) (H : Hash) (payload : Nat → Fin 256 × Bytes)
    (o : SumResult4)
    (hpath : SumPath4 a cols sem x H 10 0 (initialCursor4 a cols sem) o)
    (hcut : o.cut = none)
    (hpay_sc : ∀ (i : Nat) (row : Row4), o.rows[i]? = some row →
      payload (15 + i) = (2, row.payload))
    (hpay25 : payload 25 = (4, (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1))
    (hpay26 :
      let u := rowAnswers4 x H o.cursor.state 25 4 (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1
      payload 26 = (5, (a.encodeEndpoint (a.endpointRecord cols (circleSample4 false u.squeezed))).1)) :
    (eval H (sumcheckCode a cols sem x 10 0 (initialCursor4 a cols sem))).1 ++
      (eval H (circleCode a cols x o.cursor)).1 =
      (eval H (rowsCode3 x payload 15 12 sem.state)).1 ∧
    (eval H (circleCode a cols x o.cursor)).2.state =
      (Semantic.rows x H payload 15 12 sem.state).state := by
  dsimp only at hpay26
  have hsc := sumcheck_reads_eq_rowsCode3 a cols sem x H payload 10 0
    (initialCursor4 a cols sem) o hpath hcut (by simpa using hpay_sc)
  have hsplit : (eval H (rowsCode3 x payload 15 12 sem.state)).1 =
      (eval H (rowsCode3 x payload 15 10 sem.state)).1 ++
      (eval H (rowsCode3 x payload 25 2 (Semantic.rows x H payload 15 10 sem.state).state)).1 ∧
      (Semantic.rows x H payload 15 12 sem.state).state =
        (Semantic.rows x H payload 25 2 (Semantic.rows x H payload 15 10 sem.state).state).state := by
    have hgen : ∀ (m n r : Nat) (s0 : State),
        (eval H (rowsCode3 x payload r (m + n) s0)).1 =
          (eval H (rowsCode3 x payload r m s0)).1 ++
          (eval H (rowsCode3 x payload (r + m) n (Semantic.rows x H payload r m s0).state)).1 ∧
        (Semantic.rows x H payload r (m + n) s0).state =
          (Semantic.rows x H payload (r + m) n (Semantic.rows x H payload r m s0).state).state := by
      intro m
      induction m with
      | zero =>
        intro n r s0
        simp only [Nat.zero_add, Nat.add_zero, rowsCode3, Semantic.rows, eval, List.nil_append, and_self]
      | succ m ihm =>
        intro n r s0
        have hstep := ihm n (r + 1) (Semantic.step x H s0 r (payload r).1 (payload r).2).state
        have hr : r + (m + 1) = r + 1 + m := by omega
        simp only [Nat.succ_add, rowsCode3, Semantic.rows, eval_bind, stepCode3_eval, eval,
          List.append_nil, List.append_assoc, hr, hstep.1, hstep.2, and_self]
    exact hgen 10 2 15 sem.state
  have h25_26 :
      (eval H (circleCode a cols x o.cursor)).1 =
        (eval H (rowsCode3 x payload 25 2 o.cursor.state)).1 ∧
      (eval H (circleCode a cols x o.cursor)).2.state =
        (Semantic.rows x H payload 25 2 o.cursor.state).state := by
    unfold circleCode
    simp only [eval_bind, eval, List.append_nil, rowsCode3, Semantic.rows]
    rw [rowCode4_eq_stepCode3_reads, rowCode4_eq_stepCode3_reads, hpay25]
    dsimp only
    have hu : (eval H (rowCode4 x o.cursor.state 25 4
        (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1)).2 =
        rowAnswers4 x H o.cursor.state 25 4 (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1 := by
      rw [rowCode4_eval]
    rw [hu, hpay26]
    have hust : (rowAnswers4 x H o.cursor.state 25 4
        (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1).advanced =
        (eval H (stepCode3 x o.cursor.state 25 4
          (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1)).2.state := by
      rw [stepCode3_eval]; rfl
    rw [hust]
    refine ⟨rfl, ?_⟩
    rw [rowCode4_eval, stepCode3_eval]
    rfl
  dsimp only [initialCursor4] at hsc ⊢
  rw [Nat.add_zero] at hsc
  refine ⟨?_, ?_⟩
  · rw [hsc.1, h25_26.1, hsc.2, ← hsplit.1]
  · rw [h25_26.2, hsc.2, ← hsplit.2]

#print axioms honestCode4_after_semantic_accepted
#print axioms attemptCode21_exit_sumcheck_cut
#print axioms attemptCode21_exit_early_guard
#print axioms attemptCode21_exit_equal_circle_points
#print axioms sumcheck_reads_eq_rowsCode3
#print axioms phase7_accepted_reads_eq_rowsCode3

end PTOP.R2L.Model
end
