import R2LModelPreludeAccepted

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

/-! ## Model-side Phases 5–6: C1 Tree and Semantic Prefix (rows 0..1, helper, C2 tree, rows 2..14) -/

theorem rowCode4_eq_stepCode3_reads (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (eval H (rowCode4 x s row tag p)).1 = (eval H (stepCode3 x s row tag p)).1 := by
  rw [rowCode4_eval, stepCode3_eval]
  rfl

theorem rowAnswers4_advanced_eq_step_state (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (rowAnswers4 x H s row tag p).advanced = (Semantic.step x H s row tag p).state := rfl

/-- Phase 5 + Phase 6 unfolding of `honestCode3` and `prefixExecution9` when `preludeProgram14m`
succeeds with `ready` and `store1 = ns`. -/
theorem honestCode3_after_prelude_accepted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let r := eval H (preludeProgram14m d s.publicInput)
    let d1 := input (nonceId d.coins.1) ready
    let tree := eval H (treeCode s.publicInput d1 18)
    let prior := r.2.trace.map EEvent.read ++
      tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
    let semRun := eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
      (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum)).1 = r.1 ++ tree.1 ++ semRun.1 ∧
    (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 =
      (r.2, some semRun.2) := by
  dsimp only
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let r := eval H (preludeProgram14m d s.publicInput)
  have hpre : eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder
      d.available d.store) = r := rfl
  have hstore_code : (eval H (preludeCode ⟨s.publicInput, (modelAttemptData s k store).variant⟩
      (modelAttemptData s k store).witness (modelAttemptData s k store).coins
      (modelAttemptData s k store).encoder (modelAttemptData s k store).available
      (modelAttemptData s k store).store)).2.store = ns := hstore
  have hstore' : r.2.store = ns := hstore
  refine ⟨?_, ?_⟩
  · unfold honestCode3
    rw [eval_bind, record_eval]
    change (r.1 ++ (eval H (match r.2.outcome with | .Rejected _ => _ | .Accepted _ => _)).1) = _
    rw [hacc]
    dsimp only
    simp only [eval_bind, eval, hstore_code, hstore', List.append_nil, List.append_assoc]
    rfl
  · unfold prefixExecution9
    rw [eval_bind, hpre]
    dsimp only
    rw [hacc]
    dsimp only
    simp only [eval_bind, eval, hstore']
    rfl

/-- Phase 6 unfolding on semantic failure (`helper`, `padding`, `helperLength`, `helperSum`):
only rows 0 and 1 are read after `treeCode`, and `semanticCode` returns `.stopped why`. -/
theorem semanticCode_stopped_reads (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s0 : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Semantic.Stop)
    (hstop : (eval H (semanticCode x a c store r s0 prior helper pad enc mask)).2.outcome =
      .stopped why) :
    let z0 := (eval H (stepCode3 x s0 0 0 [])).2
    (eval H (semanticCode x a c store r s0 prior helper pad enc mask)).1 =
      (eval H (stepCode3 x s0 0 0 [])).1 ++ (eval H (stepCode3 x z0.state 1 0 [])).1 := by
  dsimp only
  unfold semanticCode at hstop ⊢
  simp only [eval_bind] at hstop ⊢
  cases h1 : helper (eval H (stepCode3 x s0 0 0 [])).2.value
      (eval H (stepCode3 x (eval H (stepCode3 x s0 0 0 [])).2.state 1 0 [])).2.value with
  | error e => simp only [eval, List.append_nil]
  | ok raw =>
    simp only [h1] at hstop ⊢
    cases h2 : pad raw with
    | error e => simp only [eval, List.append_nil]
    | ok hs =>
      simp only [h2] at hstop ⊢
      by_cases h3 : hs.length ≠ 1024
      · rw [if_pos h3]; simp only [eval, List.append_nil]
      · rw [if_neg h3] at hstop ⊢
        by_cases h4 : Semantic.sum hs ≠ Semantic.zero
        · rw [if_pos h4]; simp only [eval, List.append_nil]
        · rw [if_neg h4] at hstop
          simp only [eval_bind, eval] at hstop
          cases hstop

/-- Phase 6 unfolding on semantic success: `semanticCode` reads rows 0..1, `c2Code3`, and
rows 2..14 — matching the exact RHS of `stage6_whole_eq`. -/
theorem semanticCode_accepted_reads (x : Public) (H : Hash) (a : Nat) (c : Coins) (store : Store)
    (r : Ready) (s0 : State) (prior : List EEvent) (helper : Semantic.Helper)
    (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (raw hs : List Semantic.Q)
    (hhelp : let z0 := (eval H (stepCode3 x s0 0 0 [])).2
             let z1 := (eval H (stepCode3 x z0.state 1 0 [])).2
             helper z0.value z1.value = .ok raw)
    (hpad : pad raw = .ok hs)
    (hlen : hs.length = 1024)
    (hsum : Semantic.sum hs = Semantic.zero) :
    let z0 := (eval H (stepCode3 x s0 0 0 [])).2
    let z1 := (eval H (stepCode3 x z0.state 1 0 [])).2
    let rr := restrictReady r
    let d2 := Semantic.c2Input a r hs (fun _ => enc rr)
    let c2Root := (eval H (c2Code3 x d2 18)).2.1
    let z := (eval H (rowsCode3 x (Semantic.payloads c2Root (mask rr hs)) 2 13 z1.state)).2
    (eval H (semanticCode x a c store r s0 prior helper pad enc mask)).1 =
      (eval H (stepCode3 x s0 0 0 [])).1 ++
      (eval H (stepCode3 x z0.state 1 0 [])).1 ++
      (eval H (c2Code3 x d2 18)).1 ++
      (eval H (rowsCode3 x (Semantic.payloads c2Root (mask rr hs)) 2 13 z1.state)).1 ∧
    (eval H (semanticCode x a c store r s0 prior helper pad enc mask)).2.outcome =
      .success ⟨z0.value, z1.value, z.values, hs, c2Root, z.state, z.nextRow⟩ := by
  dsimp only at hhelp ⊢
  unfold semanticCode
  simp only [eval_bind]
  rw [hhelp]
  dsimp only
  rw [hpad]
  have hne1 : ¬(hs.length ≠ 1024) := not_not.mpr hlen
  have hne2 : ¬(Semantic.sum hs ≠ Semantic.zero) := not_not.mpr hsum
  simp only [hne1, hne2, ↓reduceIte, eval_bind, eval, List.append_nil, List.append_assoc, and_self]

/-- Early exit 4: semantic stop (`helperPole`, `helperPublic`, `padding`, `helperLength`, `helperSum`).
Stops immediately after rows 0..1 with zero further reads and returns `⟨ns, semanticFailure21 why⟩`. -/
theorem attemptCode21_exit_semantic_stopped {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready) (why : Semantic.Stop)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.store = ns)
    (hstop :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let pad := modelPad s H store k
      let r := eval H (preludeProgram14m d s.publicInput)
      let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .stopped why) :
    let d := modelAttemptData s k store
    let r := eval H (preludeProgram14m d s.publicInput)
    let tree := eval H (treeCode s.publicInput (input (nonceId d.coins.1) ready) 18)
    let semStart := lastState3 tree.2
    let z0 := (eval H (stepCode3 s.publicInput semStart 0 0 [])).2
    (eval H (attemptCode21 s k store)).1 =
      r.1 ++ tree.1 ++
        (eval H (stepCode3 s.publicInput semStart 0 0 [])).1 ++
        (eval H (stepCode3 s.publicInput z0.state 1 0 [])).1 ∧
    (eval H (attemptCode21 s k store)).2 = ⟨ns, semanticFailure21 why⟩ := by
  dsimp only at hstop ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have hsemR := semanticCode_stopped_reads s.publicInput H (nonceId (modelAttemptData s k store).coins.1)
    (modelAttemptData s k store).coins ns ready _ _ s.helper
    (Semantic.applyPadding (modelPad s H store k)) (backbone21 s).encodeC2 (backbone21 s).maskSum why hstop
  dsimp only at hsemR
  let c3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
  have hsub3 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).1,
      av ∈ (eval H c3).1 := by
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum]
    exact fun _ h => h
  have hmat3 : prefixMaterial4 d s.publicInput (eval H c3).1 s.helper pad b.encodeC2 b.maskSum = none := by
    rw [(prefix_recovery_in_trace10 d s.publicInput H c3 s.helper pad b.encodeC2 b.maskSum hsub3).2]
    rw [h3.2]
    simp only [materialOfPrefix10, hacc, hstop]
  have h4 : eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4) = ((eval H c3).1, ⟨(eval H c3).2, none, none, .prefix⟩) := by
    unfold honestCode4
    rw [eval_bind, record_eval]
    change ((eval H c3).1 ++ (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad
        b.encodeC2 b.maskSum (eval H c3))).1,
      (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad
        b.encodeC2 b.maskSum (eval H c3))).2) = _
    unfold afterPrefix4
    rw [hmat3]
    simp only [eval, List.append_nil]
  have h6eq : eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5) =
      ((eval H c3).1, ⟨⟨(eval H c3).2, none, none, .prefix⟩, none⟩) := by
    rw [honestCode6_closed]
    rw [h4]
    unfold closedAfter6 openingMaterial6
    simp only [List.append_nil]
  have h6 := attemptCode21_eq_honestCode6 s H store k
  dsimp only at h6
  have hrec := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  rw [h6]
  refine ⟨?_, ?_⟩
  · change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = _
    rw [h6eq, h3.1, hsemR]
    simp only [List.append_assoc]
  · unfold finishAttempt21
    dsimp only
    rw [hrec, h3.2]
    dsimp only
    rw [hstore, hacc]
    dsimp only
    rw [hstop]

#print axioms honestCode3_after_prelude_accepted
#print axioms semanticCode_stopped_reads
#print axioms semanticCode_accepted_reads
#print axioms attemptCode21_exit_semantic_stopped

end PTOP.R2L.Model
end
