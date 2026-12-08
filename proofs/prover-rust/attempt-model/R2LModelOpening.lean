import R2LModelSumcheck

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

/-! ## Model-side Phase 8: Opening / Folded Part, 22 Queries, Row 32 (`rho`), and `postQuery21`

Unfolds `attemptCode21 s k store` after Phase 7 (`sc.cut = none`, `circ.equalPoints = false`)
through `openingCode` / `closedOpening6` and `finishAttempt21`:
- Exact Stage 8 read list matching `stage8_non_sumcheck_whole_eq` (start, rows 27..29, `0x72` salts,
  folded tree, row 30, row 31 22-query scan, and conditional row 32 `rho`);
- Early exit `queryExhausted` (reads stop after row 31, NO row 32, outcome `.refused .queryExhausted`);
- Post-row-32 path (`qr.outcome = .accepted _ sel`): reads include row 32 `blockCode5 sel 32 []`,
  outcome is `postQuery21 s c (assemble8 ...)`, plus explicit corollaries for all 3 post-query
  checks (`traceGuard`, `guard4`, `publicCheck`) and publication. -/

/-- Helper: when `preludeProgram14m` accepts with `getSecrets = .ok sec`, the statement and
precommit frames `(pf, answer H pf)` and `(bf, answer H bf)` are in the prelude read list. -/
theorem prelude_reads_mem_pf_bf {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (sec : Secrets) (ready : Ready)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Accepted ready) :
    let d := modelAttemptData s k store
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    (pf.address, answer H pf) ∈ (eval H (preludeProgram14m d s.publicInput)).1 ∧
    (bf.address, answer H bf) ∈ (eval H (preludeProgram14m d s.publicInput)).1 := by
  dsimp only
  let d := modelAttemptData s k store
  have hvar : d.variant = s.variant := rfl
  have hst : d.store = store := rfl
  unfold preludeProgram14m at hacc ⊢
  rw [preludeCode_eval] at hacc ⊢
  dsimp only at hacc ⊢
  unfold prelude at hacc ⊢
  rw [hsec, hvar, hst] at hacc ⊢
  dsimp only at hacc ⊢
  cases hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store with
  | none =>
    simp only [hres, finiteResult, finiteOutcome] at hacc
    cases hacc
  | some ns =>
    dsimp only
    simp only [reads, List.map_append, List.map_cons, List.cons_append, List.mem_cons,
      true_or, or_true, and_self]

/-- Helper: Phase 8 opening reduction of `honestCode6` when Phases 1–7 all succeed. -/
theorem honestCode6_after_phase7_accepted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ready : Ready)
    (sem : Semantic.Success)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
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
      (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2.equalPoints = false) :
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
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let m5 := restrictMaterial5 ⟨m, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
    let op := closedOpening6 b.arith5 m5 s.publicInput H d.variant circ.2.state
      (nonceId d.coins.1) ctx sec.saltSeed
    eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5) =
      (r3.1 ++ sc.1 ++ circ.1 ++ op.reads s.publicInput,
       ⟨finishCircle4 r3.2 sc.2 circ.2, some op⟩) := by
  dsimp only at hsem hcut heq ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let c3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum
  let c4 := honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4
  let r3 := eval H c3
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
  have h4eq : eval H c4 = (r3.1 ++ (sc.1 ++ circ.1), finishCircle4 r3.2 sc.2 circ.2) := by
    rw [h4, hsuf]
  have hsub4 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).1,
      av ∈ (eval H c4).1 := by
    intro av hav
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum] at hav
    rw [h4eq]
    exact List.mem_append_left _ hav
  have hmat4 : prefixMaterial4 d s.publicInput (eval H c4).1 s.helper pad b.encodeC2 b.maskSum =
      some m := by
    rw [(prefix_recovery_in_trace10 d s.publicInput H c4 s.helper pad b.encodeC2 b.maskSum hsub4).2]
    rw [h3.2]
    simp only [materialOfPrefix10, hacc, hsem, m]
  have hmem := prelude_reads_mem_pf_bf s H store k sec ready hsec hacc
  dsimp only at hmem
  have hmem4_pf : ((ExtraFrame.statement s.publicInput.pubBytes).address,
      answer H (ExtraFrame.statement s.publicInput.pubBytes)) ∈ (eval H c4).1 := by
    rw [h4eq]
    refine List.mem_append_left _ ?_
    change _ ∈ (eval H c3).1
    rw [h3.1]
    exact List.mem_append_left _ (List.mem_append_left _ hmem.1)
  have hmem4_bf : ((ExtraFrame.precommit s.publicInput.pubBytes s.variant
      (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).address,
      answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce)) ∈ (eval H c4).1 := by
    rw [h4eq]
    refine List.mem_append_left _ ?_
    change _ ∈ (eval H c3).1
    rw [h3.1]
    exact List.mem_append_left _ (List.mem_append_left _ hmem.2)
  have hrec_pf : received (eval H c4).1 (ExtraFrame.statement s.publicInput.pubBytes).address =
      answer H (ExtraFrame.statement s.publicInput.pubBytes) :=
    received_answer8 H c4 _ hmem4_pf
  have hrec_bf : received (eval H c4).1 (ExtraFrame.precommit s.publicInput.pubBytes s.variant
      (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).address =
      answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
        (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce) :=
    received_answer8 H c4 _ hmem4_bf
  have hfc : (finishCircle4 r3.2 sc.2 circ.2).cut = .success := by
    have heq' : circ.2.equalPoints = false := heq
    simp only [finishCircle4, heq', Bool.false_eq_true, ↓reduceIte]
  have hvar : d.variant = s.variant := rfl
  have hom : openingMaterial6 d s.publicInput (eval H c4).1 s.helper pad b.encodeC2 b.maskSum
      (eval H c4).2 =
      some (restrictMaterial5 ⟨m, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩,
        ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
         answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
           (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
         sec.nonce⟩, sec.saltSeed, circ.2.state) := by
    unfold openingMaterial6
    have h42 : (eval H c4).2 = finishCircle4 r3.2 sc.2 circ.2 := by rw [h4eq]
    rw [h42, hfc, hmat4, hsec]
    dsimp only [finishCircle4]
    rw [hrec_pf, hvar, hrec_bf]
  rw [honestCode6_closed]
  dsimp only [closedAfter6]
  rw [hom]
  dsimp only
  rw [h4eq]
  simp only [List.append_assoc]
  rfl

/-- Explicit Phase 8 read-list decomposition of `closedOpening6` on `variant = 2` when
`weights` and `evaluate` both succeed: matches `stage8_non_sumcheck_whole_eq` step for step,
with `rhoReads = []` on `.exhausted` and `rhoReads = (eval H (blockCode5 sel 32 [])).1` on
`.accepted _ sel`. -/
theorem closedOpening6_reads_explicit {C : Type} (a : Arith5 C) (m : Material5)
    (x : Public) (H : Hash) (semState : State) (attempt : Nat) (ctx : Context) (seed : State)
    (w : Vector5 1024) (word : Vector5 (2 ^ 18))
    (hw : let m' := restrictMaterial5 m
          let cols := a.columns m'
          let s0 := H (OpeningFrame5.start 2 semState).address
          let g := blockAnswers5 H s0 27 (a.encode (a.y1 cols m'.z1)).1
          let q := a.batch cols (gammaSample5 g.squeezed)
          let k := blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => a.inactive q m')).1
          a.weights m' (ordinarySample5 k.squeezed) = some w)
    (heval : let m' := restrictMaterial5 m
             let cols := a.columns m'
             let s0 := H (OpeningFrame5.start 2 semState).address
             let g := blockAnswers5 H s0 27 (a.encode (a.y1 cols m'.z1)).1
             let q := a.batch cols (gammaSample5 g.squeezed)
             let k := blockAnswers5 H g.advanced 28 (a.encode (fun _ : Fin 1 => a.inactive q m')).1
             let b0 := blockAnswers5 H k.advanced 29 (a.encode (a.round q w)).1
             let q1 := a.fold q (ordinarySample5 b0.squeezed) false
             a.evaluate q1 = some word) :
    let m' := restrictMaterial5 m
    let cols := a.columns m'
    let startAddr := (OpeningFrame5.start 2 semState).address
    let s0 := H startAddr
    let p27 := (a.encode (a.y1 cols m'.z1)).1
    let g := blockAnswers5 H s0 27 p27
    let q := a.batch cols (gammaSample5 g.squeezed)
    let p28 := (a.encode (fun _ : Fin 1 => a.inactive q m')).1
    let k := blockAnswers5 H g.advanced 28 p28
    let p29 := (a.encode (a.round q w)).1
    let b0 := blockAnswers5 H k.advanced 29 p29
    let q1 := a.fold (n := 256) q (ordinarySample5 b0.squeezed) false
    let w1 := a.fold (n := 256) w (ordinarySample5 b0.squeezed) true
    let d_fold : PModel.Input := ⟨attempt, fun i => (foldedPayload5 a word i).1,
      answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx seed 0x72 i))⟩
    let root := foldedRoot6 x H d_fold 18
    let p30 := bytes root ++ (a.encode (a.round q1 w1)).1
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let fm := a.fold (n := 64) q1 (ordinarySample5 b1.squeezed) false
    let p31 := (a.encode fm).1
    let qr := queryAnswers5 H b1.advanced p31
    let rhoReads := match qr.outcome with
      | .exhausted _ => []
      | .accepted _ sel => (eval H (blockCode5 sel 32 [])).1
    (closedOpening6 a m x H 2 semState attempt ctx seed).reads x =
      [(startAddr, s0)] ++
      (eval H (blockCode5 s0 27 p27)).1 ++
      (eval H (blockCode5 g.advanced 28 p28)).1 ++
      (eval H (blockCode5 k.advanced 29 p29)).1 ++
      reads H (saltTrace H ctx seed 0x72) ++
      (eval H (foldedTreeCode6 x d_fold 18)).1 ++
      (eval H (blockCode5 b0.advanced 30 p30)).1 ++
      (eval H (queryCode5 b1.advanced p31)).1 ++
      rhoReads ∧
    (closedOpening6 a m x H 2 semState attempt ctx seed).cut =
      match qr.outcome with
      | .exhausted _ => .queryExhausted
      | .accepted _ _ => .success := by
  dsimp only at hw heval ⊢
  unfold closedOpening6
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [hw]
  dsimp only
  rw [heval]
  dsimp only
  cases hqr : (queryAnswers5 H _ _).outcome with
  | exhausted _ =>
    simp only [OpeningResult6.reads, emptyOpening6, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, blockCode5_eval, queryCode5_eval, foldedTreeCode6_eval,
      List.append_assoc, and_self]
  | accepted _ sel =>
    simp only [OpeningResult6.reads, emptyOpening6, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Option.map_some, Option.getD_some,
      blockCode5_eval, queryCode5_eval, foldedTreeCode6_eval,
      List.append_assoc, and_self]

/-- Early exit 7: query exhaustion (`op.cut = .queryExhausted`).
Reads stop after row 31 (no row 32 read) and `attemptCode21` returns `⟨ns, .refused .queryExhausted⟩`. -/
theorem attemptCode21_exit_query_exhausted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ready : Ready)
    (sem : Semantic.Success)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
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
      (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2.equalPoints = false)
    (hqex :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      let sc := (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2
      let circ := (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2
      let pf := ExtraFrame.statement s.publicInput.pubBytes
      let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let m5 := restrictMaterial5 ⟨m, sc.cursor.alpha, circ.z0, circ.z1⟩
      (closedOpening6 b.arith5 m5 s.publicInput H d.variant circ.state
        (nonceId d.coins.1) ctx sec.saltSeed).cut = .queryExhausted) :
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
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let m5 := restrictMaterial5 ⟨m, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
    let op := closedOpening6 b.arith5 m5 s.publicInput H d.variant circ.2.state
      (nonceId d.coins.1) ctx sec.saltSeed
    (eval H (attemptCode21 s k store)).1 = r3.1 ++ sc.1 ++ circ.1 ++ op.reads s.publicInput ∧
    (eval H (attemptCode21 s k store)).2 = ⟨ns, .refused .queryExhausted⟩ := by
  dsimp only at hsem hcut heq hqex ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have h6eq := honestCode6_after_phase7_accepted s H store ns k sec ready sem
    hsec hacc hstore hsem hcut heq
  dsimp only at h6eq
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
        b.encodeC2 b.maskSum b.arith4 b.arith5)).2 = _ := congrArg Prod.snd h6eq
    rw [h62]
    dsimp only [finishCircle4]
    rw [heq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hqex]

/-- Full post-row-32 path (`op.cut = .success`): returns exact read list (including row 32 `rho`)
and `⟨ns, postQuery21 s c (assemble8 ⟨r4.2, some op⟩ op c.queries)⟩` for the unique public
challenge record `c` recovered by `challenges7`. -/
theorem attemptCode21_post_row32 {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ready : Ready)
    (sem : Semantic.Success)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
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
      (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2.equalPoints = false)
    (hsucc :
      let d := modelAttemptData s k store
      let b := backbone21 s
      let m := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
      let cols := b.arith4.columns (restrictMaterial4 m)
      let sc := (eval H (sumcheckCode b.arith4 cols m.semantic s.publicInput 10 0
        (initialCursor4 b.arith4 cols m.semantic))).2
      let circ := (eval H (circleCode b.arith4 cols s.publicInput sc.cursor)).2
      let pf := ExtraFrame.statement s.publicInput.pubBytes
      let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let m5 := restrictMaterial5 ⟨m, sc.cursor.alpha, circ.z0, circ.z1⟩
      (closedOpening6 b.arith5 m5 s.publicInput H d.variant circ.state
        (nonceId d.coins.1) ctx sec.saltSeed).cut = .success) :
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
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let m5 := restrictMaterial5 ⟨m, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
    let op := closedOpening6 b.arith5 m5 s.publicInput H d.variant circ.2.state
      (nonceId d.coins.1) ctx sec.saltSeed
    ∃ c : PublicChallenges7,
      challenges7 sem sc.2 circ.2 op = some c ∧
      (eval H (attemptCode21 s k store)).1 = r3.1 ++ sc.1 ++ circ.1 ++ op.reads s.publicInput ∧
      (eval H (attemptCode21 s k store)).2 =
        ⟨ns, postQuery21 s c (assemble8 ⟨finishCircle4 r3.2 sc.2 circ.2, some op⟩ op c.queries)⟩ := by
  dsimp only at hsem hcut heq hsucc ⊢
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  have h3 := honestCode3_after_prelude_accepted s H store ns k ready hacc hstore
  dsimp only at h3
  have h6eq := honestCode6_after_phase7_accepted s H store ns k sec ready sem
    hsec hacc hstore hsem hcut heq
  dsimp only at h6eq
  have h6 := attemptCode21_eq_honestCode6 s H store k
  dsimp only at h6
  have hrec := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  have hcomp := opening_success_complete10 b.arith5 _ s.publicInput H d.variant _
    (nonceId d.coins.1) _ sec.saltSeed hsucc
  obtain ⟨c, hc⟩ := complete_challenges10 sem _ _ _ hcomp
  refine ⟨c, hc, ?_, ?_⟩
  · rw [h6]
    change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = _
    rw [h6eq]
  · rw [h6]
    unfold finishAttempt21
    dsimp only
    rw [hrec, h3.2]
    dsimp only
    rw [hstore, hacc]
    dsimp only
    rw [hsem]
    have h62 : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum b.arith4 b.arith5)).2 = _ := congrArg Prod.snd h6eq
    rw [h62]
    dsimp only [finishCircle4]
    rw [heq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsucc, hc]

/-- The three post-query checks (`postQuery21`): explicit outcome classification. -/
theorem postQuery21_traceGuard_false {C D : Type} (s : CallInputs21 C D)
    (c : PublicChallenges7) (p : Publication) (htg : s.traceGuard c = false) :
    postQuery21 s c p = .refused .traceGuard := by
  simp only [postQuery21, htg, Bool.not_false, ↓reduceIte]

theorem postQuery21_guard4_false {C D : Type} (s : CallInputs21 C D)
    (c : PublicChallenges7) (p : Publication)
    (htg : s.traceGuard c = true) (hg4 : s.guard4 c = false) :
    postQuery21 s c p = .refused .guard4 := by
  simp only [postQuery21, htg, hg4, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

theorem postQuery21_publicCheck_false {C D : Type} (s : CallInputs21 C D)
    (c : PublicChallenges7) (p : Publication)
    (htg : s.traceGuard c = true) (hg4 : s.guard4 c = true) (hpub : s.publicCheck c = false) :
    postQuery21 s c p = .refused .publicCheck := by
  simp only [postQuery21, htg, hg4, hpub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem postQuery21_published {C D : Type} (s : CallInputs21 C D)
    (c : PublicChallenges7) (p : Publication)
    (htg : s.traceGuard c = true) (hg4 : s.guard4 c = true) (hpub : s.publicCheck c = true) :
    postQuery21 s c p = .published p := by
  simp only [postQuery21, htg, hg4, hpub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

#print axioms prelude_reads_mem_pf_bf
#print axioms honestCode6_after_phase7_accepted
#print axioms closedOpening6_reads_explicit
#print axioms attemptCode21_exit_query_exhausted
#print axioms attemptCode21_post_row32
#print axioms postQuery21_traceGuard_false
#print axioms postQuery21_guard4_false
#print axioms postQuery21_publicCheck_false
#print axioms postQuery21_published

end PTOP.R2L.Model
end
