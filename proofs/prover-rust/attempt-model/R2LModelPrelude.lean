import ComposeInterface21P

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace PTOP.R2L.Model
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin

/-! ## Model-side Phases 0–4: Prelude, Masks, Store Reservation, `d`-Stream, and Salts

Unfolds `attemptCode21 s k store` (for any `s : CallInputs21 C D`, including `withCoins50 s pc`)
through `preludeProgram14m` using `preludeCode_eval` (zero kernel reduction of `21345`, `4096`,
or `2^18`):
- Phase 0 (entropy `getSecrets`): early exits `entropyOS` and `entropyZero` (0 reads);
- Phase 1 (statement + precommit + store reservation): reads `reads H [pf, bf]`, early exit `reservation`;
- Phase 2 (mask stream `21345` at `pin3`): reads `reads H (mf :: m.trace)`, early exit `maskExhausted`;
- Phase 3 (`sourceSeed` + `bindingFrame` + `dSeed` + `d` stream `4096`): reads `reads H ([sf, af, df] ++ d.trace)`,
  early exit `dExhausted`;
- Phase 4 (C1 `0x71` and C2 `0xf1` salts): reads `saltsCode 0x71 ++ saltsCode 0xf1`, handing on `ready` and `ns`. -/

/-- The `AttemptData` seen by `attemptCode21 s k store`. -/
def modelAttemptData {C D : Type} (s : CallInputs21 C D) (k : Nat) (store : Store) : AttemptData :=
  attemptData7 (backbone21 s).data k store

/-- The fixed padding selected after `preludeProgram14m` at `(s, H, store, k)`. -/
def modelPad {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    Semantic.Padding :=
  let d := modelAttemptData s k store
  selectPadding14m s.fallbackPadding (padding21 s)
    (eval H (preludeProgram14m d s.publicInput)).2

/-- Exact factorization of `attemptCode21 s k store` into `honestCode6`
with the prelude-selected padding `modelPad`. -/
theorem attemptCode21_eq_honestCode6 {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) :
    let d := modelAttemptData s k store
    let b := backbone21 s
    let pad := modelPad s H store k
    let h6 := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)
    eval H (attemptCode21 s k store) =
      (h6.1, finishAttempt21 s d pad h6.1 h6.2) := by
  dsimp only [attemptCode21, modelAttemptData, modelPad]
  have hf := honestCode6_factor14m H (backbone21 s)
    (attemptData7 (backbone21 s).data k store)
    (selectPadding14m s.fallbackPadding (padding21 s)
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store)
        s.publicInput)).2)
  change eval H (honestCode6 _ () s.publicInput s.history s.helper _ _ _ _ _) = _ at hf
  rw [hf]
  simp only [eval_bind, record_eval, eval, List.append_nil]
  rfl

/-- Exact Phase 1–4 read-list definitions (at `pin3` mask count `21345`). -/
def modelPhase1Reads (x : Public) (variant : Fin 256) (H : Hash) (nonce : State) :
    List (Bytes × State) :=
  let pf := ExtraFrame.statement x.pubBytes
  let bf := ExtraFrame.precommit x.pubBytes variant (answer H pf) nonce
  reads H [pf, bf]

def modelPhase2Reads (H : Hash) (ctx : Context) (root : State) : List (Bytes × State) :=
  let mf := maskFrame ctx root
  let m := stream H false (answer H mf) 21345 initial
  reads H (mf :: m.trace)

def modelPhase3Reads (H : Hash) (ctx : Context) (root : State) : List (Bytes × State) :=
  let sf := sourceFrame ctx root
  let af := bindingFrame ctx
  let df := ExtraFrame.dSeed (answer H af) (answer H sf)
  let ds := stream H true (answer H df) 4096 initial
  reads H ([sf, af, df] ++ ds.trace)

def modelPhase4C1Reads (H : Hash) (ctx : Context) (saltSeed : State) : List (Bytes × State) :=
  (eval H (saltsCode ctx saltSeed 0x71 (List.range (2 ^ 18)))).1

def modelPhase4C2Reads (H : Hash) (ctx : Context) (saltSeed : State) : List (Bytes × State) :=
  (eval H (saltsCode ctx saltSeed 0xf1 (List.range (2 ^ 18)))).1

theorem reads_saltTrace_eq (H : Hash) (ctx : Context) (seed : State) (tag : Fin 256) :
    reads H (saltTrace H ctx seed tag) = (eval H (saltsCode ctx seed tag (List.range (2 ^ 18)))).1 := by
  unfold saltTrace
  generalize List.range (2 ^ 18) = is
  rw [saltsCode_eval]

/-- Stage 2+3 boundary regrouping: the emitted side's `reserveAndBuildMaterialProgram` includes
`sourceFrame` (`sf`) at the end of Stage 2, and `dSeedProgram` starts at `bindingFrame` (`af`). -/
theorem phase2_phase3_regroup_emitted (H : Hash) (ctx : Context) (root : State) :
    let mf := maskFrame ctx root
    let m := stream H false (answer H mf) 21345 initial
    let sf := sourceFrame ctx root
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) (answer H sf)
    let ds := stream H true (answer H df) 4096 initial
    modelPhase2Reads H ctx root ++ modelPhase3Reads H ctx root =
      (reads H (mf :: m.trace) ++ reads H [sf]) ++ reads H ([af, df] ++ ds.trace) := by
  dsimp only [modelPhase2Reads, modelPhase3Reads, reads]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]

private theorem reads_append (H : Hash) (xs ys : Trace) :
    reads H (xs ++ ys) = reads H xs ++ reads H ys := by
  simp only [reads, List.map_append]

private theorem reads_cons_append (H : Hash) (x : ExtraFrame) (xs ys : Trace) :
    reads H (x :: xs ++ ys) = reads H (x :: xs) ++ reads H ys := by
  simp only [reads, List.map_cons, List.map_append, List.cons_append]

/-- General prelude-rejected early exit of `attemptCode21`: whenever `preludeProgram14m` returns
`.Rejected why`, no further oracle reads occur and `attemptCode21` returns
`⟨p.store, preludeFailure21 why⟩`. -/
theorem attemptCode21_prelude_rejected {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (why : Rejection)
    (hrej : (eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)).2.outcome =
      .Rejected why) :
    let r := eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput)
    (eval H (attemptCode21 s k store)).1 = r.1 ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨r.2.store, preludeFailure21 why⟩ := by
  dsimp only
  let d := modelAttemptData s k store
  let b := backbone21 s
  let pad := modelPad s H store k
  let r := eval H (preludeProgram14m d s.publicInput)
  have h6 := attemptCode21_eq_honestCode6 s H store k
  dsimp only at h6
  have hpref : (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 =
      (r.2, none) := by
    unfold prefixExecution9
    rw [eval_bind]
    have hpre_eq : eval H (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder
        d.available d.store) = r := rfl
    rw [hpre_eq]
    dsimp only
    rw [hrej]
    rfl
  have h3 : eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r) =
      ([], call3 s.publicInput s.history (received r.1) r.2.trace.length
        ⟨d.coins, r.2.store, r.2.trace.map EEvent.read, .stopped (.prelude why)⟩) := by
    unfold afterPrelude314m
    dsimp only
    rw [hrej]
    rfl
  have hpre_rec : eval (received r.1) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins
      d.encoder d.available d.store) = r :=
    received_subprogram9 H (preludeProgram14m d s.publicInput)
      (preludeProgram14m d s.publicInput) (fun _ h => h)
  have hmat : prefixMaterial4 d s.publicInput r.1 s.helper pad b.encodeC2 b.maskSum = none := by
    unfold prefixMaterial4
    dsimp only
    rw [hpre_rec, hrej]
  have hq : eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5 r) =
      ([], ⟨⟨call3 s.publicInput s.history (received r.1) r.2.trace.length
        ⟨d.coins, r.2.store, r.2.trace.map EEvent.read, .stopped (.prelude why)⟩,
        none, none, .prefix⟩, none⟩) := by
    simp only [afterPrelude614m, eval_bind, record_eval, h3, List.append_nil]
    simp only [afterPrefix4, hmat, eval, List.append_nil, afterPrefix6, openingMaterial6]
  have h6eq : eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5) =
      (r.1, ⟨⟨call3 s.publicInput s.history (received r.1) r.2.trace.length
        ⟨d.coins, r.2.store, r.2.trace.map EEvent.read, .stopped (.prelude why)⟩,
        none, none, .prefix⟩, none⟩) := by
    have hf := honestCode6_factor14m H b d pad
    have hpub : b.publicInput = s.publicInput := rfl
    have hhist : b.history = s.history := rfl
    have hhelp : b.helper = s.helper := rfl
    rw [hpub, hhist, hhelp] at hf
    rw [hf]
    simp only [eval_bind, record_eval]
    have hr : eval H (preludeProgram14m d s.publicInput) = r := rfl
    rw [hr, hq, List.append_nil]
  have hrec := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  rw [h6]
  refine ⟨?_, ?_⟩
  · change (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = r.1
    rw [h6eq]
  · unfold finishAttempt21
    dsimp only
    have hpr : prefixRun7 d s.publicInput
        (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
          b.encodeC2 b.maskSum b.arith4 b.arith5)).1 s.helper pad b.encodeC2 b.maskSum =
        (r.2, none) := by
      rw [hrec, hpref]
    rw [hpr]
    dsimp only
    rw [hrej]

/-- Early exit 0: entropy failure (`getSecrets = .error os`). Zero oracle reads. -/
theorem attemptCode21_exit_entropy {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (os : Bool)
    (herr : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .error os) :
    (eval H (attemptCode21 s k store)).1 = [] ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨store, if os then .terminal .entropyOS else .terminal .entropyZero⟩ := by
  have hst : (modelAttemptData s k store).store = store := rfl
  have hp : eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput) =
      ([], ⟨.Rejected (if os then .entropyOS else .entropyZero), store, []⟩) := by
    unfold preludeProgram14m
    rw [preludeCode_eval]
    unfold prelude
    rw [herr, hst]
    rfl
  have h := attemptCode21_prelude_rejected s H store k
    (if os then .entropyOS else .entropyZero) (by rw [hp])
  rw [hp] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  cases os <;> rfl

/-- Early exit 1: store refusal (`reserve digest sec.nonce store = none`).
Reads `modelPhase1Reads = reads H [pf, bf]` and returns `⟨store, .terminal .reservation⟩`. -/
theorem attemptCode21_exit_reservation {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (sec : Secrets)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = none) :
    (eval H (attemptCode21 s k store)).1 =
      modelPhase1Reads s.publicInput s.variant H sec.nonce ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨store, .terminal .reservation⟩ := by
  have hvar : (modelAttemptData s k store).variant = s.variant := rfl
  have hst : (modelAttemptData s k store).store = store := rfl
  have hp : eval H (preludeProgram14m (modelAttemptData s k store) s.publicInput) =
      (modelPhase1Reads s.publicInput s.variant H sec.nonce,
       ⟨.Rejected .reservation, store,
        [ExtraFrame.statement s.publicInput.pubBytes,
         ExtraFrame.precommit s.publicInput.pubBytes s.variant
           (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce]⟩) := by
    unfold preludeProgram14m
    rw [preludeCode_eval]
    unfold prelude
    rw [hsec, hvar, hst]
    dsimp only
    rw [hres]
    rfl
  have h := attemptCode21_prelude_rejected s H store k .reservation (by rw [hp])
  rw [hp] at h
  exact h

/-- Early exit 2: mask-stream exhaustion (`stream H false (answer H mf) 21345 initial` returns `none`).
Reads `modelPhase1Reads ++ modelPhase2Reads` and returns `⟨ns, .refused .maskExhausted⟩`. -/
theorem attemptCode21_exit_mask_exhausted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = none) :
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    (eval H (attemptCode21 s k store)).1 =
      modelPhase1Reads s.publicInput s.variant H sec.nonce ++ modelPhase2Reads H ctx sec.root ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨ns, .refused .maskExhausted⟩ := by
  dsimp only at hm ⊢
  let d := modelAttemptData s k store
  have hvar : d.variant = s.variant := rfl
  have hst : d.store = store := rfl
  have hp :
      (eval H (preludeProgram14m d s.publicInput)).1 =
        modelPhase1Reads s.publicInput s.variant H sec.nonce ++
          modelPhase2Reads H
            ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
             answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
               (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
             sec.nonce⟩ sec.root ∧
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Rejected .maskExhausted ∧
      (eval H (preludeProgram14m d s.publicInput)).2.store = ns := by
    unfold preludeProgram14m
    rw [preludeCode_eval]
    unfold prelude
    rw [hsec, hvar, hst]
    dsimp only
    rw [hres]
    dsimp only
    unfold material
    dsimp only
    rw [hm]
    simp only [reads_append, modelPhase1Reads, modelPhase2Reads, finiteResult, finiteOutcome,
      and_self]
  have h := attemptCode21_prelude_rejected s H store k .maskExhausted hp.2.1
  exact ⟨h.1.trans hp.1, by rw [h.2, hp.2.2]; rfl⟩

/-- Early exit 3: `d`-stream exhaustion (`stream H true (answer H df) 4096 initial` returns `none`).
Reads `modelPhase1Reads ++ modelPhase2Reads ++ modelPhase3Reads` and returns `⟨ns, .refused .dExhausted⟩`. -/
theorem attemptCode21_exit_d_exhausted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store ns : Store) (k : Nat) (sec : Secrets) (ms : List Nat)
    (hsec : getSecrets (modelAttemptData s k store).coins
      (modelAttemptData s k store).available = .ok sec)
    (hres : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce store = some ns)
    (hm : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd : let pf := ExtraFrame.statement s.publicInput.pubBytes
          let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
          let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
          let sf := sourceFrame ctx sec.root
          let af := bindingFrame ctx
          let df := ExtraFrame.dSeed (answer H af) (answer H sf)
          (stream H true (answer H df) 4096 initial).value = none) :
    let pf := ExtraFrame.statement s.publicInput.pubBytes
    let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    (eval H (attemptCode21 s k store)).1 =
      modelPhase1Reads s.publicInput s.variant H sec.nonce ++
        modelPhase2Reads H ctx sec.root ++ modelPhase3Reads H ctx sec.root ∧
    (eval H (attemptCode21 s k store)).2 =
      ⟨ns, .refused .dExhausted⟩ := by
  dsimp only at hm hd ⊢
  let d := modelAttemptData s k store
  have hvar : d.variant = s.variant := rfl
  have hst : d.store = store := rfl
  have hp :
      let ctx : Context :=
        ⟨answer H (ExtraFrame.statement s.publicInput.pubBytes),
         answer H (ExtraFrame.precommit s.publicInput.pubBytes s.variant
           (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce),
         sec.nonce⟩
      (eval H (preludeProgram14m d s.publicInput)).1 =
        modelPhase1Reads s.publicInput s.variant H sec.nonce ++
          modelPhase2Reads H ctx sec.root ++ modelPhase3Reads H ctx sec.root ∧
      (eval H (preludeProgram14m d s.publicInput)).2.outcome = .Rejected .dExhausted ∧
      (eval H (preludeProgram14m d s.publicInput)).2.store = ns := by
    dsimp only
    unfold preludeProgram14m
    rw [preludeCode_eval]
    unfold prelude
    rw [hsec, hvar, hst]
    dsimp only
    rw [hres]
    dsimp only
    unfold material
    dsimp only
    rw [hm]
    dsimp only
    rw [hd]
    simp only [reads_append, reads_cons_append, modelPhase1Reads, modelPhase2Reads,
      modelPhase3Reads, finiteResult, finiteOutcome, List.append_assoc, and_self]
  dsimp only at hp
  have h := attemptCode21_prelude_rejected s H store k .dExhausted hp.2.1
  exact ⟨h.1.trans hp.1, by rw [h.2, hp.2.2]; rfl⟩

#print axioms attemptCode21_eq_honestCode6
#print axioms attemptCode21_exit_entropy
#print axioms attemptCode21_exit_reservation
#print axioms attemptCode21_exit_mask_exhausted
#print axioms attemptCode21_exit_d_exhausted
#print axioms phase2_phase3_regroup_emitted

end PTOP.R2L.Model
end
