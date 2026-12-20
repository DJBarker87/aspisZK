import E2EExactAllocJoinMid
import R2LRepairJoinTarget

/-!
# E2EExactAllocJoin — Exact-Size Join Branches & Target (`emittedRetryReplyAndStore_eq_model_quick_allSlots_exact`)

Re-proves `post_stage4_join_quick_allSlots_exact`, `attempt_outcome_target_quick_allSlots_exact`,
and `emittedRetryReplyAndStore_eq_model_quick_allSlots_exact` under
`NativeAllocationSuccess Stage57ExactAllocRequirements` and
`NativeAllocationSuccess Stage8ExactAllocRequirements`.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace AspisE2E.ExactAlloc

open scoped BigOperators Classical
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PVSim.Causal PVSim.ConsumerBridge
open PTOP PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.R2L.Repair PTOP.Satisfier PTOP.Satisfier.Native
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.Asm hiding sourceState oracleDigest
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62 V1Close

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

private abbrev Wire := ManySpend.AttSampler.Wire

section JoinBranchesExact

private theorem withCoins50_publicCheck_fields {C D : Type} (s : CallInputs21 C D)
    (dec : PublicChallenges7 → Bool) (pc : PC50) :
    let s' := withCoins50 { s with publicCheck := dec } pc
    s'.publicInput = s.publicInput ∧
    s'.variant = s.variant ∧
    s'.padding = s.padding ∧
    s'.helper = s.helper ∧
    s'.history = s.history ∧
    s'.traceGuard = s.traceGuard ∧
    s'.guard4 = s.guard4 ∧
    s'.publicCheck = dec ∧
    (backbone21 s').encodeC2 = (backbone21 s).encodeC2 ∧
    (backbone21 s').maskSum = (backbone21 s).maskSum ∧
    (backbone21 s').arith4 = (backbone21 s).arith4 ∧
    (backbone21 s').arith5 = (backbone21 s).arith5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem restrictReady_idem (r : Ready) :
    restrictReady (restrictReady r) = restrictReady r := by
  cases r
  simp only [restrictReady, restrictReadyN]
  congr 1 <;> funext i <;> by_cases h : i < 2 ^ 18 <;> simp only [h, ↓reduceIte]

private theorem restrictMaterial4_idem (m : Material4) :
    restrictMaterial4 (restrictMaterial4 m) = restrictMaterial4 m := by
  cases m
  simp only [restrictMaterial4, restrictReady_idem]

private theorem restrictMaterial5_idem (m : Material5) :
    restrictMaterial5 (restrictMaterial5 m) = restrictMaterial5 m := by
  cases m
  simp only [restrictMaterial5, restrictMaterial4_idem]

private theorem restrictMaterial5_restrictMaterial4 (m : Material4) (alpha : List Q4)
    (z0 z1 : Circle4) :
    restrictMaterial5 ⟨restrictMaterial4 m, alpha, z0, z1⟩ =
      restrictMaterial5 ⟨m, alpha, z0, z1⟩ := by
  simp only [restrictMaterial5, restrictMaterial4_idem]

private theorem closedOpening6_restrictMaterial5 {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (variant : Fin 256) (semanticState : State) (attempt : Nat)
    (ctx : Context) (seed : State) :
    closedOpening6 a (restrictMaterial5 m) x H variant semanticState attempt ctx seed =
      closedOpening6 a m x H variant semanticState attempt ctx seed := by
  unfold closedOpening6
  rw [restrictMaterial5_idem]

private theorem sumcheck_cut_none_alpha_len {C : Type} (a : Arith4 C) (cols : C)
    (sem : Semantic.Success) (x : Public) (H : Hash) :
    ∀ (n r : Nat) (cur : Cursor4),
      n + r = 10 → cur.alpha.length = r →
      (eval H (sumcheckCode a cols sem x n r cur)).2.cut = none →
      (eval H (sumcheckCode a cols sem x n r cur)).2.cursor.alpha.length = 10 := by
  intro n
  induction n with
  | zero =>
    intro r cur hnr hl _
    simp only [sumcheckCode, eval]
    omega
  | succ m ih =>
    intro r cur hnr hl hct
    unfold sumcheckCode at hct ⊢
    dsimp only at hct ⊢
    by_cases hb : a.boundaryOk (roundPolynomial4 a cols cur r) cur.running = true
    · rw [ite_eq_left hb] at hct ⊢
      simp only [eval_bind, rowCode4_eval] at hct ⊢
      set z := rowAnswers4 x H cur.state (15 + r) 2 (a.encodeRound (roundPolynomial4 a cols cur r)).1
      by_cases he : a.extraMaskOk r (cur.alpha ++ [z.challenge]) = true
      · rw [ite_eq_left he] at hct ⊢
        simp only [eval_bind, eval] at hct ⊢
        exact ih (r + 1) _ (by omega) (by simp [acceptedRound4, challenged4, hl])
          (by simpa [prepend4] using hct)
      · rw [ite_eq_right he] at hct; simp [eval] at hct
    · rw [ite_eq_right hb] at hct; simp [eval] at hct

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  treeCode Semantic.tree semanticCode Semantic.rows lastState3
  PModel.foldRow Semantic.root PModel.closed Semantic.treeClosed
  sumcheckCode circleCode closedOpening6

/-- Pure symbolic congruence for `honestCode3_val_eq_call3` on an abstract `s' : CallInputs21 C D`,
avoiding any `let`-mismatch inside `eval H (honestCode3 ...)` in the kernel. -/
private theorem honestCode3_val_eq_call3_parts {C D : Type} (s' : CallInputs21 C D)
    (pub : Public) (hist : History) (helper : Semantic.Helper) (pad : Padding)
    (enc2 : Semantic.EncodeC2) (msum : Semantic.MaskSum)
    (H H_call : Hash) (store ns : Store) (k : Nat) (ready : Ready)
    (pre : Trace) (semStart : State) (prior : List EEvent)
    (hpub : s'.publicInput = pub) (hhist : s'.history = hist)
    (hhelper : s'.helper = helper) (hpad : modelPad s' H store k = pad)
    (henc2 : (backbone21 s').encodeC2 = enc2) (hmsum : (backbone21 s').maskSum = msum)
    (hH_call : H_call = received (eval H (preludeProgram14m (modelAttemptData s' k store) pub)).1)
    (hpre : pre = (eval H (preludeProgram14m (modelAttemptData s' k store) pub)).2.trace)
    (hsemStart : semStart = lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k store).coins.1) ready) 18)).2)
    (hprior : prior = pre.map EEvent.read ++ (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k store).coins.1) ready) 18)).2.events.map (fun e => .structured (relocate pre.length e)))
    (hacc : (eval H (preludeProgram14m (modelAttemptData s' k store) s'.publicInput)).2.outcome = .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s' k store) s'.publicInput)).2.store = ns) :
    (eval H (honestCode3 (fun _ : Unit => modelAttemptData s' k store) ()
      s'.publicInput s'.history s'.helper (modelPad s' H store k)
      (backbone21 s').encodeC2 (backbone21 s').maskSum)).2 =
      call3 pub hist H_call pre.length
        (eval H (semanticCode pub (nonceId (modelAttemptData s' k store).coins.1)
          (modelAttemptData s' k store).coins ns ready semStart prior helper
          (Semantic.applyPadding pad) enc2 msum)).2 := by
  subst hpub hhist hhelper hpad henc2 hmsum hH_call hpre hsemStart hprior
  exact honestCode3_val_eq_call3 s' H store ns k ready hacc hstore

/-- Pure symbolic transport of `semanticCode.outcome` across `s'` vs `s` fields (zero kernel unfolding). -/
private theorem semanticCode_outcome_transport {C D : Type} (s' : CallInputs21 C D)
    (pub : Public) (helper : Semantic.Helper) (pad : Padding)
    (enc2 : Semantic.EncodeC2) (msum : Semantic.MaskSum)
    (H : Hash) (store ns : Store) (k : Nat) (ready : Ready)
    (hpub : s'.publicInput = pub) (hhelper : s'.helper = helper)
    (hpad : modelPad s' H store k = pad)
    (henc2 : (backbone21 s').encodeC2 = enc2) (hmsum : (backbone21 s').maskSum = msum)
    {out : Semantic.Outcome}
    (h :
      let d := modelAttemptData s' k store
      let r := eval H (preludeProgram14m d pub)
      let tree := eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode pub (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior helper (Semantic.applyPadding pad) enc2 msum)).2.outcome = out) :
    let d := modelAttemptData s' k store
    let b := backbone21 s'
    let pad' := modelPad s' H store k
    let r := eval H (preludeProgram14m d s'.publicInput)
    let tree := eval H (treeCode s'.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)
    let prior := r.2.trace.map EEvent.read ++
      tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
    (eval H (semanticCode s'.publicInput (nonceId d.coins.1) d.coins ns ready
      (lastState3 tree.2) prior s'.helper (Semantic.applyPadding pad') b.encodeC2 b.maskSum)).2.outcome = out := by
  subst hpub hhelper hpad henc2 hmsum
  exact h

/-! ## 2. Modular Stage 8 Post-Opening Dispatch (abstracted over `s'`, `a4`, `a5`, `jcall_mod`) -/

private theorem post_stage8_opening_dispatch {C D : Type}
    (s' : CallInputs21 C D)
    (pub : Public)
    (fatal : Terminal21 → verifier.Error)
    (H : Hash) (store ns w14_store1 : Store) (k : Fin 8)
    (sec : Secrets) (ready : Ready) (semSucc : Semantic.Success)
    (a4 : Arith4 C) (a5 : Arith5 D)
    (hst1 : w14_store1 = ns)
    (hs'_pub : s'.publicInput = pub)
    (hs'_var : s'.variant = 2)
    (hs'_tg : s'.traceGuard = realModelTraceGuard)
    (hs'_g4 : s'.guard4 = realModelGuard4)
    (hs'_pc : s'.publicCheck = realModelNonDegenerateCheck)
    (ha4_eq : (backbone21 s').arith4 = a4)
    (ha5_eq : (backbone21 s').arith5 = a5)
    (hsec' : getSecrets (modelAttemptData s' k.val store).coins
      (modelAttemptData s' k.val store).available = .ok sec)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.outcome =
      .Accepted ready)
    (hstore : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.store = ns)
    (hsem_mod :
      let d := modelAttemptData s' k.val store
      let b := backbone21 s'
      let pad := modelPad s' H store k.val
      let r := eval H (preludeProgram14m d s'.publicInput)
      let tree := eval H (treeCode s'.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)
      let prior := r.2.trace.map EEvent.read ++
        tree.2.events.map (fun e => .structured (relocate r.2.trace.length e))
      (eval H (semanticCode s'.publicInput (nonceId d.coins.1) d.coins ns ready
        (lastState3 tree.2) prior s'.helper (Semantic.applyPadding pad) b.encodeC2 b.maskSum)).2.outcome =
        .success semSucc)
    (hcut_mod :
      let d := modelAttemptData s' k.val store
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols := a4.columns (restrictMaterial4 m4)
      (eval H (sumcheckCode a4 cols semSucc pub 10 0
        (initialCursor4 a4 cols semSucc))).2.cut = none)
    (heqp_mod :
      let d := modelAttemptData s' k.val store
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols := a4.columns (restrictMaterial4 m4)
      let sc := (eval H (sumcheckCode a4 cols semSucc pub 10 0
        (initialCursor4 a4 cols semSucc))).2
      (eval H (circleCode a4 cols pub sc.cursor)).2.equalPoints = false)
    (jcall_mod : JointCall SRun)
    (hr3_eq : (eval H (honestCode3 (fun _ : Unit => modelAttemptData s' k.val store) ()
      s'.publicInput s'.history s'.helper (modelPad s' H store k.val)
      (backbone21 s').encodeC2 (backbone21 s').maskSum)).2 = jcall_mod)
    (hcut_cases :
      let d := modelAttemptData s' k.val store
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols := a4.columns (restrictMaterial4 m4)
      let sc := (eval H (sumcheckCode a4 cols semSucc pub 10 0
        (initialCursor4 a4 cols semSucc))).2
      let circ := (eval H (circleCode a4 cols pub sc.cursor)).2
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let m5 : Material5 := ⟨m4, sc.cursor.alpha, circ.z0, circ.z1⟩
      let op := closedOpening6 a5 m5 pub H 2 circ.state (nonceId d.coins.1) ctx sec.saltSeed
      op.cut = .queryExhausted ∨ op.cut = .success) :
    let d := modelAttemptData s' k.val store
    let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
    let cols := a4.columns (restrictMaterial4 m4)
    let sc := (eval H (sumcheckCode a4 cols semSucc pub 10 0
      (initialCursor4 a4 cols semSucc))).2
    let circ := (eval H (circleCode a4 cols pub sc.cursor)).2
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let m5 : Material5 := ⟨m4, sc.cursor.alpha, circ.z0, circ.z1⟩
    let op := closedOpening6 a5 m5 pub H 2 circ.state (nonceId d.coins.1) ctx sec.saltSeed
    let r4_mod := finishCircle4 jcall_mod sc circ
    let o : Result6 := ⟨r4_mod, some op⟩
    Aeneas.Std.bind
      (match op.cut with
      | .queryExhausted => ok (core.result.Result.Err verifier.Error.Rejected, ())
      | .success =>
        match challenges7 m5.material.semantic sc circ op with
        | none => ok (core.result.Result.Err verifier.Error.Rejected, ())
        | some ch =>
          if !realModelTraceGuard ch then ok (core.result.Result.Err verifier.Error.Rejected, ())
          else if !realModelGuard4 ch then ok (core.result.Result.Err verifier.Error.Rejected, ())
          else if realModelNonDegenerateCheck ch then
            ok (core.result.Result.Ok (compactPayload (assemble8 o op ch.queries)).1, ())
          else ok (core.result.Result.Err verifier.Error.Rejected, ())
      | _ => ok (core.result.Result.Err verifier.Error.Rejected, ()))
      (fun out =>
        (eval H (match out.1 with
          | core.result.Result.Err e => .done (ok (.Err e, w14_store1, out.2))
          | core.result.Result.Ok val9 =>
            .done (ok (.Ok (val9,
              { c1_columns_inactive_balanced := 16#usize,
                mask_only_columns_inactive_balanced := 10#usize,
                d_inactive_balanced := true,
                g_inactive_balanced := true,
                h1_padding_inactive_balanced := true,
                h1_total_balanced := true }), w14_store1, out.2)))).2) =
      attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
        (eval H (attemptCode21 s' k.val store)).2 := by
  dsimp only at hsem_mod hcut_mod heqp_mod hcut_cases ⊢
  set b := backbone21 s'
  have hd_var : (modelAttemptData s' k.val store).variant = 2 := hs'_var
  set m4 : Material4 := ⟨pub, 2, (modelAttemptData s' k.val store).witness, ready, semSucc⟩
  set m4_s : Material4 := ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩
  have hm4_eq : m4_s = m4 := by simp only [m4_s, m4, hs'_pub, hd_var]
  have hrm4_sem : (restrictMaterial4 m4).semantic = semSucc := rfl
  set cols := a4.columns (restrictMaterial4 m4)
  set sc := (eval H (sumcheckCode a4 cols semSucc pub 10 0
    (initialCursor4 a4 cols semSucc))).2
  set circ := (eval H (circleCode a4 cols pub sc.cursor)).2
  set pf := ExtraFrame.statement pub.pubBytes
  set bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
  set ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
  set m5 : Material5 := ⟨m4, sc.cursor.alpha, circ.z0, circ.z1⟩
  set op := closedOpening6 a5 m5 pub H 2 circ.state (nonceId (modelAttemptData s' k.val store).coins.1) ctx sec.saltSeed
  set r4_mod := finishCircle4 jcall_mod sc circ
  set o : Result6 := ⟨r4_mod, some op⟩
  have hcut_r :
      (eval H (sumcheckCode b.arith4 (b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s)))
        (restrictMaterial4 m4_s).semantic s'.publicInput 10 0
        (initialCursor4 b.arith4 (b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s)))
          (restrictMaterial4 m4_s).semantic))).2.cut = none := by
    rw [hm4_eq, restrictMaterial4_idem, hrm4_sem, ha4_eq, hs'_pub]; exact hcut_mod
  have heqp_r :
      let cols' := b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s))
      let sc' := (eval H (sumcheckCode b.arith4 cols' (restrictMaterial4 m4_s).semantic
        s'.publicInput 10 0 (initialCursor4 b.arith4 cols' (restrictMaterial4 m4_s).semantic))).2
      (eval H (circleCode b.arith4 cols' s'.publicInput sc'.cursor)).2.equalPoints = false := by
    dsimp only
    rw [hm4_eq, restrictMaterial4_idem, hrm4_sem, ha4_eq, hs'_pub]; exact heqp_mod
  have hop_eq :
      let cols' := b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s))
      let sc' := (eval H (sumcheckCode b.arith4 cols' (restrictMaterial4 m4_s).semantic
        s'.publicInput 10 0 (initialCursor4 b.arith4 cols' (restrictMaterial4 m4_s).semantic))).2
      let circ' := (eval H (circleCode b.arith4 cols' s'.publicInput sc'.cursor)).2
      let pf' := ExtraFrame.statement s'.publicInput.pubBytes
      let bf' := ExtraFrame.precommit s'.publicInput.pubBytes s'.variant (answer H pf') sec.nonce
      let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
      let m5' := restrictMaterial5 ⟨restrictMaterial4 m4_s, sc'.cursor.alpha, circ'.z0, circ'.z1⟩
      closedOpening6 b.arith5 m5' s'.publicInput H (modelAttemptData s' k.val store).variant circ'.state
        (nonceId (modelAttemptData s' k.val store).coins.1) ctx' sec.saltSeed = op := by
    dsimp only
    rw [hm4_eq, restrictMaterial4_idem, hrm4_sem, restrictMaterial5_restrictMaterial4,
      closedOpening6_restrictMaterial5, ha4_eq, ha5_eq, hs'_pub, hd_var, hs'_var]
  rcases hcut_cases with hqex | hsucc
  · rw [hqex, bind_ok]
    simp only [eval, hst1]
    have hqex_r :
        let cols' := b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s))
        let sc' := (eval H (sumcheckCode b.arith4 cols' (restrictMaterial4 m4_s).semantic
          s'.publicInput 10 0 (initialCursor4 b.arith4 cols' (restrictMaterial4 m4_s).semantic))).2
        let circ' := (eval H (circleCode b.arith4 cols' s'.publicInput sc'.cursor)).2
        let pf' := ExtraFrame.statement s'.publicInput.pubBytes
        let bf' := ExtraFrame.precommit s'.publicInput.pubBytes s'.variant (answer H pf') sec.nonce
        let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
        let m5' := restrictMaterial5 ⟨restrictMaterial4 m4_s, sc'.cursor.alpha, circ'.z0, circ'.z1⟩
        (closedOpening6 b.arith5 m5' s'.publicInput H (modelAttemptData s' k.val store).variant circ'.state
          (nonceId (modelAttemptData s' k.val store).coins.1) ctx' sec.saltSeed).cut = .queryExhausted := by
      dsimp only; rw [hop_eq]; exact hqex
    have hmod := (attemptCode21_exit_query_exhausted s' H store ns k.val sec ready semSucc
      hsec' hacc hstore hsem_mod hcut_r heqp_r hqex_r).2
    rw [hmod]
    rfl
  · have hsucc_r :
        let cols' := b.arith4.columns (restrictMaterial4 (restrictMaterial4 m4_s))
        let sc' := (eval H (sumcheckCode b.arith4 cols' (restrictMaterial4 m4_s).semantic
          s'.publicInput 10 0 (initialCursor4 b.arith4 cols' (restrictMaterial4 m4_s).semantic))).2
        let circ' := (eval H (circleCode b.arith4 cols' s'.publicInput sc'.cursor)).2
        let pf' := ExtraFrame.statement s'.publicInput.pubBytes
        let bf' := ExtraFrame.precommit s'.publicInput.pubBytes s'.variant (answer H pf') sec.nonce
        let ctx' : Context := ⟨answer H pf', answer H bf', sec.nonce⟩
        let m5' := restrictMaterial5 ⟨restrictMaterial4 m4_s, sc'.cursor.alpha, circ'.z0, circ'.z1⟩
        (closedOpening6 b.arith5 m5' s'.publicInput H (modelAttemptData s' k.val store).variant circ'.state
          (nonceId (modelAttemptData s' k.val store).coins.1) ctx' sec.saltSeed).cut = .success := by
      dsimp only; rw [hop_eq]; exact hsucc
    obtain ⟨ch, hch, _, hmod⟩ := attemptCode21_post_row32 s' H store ns k.val sec ready semSucc
      hsec' hacc hstore hsem_mod hcut_r heqp_r hsucc_r
    rw [hs'_pub, hd_var, restrictMaterial4_idem, hrm4_sem, restrictMaterial5_restrictMaterial4,
      closedOpening6_restrictMaterial5, ha4_eq, ha5_eq, hs'_var] at hch hmod
    have hch_eq : challenges7 m5.material.semantic sc circ op = some ch := hch
    rw [hsucc, hch_eq]
    cases htg_v : realModelTraceGuard ch with
    | false =>
      simp only [htg_v, Bool.not_false, ↓reduceIte, bind_ok, eval, hst1]
      rw [hmod, postQuery21_traceGuard_false s' ch _ (by rw [hs'_tg, htg_v])]
      rfl
    | true =>
      cases hg4_v : realModelGuard4 ch with
      | false =>
        simp only [htg_v, hg4_v, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          bind_ok, eval, hst1]
        rw [hmod, postQuery21_guard4_false s' ch _ (by rw [hs'_tg, htg_v]) (by rw [hs'_g4, hg4_v])]
        rfl
      | true =>
        cases hnd_v : realModelNonDegenerateCheck ch with
        | false =>
          simp only [htg_v, hg4_v, hnd_v, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            bind_ok, eval, hst1]
          rw [hmod, postQuery21_publicCheck_false s' ch _ (by rw [hs'_tg, htg_v])
            (by rw [hs'_g4, hg4_v]) (by rw [hs'_pc, hnd_v])]
          rfl
        | true =>
          simp only [htg_v, hg4_v, hnd_v, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            bind_ok, eval, hst1]
          rw [hmod, postQuery21_published s' ch _ (by rw [hs'_tg, htg_v])
            (by rw [hs'_g4, hg4_v]) (by rw [hs'_pc, hnd_v])]
          rw [hs'_pub] at hr3_eq
          rw [hr3_eq]
          rfl

/-! ## 3. Modular Stage 8 Accepted Branch (FREE `s'`, ZERO `set d`/`tree1`/`semStart`/`prior`!) -/

private theorem post_stage4_branch_accepted_exact
    (L : JoinRowsExact) (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8)
    (s' : CallInputs21 (ArithmeticColumns23 PTOP.Satisfier.F) (Columns PTOP.Satisfier.F 10))
    (hs'_def : s' = withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc)
    (attempt : StateOnlyAttemptSecrets) (sec : Secrets) (ms ds : List Nat)
    (w14 : Stage1To4SuccessWitness st c.payment c.compiled H attempt sec.nonce store)
    (built : host_semantic.BuiltSemantics Hash) (backend2 : prover.Backend Hash)
    (semSucc : Semantic.Success)
    (hst1 : w14.store1 = ns)
    (hdom_vals : DomainValuesOk w14.domain)
    (hdom_lv_ok : PTOP.R2L.X8.DomainLevelsOk w14.domain)
    (hA : RowAligned c (readyOfRow c realModelGuard4 k.val store H sec ms ds)
      w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0)
    (hbind_eq :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      w14.reserved.precommit_binding = sourceState (answer H bf))
    (hnonce_eq : w14.reserved.mask_nonce = sourceState sec.nonce)
    (hrctx_eq :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      w14.reserved.reserved_context = timedSourceContext (sourceState (answer H pf)) (sourceState sec.nonce))
    (hsalt_eq : w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hsec' : getSecrets (modelAttemptData s' k.val store).coins (modelAttemptData s' k.val store).available = .ok sec)
    (hacc : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.outcome =
        .Accepted (readyOfRow c realModelGuard4 k.val store H sec ms ds))
    (hstore : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.store = ns)
    (hpad_eq : modelPad s' H store k.val =
      (rowOf c realModelGuard4).padding (restrictReady21 (readyOfRow c realModelGuard4 k.val store H sec ms ds)))
    (hsem_eq :
      let s := rowOf c realModelGuard4
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
      let pad := s.padding (restrictReady21 ready)
      let d := modelAttemptData s' k.val store
      let r_pre := eval H (preludeProgram14m d pub)
      let pre := r_pre.2.trace
      let tree1 := (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
      let semStart := lastState3 tree1
      let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
      eval H (semanticCode pub (nonceId d.coins.1) d.coins ns ready semStart prior
        s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum) =
      eval H (semanticCode pub (nonceId d.coins.1) d.coins ns ready semStart prior
        (s57HelperExact c.payment c.compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 w14.domain w14.messages0 w14.g_arr)
        (s57MaskSum w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr)))
    (hsem_em :
      let s := rowOf c realModelGuard4
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
      let pad := s.padding (restrictReady21 ready)
      let d := modelAttemptData s' k.val store
      let r_pre := eval H (preludeProgram14m d pub)
      let pre := r_pre.2.trace
      let tree1 := (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
      let semStart := lastState3 tree1
      let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
      (eval H (semanticCode pub (nonceId d.coins.1) d.coins ns ready semStart prior
        (s57HelperExact c.payment c.compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 w14.domain w14.messages0 w14.g_arr)
        (s57MaskSum w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr))).2.outcome = .success semSucc)
    (hcut_em :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
      let d := modelAttemptData s' k.val store
      let a4 := s57Arith4 c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols4 := a4.columns (restrictMaterial4 m4)
      (eval H (sumcheckCode a4 cols4 semSucc pub 10 0 (initialCursor4 a4 cols4 semSucc))).2.cut = none)
    (heqp_em :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
      let d := modelAttemptData s' k.val store
      let a4 := s57Arith4 c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols4 := a4.columns (restrictMaterial4 m4)
      let sc := eval H (sumcheckCode a4 cols4 semSucc pub 10 0 (initialCursor4 a4 cols4 semSucc))
      (eval H (circleCode a4 cols4 pub sc.2.cursor)).2.equalPoints = false)
    (hhandoff_all :
      let s := rowOf c realModelGuard4
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
      let pad := s.padding (restrictReady21 ready)
      let d := modelAttemptData s' k.val store
      let r_pre := eval H (preludeProgram14m d pub)
      let pre := r_pre.2.trace
      let H_call := received r_pre.1
      let tree1 := (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
      let semStart := lastState3 tree1
      let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
      let semRun_em := (eval H (semanticCode pub (nonceId d.coins.1) d.coins ns ready semStart prior
        (s57HelperExact c.payment c.compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 w14.domain w14.messages0 w14.g_arr)
        (s57MaskSum w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr))).2
      let jcall_em := call3 pub s.history H_call pre.length semRun_em
      let a4 := s57Arith4 c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
      let m4 : Material4 := ⟨pub, 2, d.witness, ready, semSucc⟩
      let cols4 := a4.columns (restrictMaterial4 m4)
      let sc := eval H (sumcheckCode a4 cols4 semSucc pub 10 0 (initialCursor4 a4 cols4 semSucc))
      let circ := eval H (circleCode a4 cols4 pub sc.2.cursor)
      let r4 := finishCircle4 jcall_em sc.2 circ.2
      let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
      let columnsModel := s57ColumnsModel w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr semSucc.helper
      ∀ opOpt : Option OpeningResult6,
        let o : Result6 := ⟨r4, opOpt⟩
        let c2Root := rootData8 o.priorResult.priorCall.privateRun.events .C2
        let payload := s57SemanticPayloadOf c2Root (s57PriorRecords o)
        Stage5To7HandoffValues built backend2 m5 circ.2.state o columnsModel payload)
    (hdom_eq : backend2.domain = w14.domain)
    (hc1_words : ∀ cc, backend2.c1 = some cc → ∀ w ∈ cc.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20)
    (hc2_words : ∀ cc, backend2.c2 = some cc → ∀ w ∈ cc.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) :
    let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    Aeneas.Std.bind
      (prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst
        (I3.publicOf32 c.payment c.compiled) transport.Variant.S2 H backend2 built
        (w14.reserved, timedSourceContext (sourceState (answer H pf)) (sourceState sec.nonce)) ())
      (fun p16 =>
        (eval H (match p16.1 with
          | .Err e => .done (ok (.Err e, w14.store1, p16.2))
          | .Ok val9 =>
            .done (ok (.Ok (val9,
              { c1_columns_inactive_balanced := 16#usize,
                mask_only_columns_inactive_balanced := 10#usize,
                d_inactive_balanced := true,
                g_inactive_balanced := true,
                h1_padding_inactive_balanced := true,
                h1_total_balanced := true }), w14.store1, p16.2)))).2) =
      attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
        (eval H (attemptCode21 s' k.val store)).2 := by
  dsimp only at hbind_eq hrctx_eq hsem_eq hsem_em hcut_em heqp_em hhandoff_all ⊢
  set s := rowOf c realModelGuard4
  set pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
  obtain ⟨hf_pub, hf_var, _, hf_helper, hf_hist, hf_tg, hf_g4, hf_pc,
    hf_enc2, hf_msum, hf_arith4, hf_arith5⟩ :=
    withCoins50_publicCheck_fields s realModelNonDegenerateCheck pc
  have hs'_pub : s'.publicInput = pub := by rw [hs'_def]; exact hf_pub.trans (rowOf_publicInput c realModelGuard4)
  have hs'_var : s'.variant = 2 := by rw [hs'_def]; exact hf_var.trans (rowOf_variant c realModelGuard4)
  have hs'_helper : s'.helper = s.helper := by rw [hs'_def]; exact hf_helper
  have hs'_hist : s'.history = s.history := by rw [hs'_def]; exact hf_hist
  have hs'_tg : s'.traceGuard = realModelTraceGuard := by
    rw [hs'_def]; exact hf_tg.trans ((rowOf_traceGuard c realModelGuard4).trans htg)
  have hs'_g4 : s'.guard4 = realModelGuard4 := by
    rw [hs'_def]; exact hf_g4.trans (rowOf_guard4 c realModelGuard4)
  have hs'_pc : s'.publicCheck = realModelNonDegenerateCheck := by rw [hs'_def]; exact hf_pc
  have hs'_enc2 : (backbone21 s').encodeC2 = (backbone21 s).encodeC2 := by rw [hs'_def]; exact hf_enc2
  have hs'_msum : (backbone21 s').maskSum = (backbone21 s).maskSum := by rw [hs'_def]; exact hf_msum
  have hs'_arith4 : (backbone21 s').arith4 = (backbone21 s).arith4 := by rw [hs'_def]; exact hf_arith4
  have hs'_arith5 : (backbone21 s').arith5 = (backbone21 s).arith5 := by rw [hs'_def]; exact hf_arith5
  set pf := ExtraFrame.statement pub.pubBytes
  set bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
  set ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
  set ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
  set pad := s.padding (restrictReady21 ready)
  have hsem_mod :
      (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
        (modelAttemptData s' k.val store).coins ns ready
        (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
        ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
          (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
            (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
        s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome =
      .success semSucc := by
    rw [hsem_eq]; exact hsem_em
  set m4 : Material4 := ⟨pub, 2, (modelAttemptData s' k.val store).witness, ready, semSucc⟩
  have hst7 := s57_stage7_eq_row_exact L c realModelGuard4 returned ready
    w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0 hA
    pub H (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
    (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
    ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
      (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
        (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
    (backbone21 s).encodeC2 (backbone21 s).maskSum semSucc hsem_mod m4 rfl rfl pub H
  set a4_em := s57Arith4 c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
  set cols_em := a4_em.columns (restrictMaterial4 m4)
  set a4_mod := (backbone21 s).arith4
  set cols_mod := a4_mod.columns (restrictMaterial4 m4)
  set sc_em := eval H (sumcheckCode a4_em cols_em semSucc pub 10 0 (initialCursor4 a4_em cols_em semSucc))
  set sc_mod := eval H (sumcheckCode a4_mod cols_mod semSucc pub 10 0 (initialCursor4 a4_mod cols_mod semSucc))
  have hsc_eq : sc_em = sc_mod := hst7.1
  have hcut_mod : sc_mod.2.cut = none := by rw [← hsc_eq]; exact hcut_em
  have hcur_len := sumcheck_cut_none_alpha_len a4_mod cols_mod semSucc pub H 10 0 _ rfl rfl hcut_mod
  set circ_em := eval H (circleCode a4_em cols_em pub sc_em.2.cursor)
  set circ_mod := eval H (circleCode a4_mod cols_mod pub sc_mod.2.cursor)
  have hcirc_eq : circ_em = circ_mod := by
    change eval H (circleCode a4_em cols_em pub sc_em.2.cursor) = _
    rw [hsc_eq]
    exact hst7.2.1 sc_mod.2.cursor hcur_len
  have heqp_mod : circ_mod.2.equalPoints = false := by
    rw [← hcirc_eq]; exact heqp_em
  have hsemRun_eq := (congrArg Prod.snd hsem_eq).symm
  have hr3_eq :=
    honestCode3_val_eq_call3_parts s' pub s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum H
      (received (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).1)
      store ns k.val ready
      (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace
      (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
        (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
      hs'_pub hs'_hist hs'_helper hpad_eq hs'_enc2 hs'_msum
      rfl rfl rfl rfl hacc hstore
  set jcall_mod := call3 pub s.history
    (received (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).1)
    (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length
    (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
      (modelAttemptData s' k.val store).coins ns ready
      (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
        (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
      s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2
  set r4_mod := finishCircle4 jcall_mod sc_mod.2 circ_mod.2
  set m5 : Material5 := ⟨m4, sc_mod.2.cursor.alpha, circ_mod.2.z0, circ_mod.2.z1⟩
  set a5 := liftArith521 (arithmetic523 Compile.maskPivot (realTemplate Compile.unissuedPublic)
    PTOP.Satisfier.base (protocolLayout (PR c)) PTOP.Satisfier.words PTOP.Satisfier.tower
    realRep PTOP.Satisfier.ext (WR c).pre (WR c).index (WR c).variant
    PTOP.Satisfier.Native.node (compiledRow c).aw (compiledRow c).ae)
  set op := closedOpening6 a5 m5 pub H 2 circ_mod.2.state
    (nonceId (modelAttemptData s' k.val store).coins.1) ctx sec.saltSeed
  set o : Result6 := ⟨r4_mod, some op⟩
  set columnsModel : Fin 29 → Fin 1024 → E5 :=
    s57ColumnsModel w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr semSucc.helper
  have hs57_handoff : Stage5To7HandoffValues built backend2 m5 circ_mod.2.state o columnsModel
      (semanticPayloadOf (rootData8 o.priorResult.priorCall.privateRun.events .C2) (priorRecords o)) := by
    have hh0 := hhandoff_all (some op)
    have hstate_eq : circ_em.2.state = circ_mod.2.state := congrArg (fun p => p.2.state) hcirc_eq
    rw [hsemRun_eq, hsc_eq, hcirc_eq, s57SemanticPayloadOf_eq_semanticPayloadOf] at hh0
    exact hh0
  have hI : Stage7To8Values wrap32 built backend2 w14.reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
      m5 circ_mod.2.state ctx sec.saltSeed o columnsModel := {
    precommit_binding_eq := hbind_eq
    mask_nonce_eq := hnonce_eq
    reserved_context_eq := hrctx_eq
    context_eq := rfl
    salt_seed_eq := hsalt_eq
    s57 := hs57_handoff
  }
  obtain ⟨hr4_lt, hhigh⟩ := stage8_rows_invariants_of_accepted c realModelGuard4
    pub H (received (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).1)
    s.history (nonceId (modelAttemptData s' k.val store).coins.1)
    (modelAttemptData s' k.val store).coins ns ready
    (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace
    (backbone21 s).encodeC2 (backbone21 s).maskSum semSucc m4 (some op) hsem_mod hcut_mod
  have hno_fold : NoFoldedEvents r4_mod.priorCall.privateRun.events :=
    noFoldedEvents_of_semRun_success pub H
      (received (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).1)
      s.history (nonceId (modelAttemptData s' k.val store).coins.1)
      (modelAttemptData s' k.val store).coins ns ready
      (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace
      _ _ _ _ semSucc hsem_mod
  have hcols := s57ColumnsModel_row_eq c realModelGuard4 ready
    w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0 hA
    pub H (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
    (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
    ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
      (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
        (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
    (backbone21 s).encodeC2 (backbone21 s).maskSum semSucc hsem_mod m5 rfl rfl
  have hdom_lv : PTOP.R2L.S8.DomainLevelsValues backend2.domain PTOP.Satisfier.Native.node := by
    rw [hdom_eq]
    exact domainLevelsValues_of_domainValuesOk w14.domain hdom_lv_ok hdom_vals
  have hlow : PTOP.R2L.S8.ColumnsLowOnly columnsModel :=
    columnsLowOnly_s57 w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr semSucc.helper
  have hc1_ok : ∀ cc, backend2.c1 = some cc → PTOP.R2L.S8.CommitmentWordsLenOk cc :=
    fun cc hcc => commitmentWordsLenOk_of_clean cc (hc1_words cc hcc)
  have hc2_ok : ∀ cc, backend2.c2 = some cc → PTOP.R2L.S8.CommitmentWordsLenOk cc :=
    fun cc hcc => commitmentWordsLenOk_of_clean cc (hc2_words cc hcc)
  have hs8 := prove_from_semantics_eq_closedOpening6_sameRun_exact L.platform L.guard2
    L.hRevSpec L.hRevTotal L.hrange hasref32 L.hres L.havail8 L.hactive_masks
    (protocolLayout (PR c)) (WR c).pre (WR c).index (WR c).variant
    (compiledRow c).aw (compiledRow c).ae haw hae
    H pub (I3.publicOf32 c.payment c.compiled) built backend2 w14.reserved
    (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
    m5 circ_mod.2.state (nonceId (modelAttemptData s' k.val store).coins.1) ctx sec.saltSeed
    r4_mod sc_mod.2 circ_mod.2
    rfl rfl rfl hr4_lt hno_fold columnsModel hcols hdom_lv hlow hc1_ok hc2_ok hI hhigh
  rw [hs8]
  have hcut_cases : op.cut = .queryExhausted ∨ op.cut = .success := by
    have hmk := (mkStage8ModelValues_eq_closedOpening6 L.platform L.hRevTotal
      (protocolLayout (PR c)) (WR c).pre (WR c).index (WR c).variant
      (compiledRow c).aw (compiledRow c).ae haw hae
      H pub m5 circ_mod.2.state (nonceId (modelAttemptData s' k.val store).coins.1)
      ctx sec.saltSeed o columnsModel hI hcols).2.2.2.2.1
    split at hmk <;> [exact Or.inl hmk; exact Or.inr hmk]
  have hsem_s' := semanticCode_outcome_transport s' pub s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum H store ns k.val ready
    hs'_pub hs'_helper hpad_eq hs'_enc2 hs'_msum hsem_mod
  exact post_stage8_opening_dispatch s' pub fatal H store ns w14.store1 k sec ready semSucc a4_mod a5
    hst1 hs'_pub hs'_var hs'_tg hs'_g4 hs'_pc hs'_arith4 (hs'_arith5.trans (rowOf_arith5_eq c realModelGuard4))
    hsec' hacc hstore hsem_s' hcut_mod heqp_mod jcall_mod hr3_eq hcut_cases

/-! ## 4. Main G4 + G5 Post-Stage-4 Join Theorem (FREE `s'` body + 1-line wrapper) -/

private theorem post_stage4_join_at_exact
    (L : JoinRowsExact) (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8)
    (s' : CallInputs21 (ArithmeticColumns23 PTOP.Satisfier.F) (Columns PTOP.Satisfier.F 10))
    (hs'_def : s' = withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc)
    (attempt : StateOnlyAttemptSecrets) (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_model :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      reserve (answer H (ExtraFrame.statement pub.pubBytes)) sec.nonce store = some ns)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st
        PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
        transport.Variant.S2 H attempt store () =
      attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
        (eval H (attemptCode21 s' k.val store)).2 := by
  dsimp only at hres_model hm hd
  set s := rowOf c realModelGuard4
  set pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
  obtain ⟨hf_pub, hf_var, hf_pad, hf_helper, _, _, _, _,
    hf_enc2, hf_msum, hf_arith4, _⟩ :=
    withCoins50_publicCheck_fields s realModelNonDegenerateCheck pc
  have hs'_pub : s'.publicInput = pub := by rw [hs'_def]; exact hf_pub.trans (rowOf_publicInput c realModelGuard4)
  have hs'_var : s'.variant = 2 := by rw [hs'_def]; exact hf_var.trans (rowOf_variant c realModelGuard4)
  have hs'_pad : s'.padding = s.padding := by rw [hs'_def]; exact hf_pad
  have hs'_helper : s'.helper = s.helper := by rw [hs'_def]; exact hf_helper
  have hs'_enc2 : (backbone21 s').encodeC2 = (backbone21 s).encodeC2 := by rw [hs'_def]; exact hf_enc2
  have hs'_msum : (backbone21 s').maskSum = (backbone21 s).maskSum := by rw [hs'_def]; exact hf_msum
  have hs'_arith4 : (backbone21 s').arith4 = (backbone21 s).arith4 := by rw [hs'_def]; exact hf_arith4
  have hd_var : (modelAttemptData s' k.val store).variant = 2 := hs'_var
  set pf := ExtraFrame.statement pub.pubBytes
  set bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
  set ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
  set ready := readyOfRow c realModelGuard4 k.val store H sec ms ds
  set pad := s.padding (restrictReady21 ready)
  have hroot : nonzero sec.root :=
    (getSecrets_ok_props (coinsOf50 pc k) (c.effects.data k.val).available sec hsec).1
  -- Step 1: Stage 5 entry relation and model alignment for THIS row & payment
  obtain ⟨w14, hst1, hEntry, hg_model, hd_model, hnc_model, hmo_model,
      hbind_eq, hnonce_eq, hrctx_eq, hsalt_eq⟩ :=
    stage5_entry_for_row_exact L c realModelGuard4 st returned k.val H attempt store ns sec hroot
      ms ds wrap32 hattempt_nonce hsalt_seed hderef hasref hsalt_asref hres_rust hm hd
  have hdom_vals : DomainValuesOk w14.domain :=
    domain_new_values_ok L.platform L.hrev L.contents_exact w14.domain w14.hdom
  have hA : RowAligned c ready w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
      w14.domain w14.messages0 := {
    nc_len := hEntry.noised_c1_len
    nc_can := hEntry.noised_c1_canon
    mo_len := hEntry.mask_only_len
    mo_can := hEntry.mask_only_canon
    d_can := hEntry.d_canon
    g_can := hEntry.g_canon
    domain_vals := hdom_vals
    domain_lv := hEntry.domain_ok
    msg_len := hEntry.messages0_len
    g_model := hg_model
    d_model := hd_model
    nc_model := hnc_model
    mo_model := hmo_model
  }
  -- Step 2: Model prelude accepted at `s'` with exact `ready` and `pad`
  have hsec' : getSecrets (modelAttemptData s' k.val store).coins
      (modelAttemptData s' k.val store).available = .ok sec := by
    rw [hs'_def]
    simpa [s, modelAttemptData, attemptData7, backbone21, withCoins50, k.isLt, rowOf_available] using hsec
  have hacc_st := preludeProgram14m_accepted_outcome s' H store ns k.val sec ms ds hsec'
    (by rw [hs'_pub]; exact hres_model)
    (by rw [hs'_pub, hs'_var]; exact hm)
    (by rw [hs'_pub, hs'_var]; exact hd)
  dsimp only at hacc_st
  have hacc : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.outcome =
      .Accepted ready := by
    refine hacc_st.1.trans (congrArg PVSim.Prelude.Outcome.Accepted ?_)
    rw [hs'_def]
    simp only [s, ready, readyOfRow, modelAttemptData, attemptData7, backbone21,
      withCoins50, k.isLt, ↓reduceDIte]
  have hstore : (eval H (preludeProgram14m (modelAttemptData s' k.val store) s'.publicInput)).2.store = ns :=
    hacc_st.2
  have hpad_eq : modelPad s' H store k.val = pad := by
    unfold modelPad selectPadding14m
    dsimp only
    rw [hacc]
    dsimp only [padding21]
    rw [hs'_pad]
    exact congrArg s.padding rfl
  -- Step 3: Reduce emitted `prove_masked_attempt_timed_with_digest` through Stages 1–4 to `build_with_material`
  rw [emitted_timed_attempt_eq_eval st PTOP.R2L.Asm3.nonDegenerateCheckInst c.payment c.compiled
    L.platform returned H attempt sec.nonce hattempt_nonce store]
  have h14 := (compiled_attempt_stage1_to_4_reduce st PTOP.R2L.Asm3.nonDegenerateCheckInst
    c.payment c.compiled H attempt sec.nonce store () w14 (fun out => .done (ok out))).2
  rw [h14]
  set backend0 : prover.Backend Hash := stage5Backend0 H w14.domain w14.messages0 w14.c1_salts w14.c2_salts
  have hbwm := build_with_material_source_program (A := (core.result.Result ((alloc.vec.Vec U8) ×
      prover.MaskedFixtureAudit) verifier.Error) × Store × Unit)
    L.platform H (I3.publicOf32 c.payment c.compiled) c.compiled
    w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.h1_pad_arr
    backend0 rfl .S2 (fun p14 =>
      resultProgram
        (core.result.Result.map_err
          P.Insts.CoreOpsFunctionFnOnceTupleErrorError p14.1 prover.semantic_error) fun r15 =>
      match r15 with
      | .Err e => .done (ok (.Err e, w14.store1, ()))
      | .Ok val8 =>
        resultProgram (Array.index_usize val8.columns 26#usize) fun v1 =>
        resultProgram
          (aspis_statement.state_only_semantic.state_only_copy_helper_sum
            (alloc.vec.Vec.deref v1)) fun o =>
        resultProgram (prover.is_some_zero o) fun h1_total_balanced =>
        if h1_total_balanced then
          proveFromSemanticsProgram PTOP.R2L.Asm3.nonDegenerateCheckInst H .S2 p14.2 val8
            (w14.reserved, timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) () fun p16 =>
          match p16.1 with
          | .Err e => .done (ok (.Err e, w14.store1, p16.2))
          | .Ok val9 =>
            .done (ok (.Ok (val9,
              { c1_columns_inactive_balanced := 16#usize,
                mask_only_columns_inactive_balanced := 10#usize,
                d_inactive_balanced := true,
                g_inactive_balanced := true,
                h1_padding_inactive_balanced := true,
                h1_total_balanced }), w14.store1, p16.2))
        else
          .done (ok (.Err verifier.Error.Semantic, w14.store1, ())))
  refine hbwm.symm.trans ?_
  -- Step 4: Invoke `stages5to7_to_stage8_values_clean` with zero `set d`/`tree1`/`semStart`/`prior`
  have hpad_act : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet) := by
    have h1 := model_pad_active_eq (PR c).g rfl (protocolLayout (PR c)) rfl (restrictReady21 ready)
    intro i
    change ((rowOf c realModelGuard4).padding (restrictReady21 ready)).active i = _
    rw [rowOf_padding_eq]
    exact (h1 i).trans (copy_active_row_masks_bit_iff_forestActiveNatSet i.val i.isLt)
  have h57 := stages5to7_to_stage8_values_clean_exact L.guard2 L.reserve72
    L.hco L.htz (stdIteratorAnyRangeUsize_of_adopted L.hrange)
    L.sortTotal L.dedupTotal L.hAlloc57
    c.payment c.compiled returned (hst_of_return32 c.payment c.compiled returned)
    w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.h1_pad_arr
    w14.c1_salts w14.c2_salts w14.domain w14.messages0 ready pad
    hEntry hdom_vals.xy_len hpad_act
    (maskFrame23_of_witness L.platform w14)
    (maskFrameCopy27_of_witness L.platform w14)
    (maskFramePartial_of_witness L.platform L.hrange w14)
    L.hactive_masks H
    (received (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).1)
    (nonceId (modelAttemptData s' k.val store).coins.1)
    (modelAttemptData s' k.val store).coins ns s.history
    (modelAttemptData s' k.val store).witness
    (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace
  have hsem_eq :=
    semanticCode_row_eq_exact L c realModelGuard4 returned ready
      w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0 hA
      H pub (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
      (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
        (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
      (Semantic.applyPadding pad)
  -- Step 5: Five-way case split on `Stages5To7CleanOutcome`
  cases h57 with
  | helperActivePole b1 hbuild hout herr =>
    rw [hbuild, bind_ok]
    have hme : core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTupleErrorError
        (core.result.Result.Err r1_wire.Error.ActivePole :
          core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
        prover.semantic_error = ok (.Err verifier.Error.Rejected) := by
      simp [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, herr]
    simp only [hme, result_program_ok, eval, hst1]
    have hstop :
        (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
          (modelAttemptData s' k.val store).coins ns ready
          (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
          ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
            (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
              (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
          s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome =
        .stopped (.helper .activePole) := by
      rw [hsem_eq]; exact hout
    have hstop_s' := semanticCode_outcome_transport s' pub s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum H store ns k.val ready
      hs'_pub hs'_helper hpad_eq hs'_enc2 hs'_msum hstop
    have hmod := (attemptCode21_exit_semantic_stopped s' H store ns k.val ready (.helper .activePole)
      hacc hstore hstop_s').2
    rw [hmod]
    rfl
  | helperPublicError b1 hbuild hout herr =>
    exfalso
    have hstop :
        (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
          (modelAttemptData s' k.val store).coins ns ready
          (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
          ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
            (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
              (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
          s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome =
        .stopped (.helper .publicError) := by
      rw [hsem_eq]; exact hout
    exact helperPublicError_impossible c realModelGuard4 pub H
      (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
      ready _ _ (Semantic.applyPadding pad) _ _ hstop
  | sumcheckActivePole b2 semSucc finalPoint hsem_em hno_pole hbuild hdata herr =>
    rw [hbuild, bind_ok]
    have hme : core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTupleErrorError
        (core.result.Result.Err r1_wire.Error.ActivePole :
          core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
        prover.semantic_error = ok (.Err verifier.Error.Rejected) := by
      simp [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, herr]
    simp only [hme, result_program_ok, eval, hst1]
    have hsem_mod :
        (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
          (modelAttemptData s' k.val store).coins ns ready
          (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
          ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
            (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
              (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
          s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome =
        .success semSucc := by
      rw [hsem_eq]; exact hsem_em
    set m4 : Material4 := ⟨pub, 2, (modelAttemptData s' k.val store).witness, ready, semSucc⟩
    have hrm4_sem : (restrictMaterial4 m4).semantic = semSucc := rfl
    have hst7 := s57_stage7_eq_row_exact L c realModelGuard4 returned ready
      w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0 hA
      pub H (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
      (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
        (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
      (backbone21 s).encodeC2 (backbone21 s).maskSum semSucc hsem_mod m4 rfl rfl pub H
    have hcut_mod :
        (eval H (sumcheckCode (backbone21 s).arith4
          ((backbone21 s).arith4.columns (restrictMaterial4 m4))
          semSucc pub 10 0
          (initialCursor4 (backbone21 s).arith4
            ((backbone21 s).arith4.columns (restrictMaterial4 m4)) semSucc))).2.cut =
          some (.extraMask 9) := by
      rw [← congrArg (fun p => p.2.cut) hst7.1]
      exact hdata.2.1
    have hcut_r :
        (eval H (sumcheckCode (backbone21 s').arith4
          ((backbone21 s').arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩)))
          (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic s'.publicInput 10 0
          (initialCursor4 (backbone21 s').arith4
            ((backbone21 s').arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩)))
            (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic))).2.cut =
          some (.extraMask 9) := by
      rw [hs'_pub, hd_var, restrictMaterial4_idem, hrm4_sem, hs'_arith4]; exact hcut_mod
    have hsem_s' := semanticCode_outcome_transport s' pub s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum H store ns k.val ready
      hs'_pub hs'_helper hpad_eq hs'_enc2 hs'_msum hsem_mod
    have hmod := (attemptCode21_exit_early_guard s' H store ns k.val ready semSucc 9
      hacc hstore hsem_s' hcut_r).2
    rw [hmod]
    rfl
  | equalCirclePoints b2 semSucc hsem_em hbuild hdata herr =>
    rw [hbuild, bind_ok]
    have hme : core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTupleErrorError
        (core.result.Result.Err r1_wire.Error.EqualCirclePoints :
          core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
        prover.semantic_error = ok (.Err verifier.Error.Rejected) := by
      simp [core.result.Result.map_err, P.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, herr]
    simp only [hme, result_program_ok, eval, hst1]
    have hsem_mod :
        (eval H (semanticCode pub (nonceId (modelAttemptData s' k.val store).coins.1)
          (modelAttemptData s' k.val store).coins ns ready
          (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
          ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
            (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
              (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
          s.helper (Semantic.applyPadding pad) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome =
        .success semSucc := by
      rw [hsem_eq]; exact hsem_em
    set m4 : Material4 := ⟨pub, 2, (modelAttemptData s' k.val store).witness, ready, semSucc⟩
    have hrm4_sem : (restrictMaterial4 m4).semantic = semSucc := rfl
    have hst7 := s57_stage7_eq_row_exact L c realModelGuard4 returned ready
      w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr w14.domain w14.messages0 hA
      pub H (nonceId (modelAttemptData s' k.val store).coins.1) (modelAttemptData s' k.val store).coins ns
      (lastState3 (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2)
      ((eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.map EEvent.read ++
        (eval H (treeCode pub (PVSim.PreludeJoin.input (nonceId (modelAttemptData s' k.val store).coins.1) ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m (modelAttemptData s' k.val store) pub)).2.trace.length e)))
      (backbone21 s).encodeC2 (backbone21 s).maskSum semSucc hsem_mod m4 rfl rfl pub H
    set a4_em := s57Arith4 c.payment c.compiled w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.g_arr
    set cols_em := a4_em.columns (restrictMaterial4 m4)
    set a4_mod := (backbone21 s).arith4
    set cols_mod := a4_mod.columns (restrictMaterial4 m4)
    set sc_em := eval H (sumcheckCode a4_em cols_em semSucc pub 10 0 (initialCursor4 a4_em cols_em semSucc))
    set sc_mod := eval H (sumcheckCode a4_mod cols_mod semSucc pub 10 0 (initialCursor4 a4_mod cols_mod semSucc))
    have hsc_eq : sc_em = sc_mod := hst7.1
    have hcut_mod : sc_mod.2.cut = none := by rw [← hsc_eq]; exact hdata.2.1
    have hcur_len := sumcheck_cut_none_alpha_len a4_mod cols_mod semSucc pub H 10 0 _ rfl rfl hcut_mod
    have hcirc_eq :
        eval H (circleCode a4_em cols_em pub sc_em.2.cursor) =
        eval H (circleCode a4_mod cols_mod pub sc_mod.2.cursor) := by
      rw [hsc_eq]
      exact hst7.2.1 sc_mod.2.cursor hcur_len
    have heq_mod : (eval H (circleCode a4_mod cols_mod pub sc_mod.2.cursor)).2.equalPoints = true := by
      rw [← congrArg (fun p => p.2.equalPoints) hcirc_eq]
      exact hdata.2.2.1
    have hcut_r : (eval H (sumcheckCode (backbone21 s').arith4
        ((backbone21 s').arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩)))
        (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic
        s'.publicInput 10 0 (initialCursor4 (backbone21 s').arith4
          ((backbone21 s').arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩)))
          (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic))).2.cut = none := by
      rw [hs'_pub, hd_var, restrictMaterial4_idem, hrm4_sem, hs'_arith4]; exact hcut_mod
    have heq_r :
        let cols' := (backbone21 s').arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩))
        let sc' := (eval H (sumcheckCode (backbone21 s').arith4 cols'
          (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic s'.publicInput 10 0
          (initialCursor4 (backbone21 s').arith4 cols' (restrictMaterial4 ⟨s'.publicInput, (modelAttemptData s' k.val store).variant, (modelAttemptData s' k.val store).witness, ready, semSucc⟩).semantic))).2
        (eval H (circleCode (backbone21 s').arith4 cols' s'.publicInput sc'.cursor)).2.equalPoints = true := by
      dsimp only
      rw [hs'_pub, hd_var, restrictMaterial4_idem, hrm4_sem, hs'_arith4]; exact heq_mod
    have hsem_s' := semanticCode_outcome_transport s' pub s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum H store ns k.val ready
      hs'_pub hs'_helper hpad_eq hs'_enc2 hs'_msum hsem_mod
    have hmod := (attemptCode21_exit_equal_circle_points s' H store ns k.val ready semSucc
      hacc hstore hsem_s' hcut_r heq_r).2
    rw [hmod]
    rfl
  | accepted built backend2 semSucc encs hsem_em hbuild hdata hbal =>
    rw [hbuild, bind_ok]
    obtain ⟨v1, hv1_idx, hv1_bal⟩ := hbal
    have hme_ok : core.result.Result.map_err
        P.Insts.CoreOpsFunctionFnOnceTupleErrorError
        (core.result.Result.Ok built :
          core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error)
        prover.semantic_error = ok (.Ok built) := by
      simp [core.result.Result.map_err]
    have hsum_step :
        ∃ o_sum, aspis_statement.state_only_semantic.state_only_copy_helper_sum
          (alloc.vec.Vec.deref v1) = ok o_sum ∧ prover.is_some_zero o_sum = ok true := by
      rcases ledger_result_cases (aspis_statement.state_only_semantic.state_only_copy_helper_sum
          (alloc.vec.Vec.deref v1)) with ⟨o_sum, hcs⟩ | ⟨e, hcs⟩ | hcs
      · rw [hcs, bind_ok] at hv1_bal
        exact ⟨o_sum, hcs, hv1_bal⟩
      · rw [hcs] at hv1_bal; simp at hv1_bal
      · rw [hcs] at hv1_bal; simp at hv1_bal
    obtain ⟨o_sum, ho_sum, ho_zero⟩ := hsum_step
    simp only [hme_ok, hv1_idx, ho_sum, ho_zero, result_program_ok, ↓reduceIte]
    have hpfs := prove_from_semantics_source_program
      (A := (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) × Store × Unit)
      L.platform PTOP.R2L.Asm3.nonDegenerateCheckInst H (I3.publicOf32 c.payment c.compiled) .S2
      backend2 built (w14.reserved, timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) ()
      (fun p16 =>
        match p16.1 with
        | .Err e => .done (ok (.Err e, w14.store1, p16.2))
        | .Ok val9 =>
          .done (ok (.Ok (val9,
            { c1_columns_inactive_balanced := 16#usize,
              mask_only_columns_inactive_balanced := 10#usize,
              d_inactive_balanced := true,
              g_inactive_balanced := true,
              h1_padding_inactive_balanced := true,
              h1_total_balanced := true }), w14.store1, p16.2)))
    refine hpfs.symm.trans ?_
    exact post_stage4_branch_accepted_exact L c st returned htg haw hae wrap32 hasref32 fatal
      pc H store ns k s' hs'_def attempt sec ms ds w14 built backend2 semSucc
      hst1 hdom_vals hEntry.domain_ok hA hbind_eq hnonce_eq hrctx_eq hsalt_eq
      hsec' hacc hstore hpad_eq hsem_eq hsem_em hdata.2.1 hdata.2.2.2.2.1
      hdata.2.2.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2.2.1
      hdata.2.2.2.2.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2.2.2.2

/-- **G4 + G5 combined post-Stage-4 join theorem** for ONE compiled payment `c`, actual emitted
`PTOP.R2L.Asm3.nonDegenerateCheckInst`, `s := rowOf c realModelGuard4`, and
`dec := realModelNonDegenerateCheck`. Covers all 5 Stage 5–7 branches and all Stage 8 outcomes
(`.queryExhausted`, `traceGuard`, `guard4`, `NonDegenerate`, `.published`). -/
theorem post_stage4_join_quick_allSlots_exact
    (L : JoinRowsExact) (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (fatal : Terminal21 → verifier.Error)
    (pc : PC50) (H : Hash) (store ns : Store) (k : Fin 8)
    (attempt : StateOnlyAttemptSecrets) (sec : Secrets) (ms ds : List Nat)
    (hsec : getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_model :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      reserve (answer H (ExtraFrame.statement pub.pubBytes)) sec.nonce store = some ns)
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    prover.prove_masked_attempt_timed_with_digest oracleDigest st
        PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
        transport.Variant.S2 H attempt store () =
      attemptEncoding PTOP.R2L.S8.compactPayloadFn fatal k.val
        (eval H (attemptCode21 (withCoins50 { rowOf c realModelGuard4 with
          publicCheck := realModelNonDegenerateCheck } pc) k.val store)).2 :=
  post_stage4_join_at_exact L c st returned htg haw hae wrap32 hasref32 fatal pc H store ns k
    (withCoins50 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck } pc)
    rfl attempt sec ms ds hsec hattempt_nonce hsalt_seed hderef hasref hsalt_asref
    hres_model hres_rust hm hd

end JoinBranchesExact

section JoinTargetExact
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

private theorem mkJoinRowsExact
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements) : JoinRowsExact := {
  platform := platform
  contents_exact := contents_exact
  reserve72 := reserve72
  hco := hco
  htz := htz
  hrange := hrange
  sortTotal := sortTotal
  sortAdopted := sortAdopted
  dedupTotal := dedupTotal
  dedupAdopted := dedupAdopted
  intoIter := intoIter
  zRow := zRow
  hrev := hrev
  htry_arr := htry_arr
  guard2 := guard2
  hRevSpec := hRevSpec
  hRevTotal := reverseBitsTotal_of_hrev hrev
  hres := contents_exact
  hAlloc57 := hAlloc57
  halloc := halloc
  havail8 := havail8
  hactive_masks := activeRowMasksReturned_of_rows platform guard2.toTryReserveContents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter
}

/-! ## 2. Headline Theorem 1: `attempt_outcome_target_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Single-Attempt Refinement on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c`, actual emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst`,
`rowOf c realModelGuard4`, `realModelNonDegenerateCheck`, every `(pc, H, store, k < 8, sec)`
where `getSecrets` succeeds, emitted `prover.prove_masked_attempt_timed_with_digest` equals
`attemptEncoding compactPayloadFn realFatal k.val` of `attemptCode21`. -/
theorem attempt_outcome_target_quick_allSlots_exact
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error) :
    AttemptOutcomeTarget (rowOf c realModelGuard4) st PTOP.R2L.Asm3.nonDegenerateCheckInst
      realModelNonDegenerateCheck (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available)
      (Asm.tapeSecret wrap32 (fun k : Fin 8 => (c.effects.data k.val).available) failure)
      PTOP.R2L.S8.compactPayloadFn realFatal := by
  let L := mkJoinRowsExact platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec
    hAlloc57 halloc havail8
  let avail : Fin 8 → Fin 16 → Bool := fun k => (c.effects.data k.val).available
  have hts_nonce : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      (Asm.tapeSecret wrap32 avail failure pc k.val).mask_nonce = sourceState sec.nonce := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]; rfl
  have hts_salt : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      (Asm.tapeSecret wrap32 avail failure pc k.val).leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]; rfl
  have hts_deref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).field_mask_entropy = ok (sourceState sec.root) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact row32.deref_eq (sourceState sec.root)
  have hts_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).field_mask_entropy =
          ok (Array.to_slice (sourceState sec.root)) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact hasref32 (sourceState sec.root)
  have hts_salt_asref : ∀ (pc : PC50) (k : Fin 8) (sec : Secrets),
      getSecrets (coinsOf50 pc k) (avail k) = .ok sec →
      zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
        (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
        (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (Asm.tapeSecret wrap32 avail failure pc k.val).leaf_salt_seed =
          ok (Array.to_slice (sourceState sec.saltSeed)) := by
    intro pc k sec hsec
    rw [tapeSecret_eq_wrappedSecrets wrap32 avail failure pc k sec hsec]
    exact hasref32 (sourceState sec.saltSeed)
  exact attempt_outcome_target_r8_generic (rowOf c realModelGuard4) st
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    c.payment c.compiled platform guard2.toTryReserveContents reserve72
    hrange sortTotal (sortPerm_of_adopted sortAdopted) dedupTotal
    (dedupMem_of_adopted dedupAdopted) intoIter
    L.zRow halloc returned avail wrap32 (Asm.tapeSecret wrap32 avail failure) realFatal
    (rowOf_publicInput c realModelGuard4) (rowOf_variant c realModelGuard4)
    (fun k => rowOf_available c realModelGuard4 k.val)
    hts_nonce hts_salt hts_deref hts_asref hts_salt_asref
    hres_agree realFatal_res
    (fun pc H store ns k sec ms ds hsec hres hm hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      have hres_rust : st.reserve store
          (sourceState (answer H (ExtraFrame.statement
            (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)))
          (sourceState sec.nonce) = ok (true, ns) := by
        have h := hres_agree store (answer H (ExtraFrame.statement
          (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)).pubBytes)) sec.nonce
        rw [hres] at h
        exact h
      exact post_stage4_join_quick_allSlots_exact L c st returned htg haw hae wrap32 hasref32 realFatal
        pc H store ns k (Asm.tapeSecret wrap32 avail failure pc k.val) sec ms ds hsec
        (hts_nonce pc k sec hsec) (hts_salt pc k sec hsec) (hts_deref pc k sec hsec)
        (hts_asref pc k sec hsec) (hts_salt_asref pc k sec hsec) hres hres_rust hm hd)

/-! ## 3. Headline Theorem 2: `emitted_retrying_equals_model_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Retrying-Entry Refinement on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c` and every `(pc, H, store)`, emitted
`prover.prove_masked_retrying_from_timed_with_digest` with `PublicationSecrets` and
`nonDegenerateCheckInst` equals `callEncoding compactPayloadFn realFatal p'` of
`honestCallGuarded21`. -/
theorem emitted_retrying_equals_model_quick_allSlots_exact
    (c : CompiledPayment)
    (st : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (H : Hash) (store : Store) :
    ∃ p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState,
      prover.prove_masked_retrying_from_timed_with_digest oracleDigest
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy (fun k : Fin 8 => (c.effects.data k.val).available) failure))
        st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
        transport.Variant.S2 H store (initPublicationSecrets pc) () =
      callEncoding PTOP.R2L.S8.compactPayloadFn realFatal p'
        (eval H (honestCallGuarded21 (withCoins50 { rowOf c realModelGuard4 with
          publicCheck := realModelNonDegenerateCheck } pc) store)).2 :=
  emitted_retrying_equals_model (rowOf c realModelGuard4) st
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    (I3.publicOf32 c.payment c.compiled) c.compiled platform
    (fun k : Fin 8 => (c.effects.data k.val).available) failure
    wrap32 wrap64 row32 row64 PTOP.R2L.S8.compactPayloadFn realFatal
    (attempt_outcome_target_quick_allSlots_exact c st platform
      contents_exact reserve72 hco htz hrange
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
      htry_arr guard2 hRevSpec wrap32
      row32 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure)
    (fun k => rowOf_available c realModelGuard4 k.val)
    (fun pc' => rowQuickInputAllSlots_publicPrecheck21 (fun _ : Fin 1 => compiledRow c)
      realModelGuard4 realModelNonDegenerateCheck 0
      (Compile.source_public_guard (I3.publicOf32 c.payment c.compiled)) pc')
    realFatal_ne_rejected realFatal_os realFatal_zero pc H store

/-! ## 4. Headline Theorem 3: `emittedRetryReplyAndStore_eq_model_quick_allSlots` (WITHOUT `hatt`) -/

/-- **Final Provider-Free Per-Call Wire & Store Equality on the Corrected All-Slots Model (NO `hatt`)**:
For ONE compiled payment `c` and every `(x, H, pc, store)`, `emittedRetryReplyAndStore` with
`nonDegenerateCheckInst` produces the exact wire reply and next `Store` of
`honestCallGuarded21` on `rowOf c realModelGuard4` + `realModelNonDegenerateCheck`. -/
theorem emittedRetryReplyAndStore_eq_model_quick_allSlots_exact
    (c : CompiledPayment)
    (stStore : StateOnlyMaskNonceStore Store)
    -- Platform
    (platform : I1.PlatformWord64)
    -- Adopted 64-bit Rust stdlib rows (`I1`/`I2`/`I3`/AspisContracts)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    -- Named monomorphic Rust stdlib, `zeroize`, and nonce-store trait rows
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    -- Finite host allocation success & model allocation flags
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8ExactAllocRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    -- Payment compilation & real-model trace-guard setting
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store) :
    emittedRetryReplyAndStore stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
      (I3.publicOf32 c.payment c.compiled) c.compiled
      (fun k : Fin 8 => (c.effects.data k.val).available) failure x H pc store =
    let z := eval H (honestCallGuarded21 (withCoins50 { rowOf c realModelGuard4 with
      publicCheck := realModelNonDegenerateCheck } pc) store)
    (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store) := by
  have hcp : PTOP.R2L.S8.compactPayloadFn = fun _ p => (compactProofVecOfPublication p, canonicalAudit) := by
    funext _ p; unfold PTOP.R2L.S8.compactPayloadFn PTOP.R2L.S8.compactPayload; rfl
  have hatt := attempt_outcome_target_quick_allSlots_exact c stStore platform
    contents_exact reserve72 hco htz hrange
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
    htry_arr guard2 hRevSpec wrap32
    row32 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure
  rw [hcp] at hatt
  exact emittedRetryReplyAndStore_eq_model (rowOf c realModelGuard4) stStore
    PTOP.R2L.Asm3.nonDegenerateCheckInst realModelNonDegenerateCheck
    (I3.publicOf32 c.payment c.compiled) c.compiled platform
    (fun k : Fin 8 => (c.effects.data k.val).available) failure
    wrap32 wrap64 row32 row64 compactProofVecOfPublication (fun _ _ => canonicalAudit) realFatal
    x H pc store hatt
    (fun k => rowOf_available c realModelGuard4 k.val)
    (fun pc' => rowQuickInputAllSlots_publicPrecheck21 (fun _ : Fin 1 => compiledRow c)
      realModelGuard4 realModelNonDegenerateCheck 0
      (Compile.source_public_guard (I3.publicOf32 c.payment c.compiled)) pc')
    realFatal_ne_rejected realFatal_os realFatal_zero

end JoinTargetExact

#print axioms attempt_outcome_target_quick_allSlots_exact
#print axioms emittedRetryReplyAndStore_eq_model_quick_allSlots_exact

end AspisE2E.ExactAlloc
end
