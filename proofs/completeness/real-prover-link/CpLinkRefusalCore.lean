import PlatformWord
import CpLinkCircle
import ComposeInterface21P

/-!
# Generic Model Refusal Link (`CpLinkRefusalCore`)

Pure, lightweight generic refusal characterization for `ComposeInterface21P.attemptCode21`
(zero Aeneas / `ProverAspis` imports) against `CpLink.RefusedReal badPole (challengeOfRunGen ...)`.
Instantiated on a compiled payment `c : CompiledPayment` in `CpLinkRefusal.lean`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace CpLink

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin
open PVSim.Semantic PVSim.Causal PVSim.SourceGuard
open ManySpend.Quick
open AspisG33.Generic AspisG34.Pin3
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

theorem circleSample4_eq_ofQ (second : Bool) (ans : State) :
    circleSample4 second ans = circleSample4OfQ second (Semantic.sample ans) := rfl

attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.openingCode
  PVSim.Causal.circleMap4 PVSim.Causal.circleTry4 CpLink.circleSample4OfQ
  ManySpend.Quick.realModelGuard4 ManySpend.Quick.realModelTraceGuard
  ManySpend.Quick.realModelNonDegenerateCheck PVSim.Causal.treeCode

/-! ## 2. Fast Generic Structural Lemmas (`semanticCode`, `sumcheckCode`, `suffixCode4`, `openingCode`) -/

theorem semanticCode_outcome_spec (x : AspisRR.Public) (a : Nat) (c0 : Coins)
    (st0 : Store) (r : Ready) (start : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (H : Hash) :
    let z0 := (eval H (stepCode3 x start 0 0 [])).2
    let z1 := (eval H (stepCode3 x z0.state 1 0 [])).2
    let v := (eval H (semanticCode x a c0 st0 r start prior helper pad enc mask)).2
    (∀ pw, v.outcome ≠ .stopped (.prelude pw)) ∧
    (v.outcome = .stopped (.helper .activePole) → helper z0.value z1.value = .error .activePole) ∧
    (∀ sem, v.outcome = .success sem →
      sem.lambda = z0.value ∧ sem.chi = z1.value ∧ ∃ raw, helper z0.value z1.value = .ok raw) := by
  dsimp only
  unfold semanticCode
  rw [eval_bind]; dsimp only
  rw [eval_bind]; dsimp only
  generalize hz0 : (eval H (stepCode3 x start 0 0 [])).2 = z0
  generalize hz1 : (eval H (stepCode3 x z0.state 1 0 [])).2 = z1
  cases hh : helper z0.value z1.value with
  | error why =>
      dsimp only [eval]
      exact ⟨(fun _ h => by cases h), (fun h => by cases h; rfl), (fun _ h => by cases h)⟩
  | ok raw =>
      dsimp only
      cases hp : pad raw with
      | error _ =>
          dsimp only [eval]
          exact ⟨(fun _ h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
      | ok hs =>
          dsimp only
          by_cases hl : hs.length ≠ 1024
          · rw [ite_eq_left hl]; dsimp only [eval]
            exact ⟨(fun _ h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
          · rw [ite_eq_right hl]
            by_cases hs0 : Semantic.sum hs ≠ Semantic.zero
            · rw [ite_eq_left hs0]; dsimp only [eval]
              exact ⟨(fun _ h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
            · rw [ite_eq_right hs0, eval_bind]; dsimp only; rw [eval_bind]; dsimp only [eval]
              exact ⟨(fun _ h => by cases h), (fun h => by cases h),
                (fun sem h => by cases h; exact ⟨rfl, rfl, raw, rfl⟩)⟩

private theorem sumcheckCode_lift_spec {C : Type} (a : Arith421 C) (cols : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) :
    ∀ (n r : Nat) (cur : Cursor4),
      n + r = 10 → cur.alpha.length = r →
      let o := (eval H (sumcheckCode (liftArith421 a) cols sem x n r cur)).2
      (∀ r', o.cut = some (.extraMask r') →
        r' = 9 ∧ o.cursor.alpha.length = 10 ∧ a.extraMaskOk o.cursor.alpha = false) ∧
      (o.cut = none →
        o.cursor.alpha.length = 10 ∧ (r ≤ 9 → a.extraMaskOk o.cursor.alpha = true))
  | 0, r, cur, hnr, hlen => by
      dsimp only [sumcheckCode, eval]
      constructor
      · intro r' hcut; split_ifs at hcut; cases hcut
      · intro _; exact ⟨by omega, fun hr => by omega⟩
  | n + 1, r, cur, hnr, hlen => by
      dsimp only [sumcheckCode]
      by_cases hb : (liftArith421 a).boundaryOk (roundPolynomial4 (liftArith421 a) cols cur r) cur.running = true
      · rw [ite_eq_left hb, eval_bind]; dsimp only
        generalize hz : (eval H (rowCode4 x cur.state (15 + r) 2 ((liftArith421 a).encodeRound
          (roundPolynomial4 (liftArith421 a) cols cur r)).1)).2 = z
        by_cases hr9 : r = 9
        · have hn0 : n = 0 := by omega
          subst hn0
          by_cases hem : a.extraMaskOk (cur.alpha ++ [z.challenge]) = true
          · have hl : (liftArith421 a).extraMaskOk r (cur.alpha ++ [z.challenge]) = true := by
              simp [liftArith421, hr9, hem]
            rw [ite_eq_left hl, eval_bind]; dsimp only [sumcheckCode, eval, prepend4, acceptedRound4, challenged4]
            constructor
            · intro r' hcut; split_ifs at hcut; cases hcut
            · intro _
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun _ => hem⟩
          · have hemf : a.extraMaskOk (cur.alpha ++ [z.challenge]) = false :=
              Bool.eq_false_iff.mpr hem
            have hl : (liftArith421 a).extraMaskOk r (cur.alpha ++ [z.challenge]) = false := by
              simp [liftArith421, hr9, hemf]
            rw [ite_eq_right (by simp [hl])]
            dsimp only [eval, challenged4]
            constructor
            · intro r' hcut
              injection hcut with hcut'
              injection hcut' with hrr
              exact ⟨hrr.symm.trans hr9, by simp only [List.length_append, List.length_singleton]; omega, hemf⟩
            · intro hcut; cases hcut
        · have hl : (liftArith421 a).extraMaskOk r (cur.alpha ++ [z.challenge]) = true := by
            simp [liftArith421, hr9]
          rw [ite_eq_left hl, eval_bind]; dsimp only [eval, prepend4]
          have hlen' : (acceptedRound4 (liftArith421 a) cur
              (roundPolynomial4 (liftArith421 a) cols cur r) z).alpha.length = r + 1 := by
            simp only [acceptedRound4, challenged4, List.length_append, List.length_singleton]; omega
          have ih := sumcheckCode_lift_spec a cols sem x H n (r + 1)
            (acceptedRound4 (liftArith421 a) cur (roundPolynomial4 (liftArith421 a) cols cur r) z)
            (by omega) hlen'
          refine ⟨ih.1, fun hcut => ⟨(ih.2 hcut).1, fun _ => (ih.2 hcut).2 (by omega)⟩⟩
      · rw [ite_eq_right hb]
        dsimp only [eval]
        exact ⟨(fun _ h => by cases h), (fun h => by cases h)⟩

private theorem circleCode_equalPoints_eq {C : Type} (a : Arith4 C) (cols : C)
    (x : AspisRR.Public) (H : Hash) (cur : Cursor4) :
    let circ := (eval H (circleCode a cols x cur)).2
    circ.equalPoints = decide (circ.z0 = circ.z1) := by
  simp only [circleCode_eval]

theorem suffixCode4_lift_spec {C : Type} (a : Arith421 C) (cols : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (p : JointCall SRun) :
    let r4 := (eval H (suffixCode4 (liftArith421 a) cols sem x p)).2
    (∀ r', r4.cut = .sumcheck (.extraMask r') →
      ∃ sc, r4.sumcheck = some sc ∧ r' = 9 ∧ sc.cursor.alpha.length = 10 ∧
        a.extraMaskOk sc.cursor.alpha = false) ∧
    (r4.cut = .equalCirclePoints →
      ∃ sc circ, r4.sumcheck = some sc ∧ r4.circle = some circ ∧
        sc.cursor.alpha.length = 10 ∧ a.extraMaskOk sc.cursor.alpha = true ∧
        circ.z0 = circ.z1 ∧
        circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
        circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) ∧
    (r4.cut = .success →
      ∃ sc circ, r4.sumcheck = some sc ∧ r4.circle = some circ ∧
        sc.cursor.alpha.length = 10 ∧ a.extraMaskOk sc.cursor.alpha = true ∧
        circ.z0 ≠ circ.z1 ∧
        circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
        circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) := by
  intro r4
  have hr4 : r4 = (eval H (suffixCode4 (liftArith421 a) cols sem x p)).2 := rfl
  unfold suffixCode4 at hr4
  rw [eval_bind] at hr4; dsimp only at hr4
  let sc := (eval H (sumcheckCode (liftArith421 a) cols sem x 10 0
    (initialCursor4 (liftArith421 a) cols sem))).2
  have hsc := sumcheckCode_lift_spec a cols sem x H 10 0
    (initialCursor4 (liftArith421 a) cols sem) rfl rfl
  change r4 = (eval H (match sc.cut with
    | some why => .done (finishSum4 p sc why)
    | none => bind (circleCode (liftArith421 a) cols x sc.cursor) fun z =>
        .done (finishCircle4 p sc z))).2 at hr4
  cases hcut : sc.cut with
  | some why =>
      rw [hcut] at hr4
      dsimp only [eval, finishSum4] at hr4
      rw [hr4]
      refine ⟨fun r' heq => ?_, (fun h => by cases h), (fun h => by cases h)⟩
      cases heq
      obtain ⟨h9, hlen, hf⟩ := hsc.1 r' hcut
      exact ⟨sc, rfl, h9, hlen, hf⟩
  | none =>
      rw [hcut] at hr4
      rw [eval_bind] at hr4; dsimp only [eval, finishCircle4] at hr4
      let circ := (eval H (circleCode (liftArith421 a) cols x sc.cursor)).2
      have hrb := circleCode_readback (liftArith421 a) cols x H sc.cursor
      have heq_bool : circ.equalPoints = decide (circ.z0 = circ.z1) :=
        circleCode_equalPoints_eq (liftArith421 a) cols x H sc.cursor
      obtain ⟨hlen, hok⟩ := hsc.2 hcut
      have hok' : a.extraMaskOk sc.cursor.alpha = true := hok (by omega)
      change r4 = ⟨p, some sc, some circ, if circ.equalPoints then .equalCirclePoints else .success⟩ at hr4
      rw [hr4]
      by_cases he : circ.z0 = circ.z1
      · have hbt : circ.equalPoints = true := by rw [heq_bool, decide_eq_true he]
        rw [ite_eq_left hbt]
        exact ⟨(fun _ h => by cases h),
          (fun _ => ⟨sc, circ, rfl, rfl, hlen, hok', he, hrb.1, hrb.2.1⟩),
          (fun h => by cases h)⟩
      · have hbf : circ.equalPoints = false := by rw [heq_bool, decide_eq_false he]
        rw [ite_eq_right (by simp [hbf])]
        exact ⟨(fun _ h => by cases h),
          (fun h => by cases h),
          (fun _ => ⟨sc, circ, rfl, rfl, hlen, hok', he, hrb.1, hrb.2.1⟩)⟩

private theorem closedOpening6_success_accepted {C : Type} (a : Arith5 C) (m : Material5)
    (x : AspisRR.Public) (H : Hash) (variant : Fin 256) (semState : State) (attempt : Nat)
    (ctx : Context) (seed : State) (qr : QueryReceipt5)
    (hcut : (closedOpening6 a m x H variant semState attempt ctx seed).cut = .success)
    (hqr : (closedOpening6 a m x H variant semState attempt ctx seed).queries = some qr) :
    ∃ ps stq, qr.outcome = .accepted ps stq := by
  unfold closedOpening6 at hcut hqr
  split at hcut
  · simp [emptyOpening6] at hcut
  · rename_i hne
    rw [ite_eq_right hne] at hqr
    dsimp only at hcut hqr
    generalize h1 : a.weights (restrictMaterial5 m) _ = wopt at hcut hqr
    cases wopt with
    | none => simp at hcut
    | some w =>
        dsimp only at hcut hqr
        generalize h2 : a.evaluate _ = eopt at hcut hqr
        cases eopt with
        | none => simp at hcut
        | some word =>
            dsimp only at hcut hqr
            generalize h3 : queryAnswers5 H _ _ = qr0 at hcut hqr
            cases hqo : qr0.outcome with
            | exhausted ps => rw [hqo] at hcut; cases hcut
            | accepted ps stq =>
                rw [hqo] at hqr; dsimp only at hqr
                injection hqr with heq
                rw [← heq]; exact ⟨ps, stq, hqo⟩

private theorem afterPrefix6_success_queries_accepted {C : Type} (a : Arith5 C) (d : AttemptData)
    (x : AspisRR.Public) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4)
    (op : OpeningResult6) (qr : QueryReceipt5)
    (hop : (eval H (afterPrefix6 a d x helper padding enc mask p)).2.opening = some op)
    (hcut : op.cut = .success)
    (hqr : op.queries = some qr) :
    ∃ ps stq, qr.outcome = .accepted ps stq := by
  unfold afterPrefix6 at hop
  cases hm : openingMaterial6 d x p.1 helper padding enc mask p.2 with
  | none => rw [hm] at hop; dsimp only [eval] at hop; cases hop
  | some val =>
      rcases val with ⟨m, ctx, seed, st⟩
      rw [hm] at hop
      rw [eval_bind, openingCode_eval] at hop; dsimp only [eval] at hop
      injection hop with hop'
      rw [← hop'] at hcut hqr
      exact closedOpening6_success_accepted a m x H d.variant st (nonceId d.coins.1) ctx seed qr hcut hqr

theorem list_ofFn_getD_eq {α : Type} (n : Nat) (l : List α) (d : α) (hl : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i.val d) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-! ## 3. Generic Run Components, Explicit `challengeOfRunGen`, and Named Rare Events -/

/-- Prelude evaluation pair `(reads, Prelude.Result)` of one generic `attemptCode21` run. -/
abbrev runPreludeGen {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    List (Bytes × State) × PVSim.Prelude.Result :=
  eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)

/-- Post-prelude `Result6` of one generic `attemptCode21` run. -/
abbrev runResult6Gen {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    Result6 :=
  let b := backbone21 s
  let d := attemptData7 (backbone21 s).data k store
  let r := runPreludeGen s H store k
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)).2

/-- Exact `(lam, chi)` drawn at rows 0 and 1 when the prelude accepted (`(0, 0)` otherwise). -/
def runLamChiGen {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    QM31 × QM31 :=
  let d := attemptData7 (backbone21 s).data k store
  match (runPreludeGen s H store k).2.outcome with
  | .Rejected _ => (0, 0)
  | .Accepted ready =>
      let tree := (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
      let z0 := (eval H (stepCode3 s.publicInput (lastState3 tree) 0 0 [])).2
      let z1 := (eval H (stepCode3 s.publicInput z0.state 1 0 [])).2
      (realRep z0.value, realRep z1.value)

/-- Exact raw circle parameters `(t0, t1)` drawn at rows 25 and 26 when circle sampling was reached. -/
def runCircleParamsGen {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    QM31 × QM31 :=
  match (runResult6Gen s H store k).priorResult.circle with
  | none => (0, 0)
  | some circ =>
      (realRep (Semantic.sample (((circ.rows[0]?).map Row4.squeezed).getD zero)),
       realRep (Semantic.sample (((circ.rows[1]?).map Row4.squeezed).getD zero)))

/-- Explicit map from one generic `attemptCode21` run `(s, H, store, k)` to `AttemptChallenge`. -/
def challengeOfRunGen {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) (k : Nat) :
    AttemptChallenge :=
  let lc := runLamChiGen s H store k
  let o := runResult6Gen s H store k
  let alpha : Fin 10 → QM31 :=
    match o.priorResult.sumcheck with
    | none => fun _ => 0
    | some sc => fun i => realRep (sc.cursor.alpha.getD i.val Semantic.zero)
  let t01 := runCircleParamsGen s H store k
  let (gam, kap, a0, a1, qs) : WideE × WideE × WideE × WideE × (Fin 22 ↪ Fin (4 * 65536)) :=
    match o.opening with
    | none => (0, 0, 0, 0, defaultQueries)
    | some op =>
        let g := match op.first[0]? with
          | none => (0 : WideE)
          | some b => PTOP.Satisfier.ext (gammaSample5 b.squeezed)
        let kp := match op.first[1]? with
          | none => (0 : WideE)
          | some b => PTOP.Satisfier.ext (ordinarySample5 b.squeezed)
        let al0 := match op.first[2]? with
          | none => (0 : WideE)
          | some b => PTOP.Satisfier.ext (ordinarySample5 b.squeezed)
        let al1 := match op.second with
          | none => (0 : WideE)
          | some b => PTOP.Satisfier.ext (ordinarySample5 b.squeezed)
        let qemb := match op.queries with
          | none => defaultQueries
          | some qr => match qr.outcome with
              | .exhausted _ => defaultQueries
              | .accepted ps _ => queriesEmbOfList ps
        (g, kp, al0, al1, qemb)
  { lam := lc.1
    chi := lc.2
    alpha := alpha
    t0 := t01.1
    t1 := t01.2
    gamma := gam
    kappa := kap
    alpha0 := a0
    alpha1 := a1
    queries := qs }

/-! ## 4. Generic Exact Refusal Link (Fast — Zero Unfolding of `rowOf`) -/

theorem attemptRunGen_prefix_eq {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) :
    prefixRun7 (attemptData7 (backbone21 s).data k store) s.publicInput
      ((eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).1 ++
        (eval H (afterPrelude614m (attemptData7 (backbone21 s).data k store) s.publicInput s.history s.helper
          (selectPadding14m s.fallbackPadding (padding21 s)
            (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2)
          (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5
          (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)))).1)
      s.helper
      (selectPadding14m s.fallbackPadding (padding21 s)
        (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2)
      (backbone21 s).encodeC2 (backbone21 s).maskSum =
      (eval H (prefixExecution9 (attemptData7 (backbone21 s).data k store) s.publicInput s.helper
        (selectPadding14m s.fallbackPadding (padding21 s)
          (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2)
        (backbone21 s).encodeC2 (backbone21 s).maskSum)).2 := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  have hfac := honestCode6_factor14m H b d pad
  have h1 : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1 = r.1 ++ q.1 := by
    have hb1 : b.publicInput = s.publicInput := rfl
    have hb2 : b.history = s.history := rfl
    have hb3 : b.helper = s.helper := rfl
    rw [hb1, hb2, hb3] at hfac
    rw [hfac, eval_bind, record_eval]
  change prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum = _
  rw [← h1]
  exact prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5

private theorem preludeProgram14m_eq (d : AttemptData) (x : AspisRR.Public) :
    preludeProgram14m d x =
      preludeCode ⟨x, d.variant⟩ d.witness d.coins d.encoder d.available d.store := rfl

private theorem prefixMaterial4_eq_of_prefixRun7 (d : AttemptData) (x : AspisRR.Public)
    (rs : List (Bytes × State)) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    prefixMaterial4 d x rs helper padding enc mask =
      match (prefixRun7 d x rs helper padding enc mask).1.outcome,
            (prefixRun7 d x rs helper padding enc mask).2 with
      | .Accepted r, some v => match v.outcome with
          | .stopped _ => none
          | .success s => some (restrictMaterial4 ⟨x, d.variant, d.witness, r, s⟩)
      | _, _ => none := by
  unfold prefixMaterial4 prefixRun7
  dsimp only
  cases (eval (received rs) (preludeCode ⟨x, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome <;>
    rfl

private theorem prefixExecution9_snd_eq (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (H : Hash) :
    (eval H (prefixExecution9 d x helper padding enc mask)).2 =
      match (eval H (preludeProgram14m d x)).2.outcome with
      | .Rejected _ => ((eval H (preludeProgram14m d x)).2, none)
      | .Accepted ready =>
          let p := (eval H (preludeProgram14m d x)).2
          let tree := (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
          let prior := p.trace.map EEvent.read ++ tree.events.map
            (fun e => .structured (relocate p.trace.length e))
          let v := (eval H (semanticCode x (nonceId d.coins.1) d.coins p.store ready
            (lastState3 tree) prior helper (Semantic.applyPadding padding) enc mask)).2
          (p, some v) := by
  unfold prefixExecution9
  rw [eval_bind]; dsimp only
  rw [← preludeProgram14m_eq]
  cases (eval H (preludeProgram14m d x)).2.outcome with
  | Rejected _ => rfl
  | Accepted ready =>
      rw [eval_bind]; dsimp only
      rw [eval_bind]; rfl

theorem prefixExecution9_rejected (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (H : Hash) (why : PVSim.Prelude.Rejection)
    (hr : (eval H (preludeProgram14m d x)).2.outcome = .Rejected why) :
    (eval H (prefixExecution9 d x helper padding enc mask)).2 =
      ((eval H (preludeProgram14m d x)).2, none) := by
  rw [prefixExecution9_snd_eq, hr]

theorem prefixExecution9_accepted (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (H : Hash) (ready : Ready)
    (hr : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    let p := (eval H (preludeProgram14m d x)).2
    let tree := (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2
    let prior := p.trace.map EEvent.read ++ tree.events.map
      (fun e => .structured (relocate p.trace.length e))
    let v := (eval H (semanticCode x (nonceId d.coins.1) d.coins p.store ready
      (lastState3 tree) prior helper (Semantic.applyPadding padding) enc mask)).2
    (eval H (prefixExecution9 d x helper padding enc mask)).2 = (p, some v) := by
  dsimp only
  rw [prefixExecution9_snd_eq, hr]

theorem prefixExecution9_accepted_bundle (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (H : Hash) (ready : Ready)
    (hr : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∃ (st : State) (v : Semantic.Run),
      lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2 = st ∧
      (eval H (prefixExecution9 d x helper padding enc mask)).2 =
        ((eval H (preludeProgram14m d x)).2, some v) ∧
      ((∀ pw, v.outcome ≠ .stopped (.prelude pw)) ∧
       (v.outcome = .stopped (.helper .activePole) →
         helper (eval H (stepCode3 x st 0 0 [])).2.value
           (eval H (stepCode3 x (eval H (stepCode3 x st 0 0 [])).2.state 1 0 [])).2.value =
           .error .activePole) ∧
       (∀ sem, v.outcome = .success sem →
         sem.lambda = (eval H (stepCode3 x st 0 0 [])).2.value ∧
         sem.chi = (eval H (stepCode3 x (eval H (stepCode3 x st 0 0 [])).2.state 1 0 [])).2.value ∧
         ∃ raw, helper (eval H (stepCode3 x st 0 0 [])).2.value
           (eval H (stepCode3 x (eval H (stepCode3 x st 0 0 [])).2.state 1 0 [])).2.value = .ok raw)) := by
  have hpe0 := prefixExecution9_accepted d x helper padding enc mask H ready hr
  dsimp only at hpe0
  have hspec := semanticCode_outcome_spec x (nonceId d.coins.1) d.coins
    (eval H (preludeProgram14m d x)).2.store ready
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
    ((eval H (preludeProgram14m d x)).2.trace.map EEvent.read ++
      (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
        (fun e => .structured (relocate (eval H (preludeProgram14m d x)).2.trace.length e)))
    helper (Semantic.applyPadding padding) enc mask H
  dsimp only at hspec
  exact ⟨_, _, rfl, hpe0, hspec⟩

private theorem eval_done_core {O : Type} (H : Hash) (a : O) :
    eval H (Program.done a) = ([], a) := rfl

theorem prefixExecution9_accepted_spec (d : AttemptData) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (H : Hash) (ready : Ready)
    (hr : (eval H (preludeProgram14m d x)).2.outcome = .Accepted ready) :
    ∃ v : Semantic.Run,
      (eval H (prefixExecution9 d x helper padding enc mask)).2 =
        ((eval H (preludeProgram14m d x)).2, some v) ∧
      v = (eval H (semanticCode x (nonceId d.coins.1) d.coins (eval H (preludeProgram14m d x)).2.store ready
        (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
        ((eval H (preludeProgram14m d x)).2.trace.map EEvent.read ++
          (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
            (fun e => .structured (relocate (eval H (preludeProgram14m d x)).2.trace.length e)))
        helper (Semantic.applyPadding padding) enc mask)).2 := by
  have hp : (eval H (prefixExecution9 d x helper padding enc mask)).2 =
      ((eval H (preludeProgram14m d x)).2, some (eval H (semanticCode x (nonceId d.coins.1) d.coins
        (eval H (preludeProgram14m d x)).2.store ready
        (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2)
        ((eval H (preludeProgram14m d x)).2.trace.map EEvent.read ++
          (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2.events.map
            (fun e => .structured (relocate (eval H (preludeProgram14m d x)).2.trace.length e)))
        helper (Semantic.applyPadding padding) enc mask)).2) := by
    unfold prefixExecution9
    rw [eval_bind]; dsimp only
    rw [← preludeProgram14m_eq, hr]
    dsimp only
    generalize (eval H (preludeProgram14m d x)).2 = p0
    rw [eval_bind]; dsimp only
    generalize (eval H (treeCode x (PVSim.PreludeJoin.input (nonceId d.coins.1) ready) 18)).2 = t
    rw [eval_bind]; dsimp only
    rw [eval_done_core]
  exact ⟨_, hp, rfl⟩

private theorem afterPrefix6_priorResult {C : Type} (a : Arith5 C) (d : AttemptData)
    (x : AspisRR.Public) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    (eval H (afterPrefix6 a d x helper padding enc mask p)).2.priorResult = p.2 := by
  unfold afterPrefix6
  cases openingMaterial6 d x p.1 helper padding enc mask p.2 with
  | none => rfl
  | some val =>
      rcases val with ⟨m, ctx, seed, st⟩
      rw [eval_bind]; rfl

private theorem prefixRun7_honestCode3_eq (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    prefixRun7 d x (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).1
        helper padding enc mask =
      (eval H (prefixExecution9 d x helper padding enc mask)).2 := by
  rw [prefixRun7_as_execution9]
  have hsub : ∀ av ∈ (eval H (prefixExecution9 d x helper padding enc mask)).1,
      av ∈ (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).1 := by
    rw [prefixExecution9_trace d x h H helper padding enc mask]
    exact fun _ h => h
  exact congrArg Prod.snd (received_subprogram9 H _ _ hsub)

private theorem honestCode3_fst_eq_prelude_append (d : AttemptData) (x : AspisRR.Public)
    (h : AspisRR.History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let r := eval H (preludeProgram14m d x)
    let q3 := eval H (afterPrelude314m d x h helper padding enc mask r)
    (eval H (honestCode3 (fun _ : Unit => d) () x h helper padding enc mask)).1 = r.1 ++ q3.1 := by
  intro r q3
  unfold honestCode3
  rw [eval_bind, record_eval]; dsimp only
  rw [← preludeProgram14m_eq]
  change r.1 ++ _ = r.1 ++ q3.1
  congr 1

theorem afterPrelude614m_success_queries_accepted {C D : Type} (d : AttemptData)
    (x : AspisRR.Public) (h : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × PVSim.Prelude.Result) (op : OpeningResult6) (qr : QueryReceipt5)
    (hop : (eval H (afterPrelude614m d x h helper padding enc mask a4 a5 r)).2.opening = some op)
    (hcut : op.cut = .success) (hqr : op.queries = some qr) :
    ∃ ps stq, qr.outcome = .accepted ps stq := by
  unfold afterPrelude614m at hop
  rw [eval_bind, record_eval] at hop; dsimp only at hop
  rw [eval_bind, record_eval] at hop; dsimp only at hop
  exact afterPrefix6_success_queries_accepted a5 d x H helper padding enc mask _ op qr hop hcut hqr

theorem afterPrefix4Gen_eq_suffix {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat)
    (ready : Ready) (sem : Semantic.Success) (v : Semantic.Run)
    (hpre : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Accepted ready)
    (hpe :
      let b := backbone21 s
      let d := attemptData7 (backbone21 s).data k store
      let p := (eval H (preludeProgram14m d s.publicInput)).2
      let pad := selectPadding14m s.fallbackPadding (padding21 s) p
      (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 = (p, some v))
    (hsem : v.outcome = .success sem) :
    let b := backbone21 s
    let d := attemptData7 (backbone21 s).data k store
    let r := runPreludeGen s H store k
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    let m : Material4 := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
    let q3 := eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)
    (runResult6Gen s H store k).priorResult =
      (eval H (suffixCode4 b.arith4 (b.arith4.columns (restrictMaterial4 m)) m.semantic
        s.publicInput q3.2)).2 := by
  intro b d r pad m q3
  have hpr3 : prefixRun7 d s.publicInput (r.1 ++ q3.1) s.helper pad b.encodeC2 b.maskSum =
      (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 := by
    have h3f := honestCode3_fst_eq_prelude_append d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum
    dsimp only at h3f
    have h3f' : (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum)).1 = r.1 ++ q3.1 := h3f
    rw [← h3f']
    exact prefixRun7_honestCode3_eq d s.publicInput s.history H s.helper pad b.encodeC2 b.maskSum
  dsimp only at hpe
  have hpm : prefixMaterial4 d s.publicInput (r.1 ++ q3.1) s.helper pad b.encodeC2 b.maskSum = some m := by
    rw [prefixMaterial4_eq_of_prefixRun7, hpr3, hpe]
    dsimp only
    rw [hpre]
    dsimp only
    rw [hsem]
  have hrr6 : (runResult6Gen s H store k).priorResult =
      (eval H (afterPrefix4 b.arith4 d s.publicInput s.helper pad b.encodeC2 b.maskSum
        (r.1 ++ q3.1, q3.2))).2 := by
    change (eval H (afterPrelude614m d s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5 r)).2.priorResult = _
    unfold afterPrelude614m
    rw [eval_bind, record_eval]; dsimp only
    rw [eval_bind, record_eval]; dsimp only
    exact afterPrefix6_priorResult b.arith5 d s.publicInput H s.helper pad b.encodeC2 b.maskSum _
  rw [hrr6]
  unfold afterPrefix4
  dsimp only
  rw [hpm]

theorem postQuery21_refused_iff {C D : Type} (s : CallInputs21 C D)
    (badPole : QM31 → Finset QM31)
    (htg : s.traceGuard = realModelTraceGuard)
    (hg4 : s.guard4 = realModelGuard4)
    (hpc : s.publicCheck = realModelNonDegenerateCheck)
    (out : AttemptOutcome21) (ch : PublicChallenges7) (pub : Publication)
    (x : AttemptChallenge)
    (hout : out = postQuery21 s ch pub)
    (hnot_pole : x.chi ∉ badPole x.lam)
    (hnot_circ : realCircleOf false x.t0 ≠ realCircleOf true x.t1)
    (hnot_early :
      ExtraFullRank (x.alpha 8) (x.alpha 9) ∧
      PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∧
      PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)))
    (hguards :
      realModelTraceGuard ch = realModelTraceGuard (toRealPublicChallenges7 x) ∧
      realModelGuard4 ch = realModelGuard4 (toRealPublicChallenges7 x) ∧
      realModelNonDegenerateCheck ch = realModelNonDegenerateCheck (toRealPublicChallenges7 x)) :
    (∃ why, out = .refused why) ↔
      out = .refused .maskExhausted ∨
      out = .refused .dExhausted ∨
      out = .refused .queryExhausted ∨
      RefusedReal badPole x := by
  unfold postQuery21 at hout
  rw [htg, hg4, hpc, hguards.1, hguards.2.1, hguards.2.2] at hout
  cases h1 : realModelTraceGuard (toRealPublicChallenges7 x) with
  | false =>
      rw [h1] at hout; simp only [Bool.not_false, ↓reduceIte] at hout
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))))),
        fun _ => ⟨.traceGuard, hout⟩⟩
  | true =>
      rw [h1] at hout; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
      cases h2 : realModelGuard4 (toRealPublicChallenges7 x) with
      | false =>
          rw [h2] at hout; simp only [Bool.not_false, ↓reduceIte] at hout
          exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))))),
            fun _ => ⟨.guard4, hout⟩⟩
      | true =>
          rw [h2] at hout; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout
          cases h3 : realModelNonDegenerateCheck (toRealPublicChallenges7 x) with
          | false =>
              rw [h3] at hout; simp only [Bool.false_eq_true, ↓reduceIte] at hout
              exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))))))),
                fun _ => ⟨.publicCheck, hout⟩⟩
          | true =>
              rw [h3] at hout; simp only [↓reduceIte] at hout
              constructor
              · rintro ⟨why, href⟩; rw [hout] at href; cases href
              · rintro (hm | hd | hqex | hrr)
                · rw [hout] at hm; cases hm
                · rw [hout] at hd; cases hd
                · rw [hout] at hqex; cases hqex
                · exfalso
                  rcases hrr with hp | hc | he | h16 | h3' | htg' | hg4' | hnd'
                  · exact hnot_pole hp
                  · exact hnot_circ hc
                  · exact he hnot_early.1
                  · exact h16 hnot_early.2.1
                  · exact h3' hnot_early.2.2
                  · rw [h1] at htg'; cases htg'
                  · rw [h2] at hg4'; cases hg4'
                  · rw [h3] at hnd'; cases hnd'


end CpLink
end
