import R2LAsm2CampaignGen
import MsFinalProvider
import WireMultiInstances

/-! # R2LAsm2MsFinal — Real-World `MsFinal.provider` & `providerWithAG`-Compatible Reduction

Imports ONLY `R2LAsm2CampaignGen`, `MsFinalProvider`, `WireMultiInstances` (no `ProverAspis`,
no `MfFixAvail`, no `MfFixFinal`).

Post-Lead-Update (3 Dec 05:15 UTC):
1. Proves `honestCallGuarded21_history_indep`: the model's `CallResult21` (outcome and next store)
   is completely independent of `s.history` (which enters only into `JointCall.table`, never read
   by `afterPrefix4`, `afterPrefix6`, `assemble8`, or `finishAttempt21`).
2. Defines `rowCanonicalInput rows j := rowCallInput rows j (rows j).witness (rows j).publicInput (rows j).wallet.history`
   and proves `rowCanonicalInput_publicPrecheck21` unconditionally from `sourcePublicCheck`.
3. Restates `real_provider_obs_eq_with_call` with `distinct` and a **per-row** `hcallEq`
   quantified ONLY over `idx : Fin m` (at `(rows idx).witness` and `(rows idx).publicInput`),
   never over arbitrary `w`, `x`, or `h`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Asm2

open Classical
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23 PVSim.Round23.Provenance AspisRR.Repaired
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal

private abbrev Wire := ManySpend.AttSampler.Wire

/-- Exact call-input constructor used by `MsFinal.provider` (`providerWithAG`) at row `j`,
witness `w`, public input `x`, and wallet history `h`. -/
def rowCallInput {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (h : AspisRR.History) :=
  let row := rows j
  let P := row.protocol
  ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
    P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 row.aw row.ae w x h

/-- Canonical per-row call input: the row's own witness, public input, and wallet history. -/
def rowCanonicalInput {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m) :=
  rowCallInput rows j (rows j).witness (rows j).publicInput (rows j).wallet.history

theorem rowCallInput_with_history {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m)
    (w : ManySpend.Witness F) (x : AspisRR.Public) (h0 h : AspisRR.History) :
    rowCallInput rows j w x h = { rowCallInput rows j w x h0 with history := h } :=
  rfl

theorem rowCanonicalInput_publicPrecheck21 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (j : Fin m)
    (hwf : sourcePublicCheck (rows j).publicInput = true) (pc : PC50) :
    publicPrecheck21 (withCoins50 (rowCanonicalInput rows j) pc) = true := by
  simp only [publicPrecheck21, withCoins50, rowCanonicalInput, rowCallInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23, hwf, decide_true, Bool.true_and]

private theorem afterPrelude314m_history_indep
    (H : Hash) (d : AttemptData) (x : AspisRR.Public) (h h' : AspisRR.History)
    (helper : PVSim.Semantic.Helper) (padding : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (r : List (Bytes × State) × PVSim.Prelude.Result) :
    let q1 := eval H (afterPrelude314m d x h' helper padding enc mask r)
    let q2 := eval H (afterPrelude314m d x h helper padding enc mask r)
    q1.1 = q2.1 ∧ q1.2.privateRun = q2.2.privateRun := by
  unfold afterPrelude314m
  cases hr : r.2.outcome with
  | Rejected why =>
    simp only [hr, eval, call3, PVSim.ConsumerBridge.toCall, and_self]
  | Accepted ready =>
    simp only [hr, eval_bind, eval, call3, PVSim.ConsumerBridge.toCall, and_self]

private theorem afterPrefix4_history_indep {C : Type} (H : Hash) (a : Arith4 C)
    (d : AttemptData) (x : AspisRR.Public) (helper : PVSim.Semantic.Helper)
    (padding : PVSim.Semantic.Padding) (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (p1 p2 : List (Bytes × State) × JointCall SRun)
    (h1 : p1.1 = p2.1) (h2 : p1.2.privateRun = p2.2.privateRun) :
    let q1 := eval H (afterPrefix4 a d x helper padding enc mask p1)
    let q2 := eval H (afterPrefix4 a d x helper padding enc mask p2)
    q1.1 = q2.1 ∧ q1.2.cut = q2.2.cut ∧ q1.2.sumcheck = q2.2.sumcheck ∧
    q1.2.circle = q2.2.circle ∧ q1.2.priorCall.privateRun = q2.2.priorCall.privateRun := by
  unfold afterPrefix4
  rw [h1]
  cases prefixMaterial4 d x p2.1 helper padding enc mask with
  | none =>
    simp only [eval, h2, and_self]
  | some m =>
    unfold suffixCode4
    simp only [eval_bind]
    cases (eval H (sumcheckCode a (a.columns (restrictMaterial4 m)) m.semantic x 10 0
      (initialCursor4 a (a.columns (restrictMaterial4 m)) m.semantic))).2.cut with
    | some why =>
      simp only [eval, finishSum4, h2, and_self]
    | none =>
      simp only [eval_bind, eval, finishCircle4, h2, and_self]

private theorem afterPrefix6_history_indep {C : Type} (H : Hash) (a : Arith5 C)
    (d : AttemptData) (x : AspisRR.Public) (helper : PVSim.Semantic.Helper)
    (padding : PVSim.Semantic.Padding) (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (p1 p2 : List (Bytes × State) × Result4)
    (h1 : p1.1 = p2.1) (hcut : p1.2.cut = p2.2.cut)
    (hsc : p1.2.sumcheck = p2.2.sumcheck) (hcirc : p1.2.circle = p2.2.circle)
    (hpr : p1.2.priorCall.privateRun = p2.2.priorCall.privateRun) :
    let q1 := eval H (afterPrefix6 a d x helper padding enc mask p1)
    let q2 := eval H (afterPrefix6 a d x helper padding enc mask p2)
    q1.1 = q2.1 ∧ q1.2.opening = q2.2.opening ∧
    q1.2.priorResult.cut = q2.2.priorResult.cut ∧
    q1.2.priorResult.sumcheck = q2.2.priorResult.sumcheck ∧
    q1.2.priorResult.circle = q2.2.priorResult.circle ∧
    q1.2.priorResult.priorCall.privateRun = q2.2.priorResult.priorCall.privateRun := by
  unfold afterPrefix6
  have hom : openingMaterial6 d x p1.1 helper padding enc mask p1.2 =
      openingMaterial6 d x p2.1 helper padding enc mask p2.2 := by
    unfold openingMaterial6
    rw [h1, hcut, hsc, hcirc]
  rw [hom]
  cases openingMaterial6 d x p2.1 helper padding enc mask p2.2 with
  | none =>
    simp only [eval, hcut, hsc, hcirc, hpr, and_self]
  | some v =>
    rcases v with ⟨m, ctx, seed, s⟩
    simp only [eval_bind, eval, hcut, hsc, hcirc, hpr, and_self]

private theorem assemble8_congr (o1 o2 : Result6) (op : OpeningResult6) (qs : List Nat)
    (hsc : o1.priorResult.sumcheck = o2.priorResult.sumcheck)
    (hcirc : o1.priorResult.circle = o2.priorResult.circle)
    (hpr : o1.priorResult.priorCall.privateRun = o2.priorResult.priorCall.privateRun) :
    assemble8 o1 op qs = assemble8 o2 op qs := by
  unfold assemble8 Result4.rows
  rw [hsc, hcirc, hpr]

private theorem afterPrelude614m_history_indep {C D : Type} (H : Hash)
    (d : AttemptData) (x : AspisRR.Public) (h h' : AspisRR.History)
    (helper : PVSim.Semantic.Helper) (padding : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum)
    (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × PVSim.Prelude.Result) :
    let q1 := eval H (afterPrelude614m d x h' helper padding enc mask a4 a5 r)
    let q2 := eval H (afterPrelude614m d x h helper padding enc mask a4 a5 r)
    q1.1 = q2.1 ∧ q1.2.opening = q2.2.opening ∧
    q1.2.priorResult.cut = q2.2.priorResult.cut ∧
    q1.2.priorResult.sumcheck = q2.2.priorResult.sumcheck ∧
    q1.2.priorResult.circle = q2.2.priorResult.circle ∧
    q1.2.priorResult.priorCall.privateRun = q2.2.priorResult.priorCall.privateRun := by
  unfold afterPrelude614m
  simp only [eval_bind, record_eval]
  set q3_1 := eval H (afterPrelude314m d x h' helper padding enc mask r)
  set q3_2 := eval H (afterPrelude314m d x h helper padding enc mask r)
  have hb3 : q3_1.1 = q3_2.1 ∧ q3_1.2.privateRun = q3_2.2.privateRun :=
    afterPrelude314m_history_indep H d x h h' helper padding enc mask r
  set p3_1 := (r.1 ++ q3_1.1, q3_1.2)
  set p3_2 := (r.1 ++ q3_2.1, q3_2.2)
  set q4_1 := eval H (afterPrefix4 a4 d x helper padding enc mask p3_1)
  set q4_2 := eval H (afterPrefix4 a4 d x helper padding enc mask p3_2)
  have hb4 := afterPrefix4_history_indep H a4 d x helper padding enc mask p3_1 p3_2
    (congrArg (r.1 ++ ·) hb3.1) hb3.2
  set p4_1 := (p3_1.1 ++ q4_1.1, q4_1.2)
  set p4_2 := (p3_2.1 ++ q4_2.1, q4_2.2)
  have hp4_1 : p4_1.1 = p4_2.1 := by
    show (r.1 ++ q3_1.1) ++ q4_1.1 = (r.1 ++ q3_2.1) ++ q4_2.1
    rw [hb3.1, hb4.1]
  have hb6 := afterPrefix6_history_indep H a5 d x helper padding enc mask p4_1 p4_2
    hp4_1 hb4.2.1 hb4.2.2.1 hb4.2.2.2.1 hb4.2.2.2.2
  refine ⟨?_, hb6.2.1, hb6.2.2.1, hb6.2.2.2.1, hb6.2.2.2.2.1, hb6.2.2.2.2.2⟩
  rw [hb3.1, hb4.1, hb6.1]

private theorem finishAttempt21_congr {C D : Type} (s : CallInputs21 C D)
    (h' : AspisRR.History) (d : AttemptData) (pad : PVSim.Semantic.Padding)
    (rs : List (Bytes × State)) (o1 o2 : Result6)
    (hop : o1.opening = o2.opening)
    (hcut : o1.priorResult.cut = o2.priorResult.cut)
    (hsc : o1.priorResult.sumcheck = o2.priorResult.sumcheck)
    (hcirc : o1.priorResult.circle = o2.priorResult.circle)
    (hpr : o1.priorResult.priorCall.privateRun = o2.priorResult.priorCall.privateRun) :
    finishAttempt21 { s with history := h' } d pad rs o1 = finishAttempt21 s d pad rs o2 := by
  rcases o1 with ⟨⟨pc1, sc1, circ1, cut1⟩, op1⟩
  rcases o2 with ⟨⟨pc2, sc2, circ2, cut2⟩, op2⟩
  dsimp only at hop hcut hsc hcirc hpr
  subst hop hcut hsc hcirc
  unfold finishAttempt21
  dsimp only
  have henc : (backbone21 { s with history := h' }).encodeC2 = (backbone21 s).encodeC2 := rfl
  have hmsk : (backbone21 { s with history := h' }).maskSum = (backbone21 s).maskSum := rfl
  rw [henc, hmsk]
  congr 1
  cases (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum) with
  | mk p1 p2 =>
    dsimp only
    cases p1.outcome with
    | Rejected _ => rfl
    | Accepted _ =>
      cases p2 with
      | none => rfl
      | some run =>
        dsimp only
        cases run.outcome with
        | stopped _ => rfl
        | success sem =>
          dsimp only
          cases cut1 with
          | «prefix» => rfl
          | sumcheck why => cases why <;> rfl
          | equalCirclePoints => rfl
          | success =>
            dsimp only
            cases op1 with
            | none => rfl
            | some op =>
              dsimp only
              cases op.cut with
              | variant => rfl
              | weightsAllocation => rfl
              | evaluationAllocation => rfl
              | queryExhausted => rfl
              | success =>
                dsimp only
                cases sc1 with
                | none => rfl
                | some sc =>
                  cases circ1 with
                  | none => rfl
                  | some circ =>
                    dsimp only
                    cases challenges7 sem sc circ op with
                    | none => rfl
                    | some c =>
                      dsimp only [postQuery21]
                      rw [assemble8_congr ⟨⟨pc1, some sc, some circ, .success⟩, some op⟩
                        ⟨⟨pc2, some sc, some circ, .success⟩, some op⟩ op c.queries rfl rfl hpr]

/-- `attemptCode21` is completely independent of `s.history` (both reads and result). -/
theorem attemptCode21_history_indep {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (h' : AspisRR.History) (k : Nat) (store : Store) :
    eval H (attemptCode21 { s with history := h' } k store) =
      eval H (attemptCode21 s k store) := by
  unfold attemptCode21
  have hdata : (backbone21 { s with history := h' }).data = (backbone21 s).data := rfl
  have henc : (backbone21 { s with history := h' }).encodeC2 = (backbone21 s).encodeC2 := rfl
  have hmsk : (backbone21 { s with history := h' }).maskSum = (backbone21 s).maskSum := rfl
  have ha4 : (backbone21 { s with history := h' }).arith4 = (backbone21 s).arith4 := rfl
  have ha5 : (backbone21 { s with history := h' }).arith5 = (backbone21 s).arith5 := rfl
  have hpad : padding21 { s with history := h' } = padding21 s := rfl
  simp only [eval_bind, record_eval, eval, hdata, henc, hmsk, ha4, ha5, hpad]
  set b := backbone21 s
  set d := attemptData7 b.data k store
  set r := eval H (preludeProgram14m d s.publicInput)
  set pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  have hb6 := afterPrelude614m_history_indep H d s.publicInput s.history h'
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r
  rcases hb6 with ⟨hreads, hop, hcut, hsc, hcirc, hpr⟩
  refine Prod.ext (by simp only [hreads]) ?_
  rw [hreads]
  exact finishAttempt21_congr s h' d pad
    (r.1 ++ (eval H (afterPrelude614m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r)).1)
    _ _ hop hcut hsc hcirc hpr

theorem callCode21_history_indep {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (h' : AspisRR.History) :
    ∀ (fuel k : Nat) (store : Store),
      (eval H (callCode21 { s with history := h' } fuel k store)).2 =
        (eval H (callCode21 s fuel k store)).2 := by
  intro fuel
  induction fuel with
  | zero => intro k store; rfl
  | succ fuel ih =>
    intro k store
    rw [callCode_eval21, callCode_eval21]
    simp only [callAnswers21, attemptAnswers21]
    have ha := attemptCode21_history_indep H s h' k store
    rw [ha]
    cases (eval H (attemptCode21 s k store)).2.outcome with
    | published _ => rfl
    | terminal _ => rfl
    | refused _ =>
      rw [← callCode_eval21, ← callCode_eval21]
      exact congrArg (prependAttempt21 k (eval H (attemptCode21 s k store)).1 (eval H (attemptCode21 s k store)).2)
        (ih (k + 1) (eval H (attemptCode21 s k store)).2.store)

/-- `honestCallGuarded21`'s `CallResult21` (outcome and next store) does not depend on `s.history`. -/
theorem honestCallGuarded21_history_indep {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (h' : AspisRR.History) (store : Store) :
    (eval H (honestCallGuarded21 { s with history := h' } store)).2 =
      (eval H (honestCallGuarded21 s store)).2 := by
  rw [honestCallGuarded_eval21, honestCallGuarded_eval21]
  have hp : publicPrecheck21 { s with history := h' } = publicPrecheck21 s := rfl
  rw [hp]
  by_cases hpre : publicPrecheck21 s = true
  · simp only [hpre, ↓reduceIte]
    rw [← callCode_eval21, ← callCode_eval21]
    exact callCode21_history_indep H s h' 8 0 store
  · simp only [hpre, Bool.false_eq_true, ↓reduceIte, precheckFailure21]

/-- Real-world observation equality for ANY `ProgProvider` whose real-world fields match
`MsFinal.provider attAdapter` (covers both `MsFinal.provider` and `MfFix.providerWithAG`).
`hcallEq` is required ONLY per row `idx : Fin m` at `(rows idx).witness` and `(rows idx).publicInput`. -/
theorem real_provider_obs_eq_with_call
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire
      Bytes State Unit WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows))
    (hpub : ∀ fam c r, RP.base.publicOf fam c r = r.publicInput)
    (hallowEq : ∀ c r, RP.base.allowed c r = Allowed (Multi.schedulePolicy rows entry) r)
    (hrelEq : ∀ x w, RP.base.relation x w = rel.relation x w)
    (hobs : ∀ q a st, (RP.base.observeRead q a st).nonces = st.nonces)
    (hsamp : ∀ i c r x st sc, RP.base.sampler i c r x st sc = .done (sc.realCoins, st))
    (hinit : RP.base.initial = st0)
    (hwit : ∀ fam c r, RP.base.witnessFor fam c r = Multi.scheduleFamily rows entry r.note)
    (hcodeEq : ∀ i c r x w pc st seed,
      RP.base.code i c r x w pc st seed =
        (MsFinal.provider attAdapter rows fallback entry side rel st0 simInitial
          cost charges serialize exposed).base.code i c r x w pc st seed)
    (callFn : Fin m → AspisRR.Public → Hash → PC50 → Store → Reply Wire × Store)
    (hcallEq : ∀ (idx : Fin m) (H : Hash) (pc : PC50) (store : Store),
      sourcePublicCheck (rows idx).publicInput = true →
      callFn idx (rows idx).publicInput H pc store =
        let z := eval H (honestCallGuarded21 (withCoins50 (rowCanonicalInput rows idx) pc) store)
        (AttProvider.nativeReply serialize (rows idx).publicInput pc z.2, z.2.store))
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    campaignLoopGen
      (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
      (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
      rel.relation
      (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
      env d C () st0.nonces 0 0 0 =
    pobservation (pexecution RP env .real () C d) := by
  have h0 := pobservation_pexecution_real_eq_gen RP WalletStore.nonces
    (fun _ _ r => r.publicInput)
    (fun _ r => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun sc => sc.realCoins)
    (fun _ _ _ x H sc store => callFn (Multi.lookup rows fallback x) x H sc.realCoins store)
    hpub hallowEq hrelEq hobs hsamp
    (fun d' i c r st hallow => by
      cases c
      let idx := Multi.lookup rows fallback r.publicInput
      let pc := (d'.samplerCoins i).realCoins
      let w := Multi.scheduleFamily rows entry r.note
      have hidx : idx = entry r.note := Multi.allowed_lookup rows fallback entry distinct r hallow
      have hx : r.publicInput = (rows idx).publicInput := by
        rw [hallow.2, hidx]
      have hw : w = (rows idx).witness := by
        change (rows (entry r.note)).witness = (rows idx).witness
        rw [hidx]
      have hwf : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hallow.1
      have hnr := WireMulti.nativeCode_run attAdapter pivot (rows idx).protocol.g
        (rows idx).protocol.base (rows idx).protocol.words (protocolLayout (rows idx).protocol)
        (rows idx).protocol.tower (rows idx).protocol.ext (rows idx).protocol.terminal
        (rows idx).protocol.queryPoint (rows idx).protocol.foldPoint
        (rows idx).protocol.earlyGuard (rows idx).protocol.traceGuard (rows idx).protocol.guard4
        (rows idx).protocol.domain (rows idx).aw (rows idx).ae serialize
        i r r.publicInput w pc st (Multi.projectSeed (WireMulti.protocols rows) idx (d'.codeCoins i))
        d'.oracle
      dsimp only
      rw [hcodeEq, hwit]
      have hfst : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Ctx := Unit) (.code i)
          ((MsFinal.provider attAdapter rows fallback entry side rel st0 simInitial
            cost charges serialize exposed).base.code i () r r.publicInput w pc st (d'.codeCoins i))).run d'.oracle).1 =
          let z := eval d'.oracle (honestCallGuarded21 (withCoins50 (rowCallInput rows idx w r.publicInput st.history) pc) st.nonces)
          (AttProvider.nativeReply serialize r.publicInput pc z.2,
            {(retainReads st z.1) with nonces := z.2.store}) :=
        congrArg Prod.fst hnr
      have hhist :
          (eval d'.oracle (honestCallGuarded21 (withCoins50 (rowCallInput rows idx (rows idx).witness (rows idx).publicInput st.history) pc) st.nonces)).2 =
          (eval d'.oracle (honestCallGuarded21 (withCoins50 (rowCanonicalInput rows idx) pc) st.nonces)).2 :=
        honestCallGuarded21_history_indep d'.oracle (withCoins50 (rowCanonicalInput rows idx) pc) st.history st.nonces
      have hce := hcallEq idx d'.oracle pc st.nonces hwf
      rw [hfst]
      dsimp only
      rw [hx, hw, hhist, Multi.lookup_entry rows fallback distinct idx]
      change _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).1 ∧
        _ = (callFn idx (rows idx).publicInput d'.oracle pc st.nonces).2
      rw [hce]
      exact ⟨rfl, rfl⟩)
    env () C d
  rw [hinit] at h0
  exact h0

#print axioms rowCanonicalInput_publicPrecheck21
#print axioms attemptCode21_history_indep
#print axioms honestCallGuarded21_history_indep
#print axioms real_provider_obs_eq_with_call

end PTOP.R2L.Asm2
end
