import PlatformWord
import CpAlignModelSemA

/-!
# CpAlign Stages 5–17 Model-to-Model Assembly (`CpAlignModelSem`)

Part B + final assembly for **Stages 5–17** (semantic sumcheck rounds 15..24, `alpha[0..9]`,
circle endpoints rows 25..26, `z0`/`z1`, Check 7 `z0 ≠ z1`, and all published semantic records
`0..26`). Imports `CpAlignModelSemA` (Stages 5–14). Pure model-to-model — zero `ProverAspis.verifier`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.HonestExplicitAcceptW17
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningClaims
open AspisRefine.HonestOpeningRows AspisRefine.HonestOpeningFolds
open AspisRefine.HonestWordPacking AspisRefine.HonestStoredRoots
open AspisRefine.NodeMerkleW14 AspisRefine.PayloadW10 AspisRefine.IdentifyW6
open AspisRefine.ComposeW8 AspisRefine.G37 AspisRefine.TraceLink
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.ConsumerBridge
open PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P PTOP.ComposeReadback49P
open PTOP.AspisPrivacyCertificate50P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot

/-! ## 1. Complete Stages 5–17 Model-to-Model Alignment Structure -/

structure ModelSemAligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) : Prop where
  hp_eq : pvPairOfRun H (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 =
    readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw)
  hsalts : ∀ t : Fin 3, ∀ i < 2 ^ 18,
    (g32Rand c pc H k8).salts t.val i =
      if t.val = 0 then readyRaw.c1Salt i
      else if t.val = 1 then readyRaw.c2Salt i
      else PVSim.Prelude.answer H
        (PVSim.Prelude.saltFrame H (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.saltSeed 0x72 i)
  offPole :
    let B := g32B c x w hwh pc H k8
    HonestCopyHelper.OffPole
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 0)))
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 1)))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (g32T x w hwh))
  c1_leaf_eq :
    ∀ i < 2 ^ 18, readyRaw.payload i = MixedLeafEncoding.encodeC1 (HonestWordPacking.c1 (g32C1w c x w hwh pc H k8) i)
  c2_leaf_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ∀ i < 2 ^ 18,
      (backbone21 (attemptInput c pc)).encodeC2 (restrictReady q.ready) q.sem.helper i =
        MixedLeafEncoding.encodeC2 (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)) i)
  r0_eq : modelPub.roots.1 = g32R0 c x w hwh pc H k8
  r1_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    modelPub.roots.2.1 = root1OfN AspisRR.RoundKS23.node H
      (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))) (g32Rand c pc H k8).salts
  chal_sem :
    let B := g32B c x w hwh pc H k8
    q.sem.lambda = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 0))) ∧
    q.sem.chi = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 1))) ∧
    (∀ j : Fin 13, q.sem.later[j.val]? =
      some (q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (2 + j.val)))))) ∧
    q.sc.cursor.alpha = List.ofFn (fun i : Fin 10 =>
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val)))))
  cols_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let h1H := h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
    let C_pv := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
      (MRep q.sem.lambda) (MRep q.sem.chi)
    (∀ n, 2 ≤ n → n ≤ 33 →
      h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf n) = h1H) ∧
    (∀ (l : Fin 29) (i : Fin 1024),
      wideEquiv.symm ((coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
        (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2) l i).val) =
        Native.embedding (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l) i))
  circ_eq :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let z0W := readChal (Pf 27) 25
    let z1W := readChal (Pf 27) 26
    H (OpeningFrame5.start 2 q.circ.state).address = (chalAt [] H pub B 26).2 ∧
    (HonestOpeningRows.circles z0W z1W 0).val.1 = wideEquiv (Native.embedding (MRep q.circ.z0.1)) ∧
    (HonestOpeningRows.circles z0W z1W 0).val.2 = wideEquiv (Native.embedding (MRep q.circ.z0.2)) ∧
    (HonestOpeningRows.circles z0W z1W 1).val.1 = wideEquiv (Native.embedding (MRep q.circ.z1.1)) ∧
    (HonestOpeningRows.circles z0W z1W 1).val.2 = wideEquiv (Native.embedding (MRep q.circ.z1.2)) ∧
    q.circ.z0 ≠ q.circ.z1 ∧
    ¬ RefusedEqualCirclePoints (Pf 27)
  sem_records_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let semF := HonestStoredRoots.setRoot
      (semOf Pf (g32SemRaw c x w hwh pc H k8))
      (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
        (g32Rand c pc H k8).salts)
    let oF := oOf Pf (g32OpenRule c x w hwh pc H k8)
    (∀ r, (r < 2 ∨ (3 ≤ r ∧ r < 14)) → semanticPayloadOf modelPub.roots.2.1 modelPub.records r = (0, [])) ∧
    semanticPayloadOf modelPub.roots.2.1 modelPub.records 2 =
      (1, bytes (root1OfN AspisRR.RoundKS23.node H
        (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))) (g32Rand c pc H k8).salts)) ∧
    semanticPayloadOf modelPub.roots.2.1 modelPub.records 14 =
      (3, encodeLow (SemanticPayloadView.claimPayloadAt14 semF)) ∧
    (∀ j : Fin 10, semanticPayloadOf modelPub.roots.2.1 modelPub.records (15 + j.val) =
      (2, FixedWidthDecoder.encode encodeLow (SemanticPayloadView.coeffAt semF j))) ∧
    semanticPayloadOf modelPub.roots.2.1 modelPub.records 25 =
      (4, SelectedFieldSequenceCodec.encodeLow oF.row25) ∧
    semanticPayloadOf modelPub.roots.2.1 modelPub.records 26 =
      (5, SelectedFieldSequenceCodec.encodeLow oF.row26)

/-! ## 2. Small Standalone Helpers for Records & Circle Rows -/

private theorem rhoOf_eq_unlift_of_im_zero (z : WideExact) (hz : z.im = 0) :
    SelectedChallengeMap.rhoOf z = PayloadW10.unlift z := by
  have hex : ∃ q : QM31Exact, IdentifyW6.lift q = z := by
    refine ⟨z.re, ?_⟩
    cases z with | mk re im => dsimp only at hz; subst hz; rfl
  unfold PayloadW10.unlift SelectedChallengeMap.rhoOf
  rw [dite_eq_left hex]
  exact (congrArg (·.re) (Classical.choose_spec hex)).symm

private theorem chalVal_im_zero_of_row_le26 (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (i : Nat) (h1 : 1 ≤ i) (h26 : i ≤ 26)
    (mb : SelectedTranscriptParams.Message)
    (hm : LiteralTranscript.erase (msgAt [] H pub B i) = .payload mb) :
    (chalVal (chalAt [] H pub B i)).im = 0 := by
  rw [chalAt_eq_samp, LiteralByteSampler.eval_eq]
  by_cases hi26 : i = 26
  · subst hi26
    simp only [mapView, LiteralTranscript.samp, hm, UnifiedSampler.row_reseed,
      DuplexSamplers.reseeded_eval, chalVal, TranscriptView.liftChallenge,
      SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma,
      show (26 : Nat) ≠ 27 by omega, show ¬ ((26 : Nat) = 28 ∨ 26 = 29 ∨ 26 = 30) by omega,
      show (26 : Nat) ≠ 31 by omega, ↓reduceIte, R0P.SemSource.semChal]
    rfl
  · simp only [mapView, LiteralTranscript.samp, hm,
      UnifiedSampler.row_ordinary _ _ i (by omega) hi26 (by omega),
      DuplexSamplers.plain_eval, chalVal, TranscriptView.liftChallenge,
      SelectedTranscriptParams.params_sigma, SelectedChallengeMap.sigma,
      show i ≠ 27 by omega, show ¬ (i = 28 ∨ i = 29 ∨ i = 30) by omega,
      show i ≠ 31 by omega, ↓reduceIte, R0P.SemSource.semChal]
    rfl

private theorem g32OpenRule_row25 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row25 =
      HonestOpeningClaims.row25
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) := rfl

private theorem g32OpenRule_row26 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row26 =
      HonestOpeningClaims.row26
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) := rfl

private theorem coeffsRuleOfR_eq_coeffsOfRust (C : R0P.Trace HonestSpend.M31)
    (gCol dCol : Fin 1024 → QM31Exact) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sorted : List (Fin 1024)) (padQ : Fin 1024 → QM31Exact)
    (P : LiteralTranscript.Prefix) (r : RustSem)
    (hC : r.C = C) (hh1 : r.h1 = h1OfPrefix reg sorted padQ P) (hg : r.g = gCol) (hd : r.d = dCol) :
    coeffsRuleOfR C gCol dCol reg sorted padQ P = coeffsOfRust r := by
  funext l i
  unfold coeffsRuleOfR coeffsOfRust
  rw [hC, hh1, hg, hd]

private theorem circles_0_val (z0 z1 : WideExact) :
    (HonestOpeningRows.circles z0 z1 0).val =
      (R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf z0)).val := rfl

private theorem circles_1_val (z0 z1 : WideExact) :
    (HonestOpeningRows.circles z0 z1 1).val =
      (R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf z1)).val := rfl

private theorem withQ_cols_sem (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).cols = r.cols := rfl

private theorem withQ_C_sem (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).C = r.C := rfl

private theorem withQ_h1_sem (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).h1 = r.h1 := rfl

private theorem withQ_g_sem (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).g = r.g := rfl

private theorem withQ_d_sem (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).d = r.d := rfl

private theorem withQ_alpha_sem (r : RustSem) (ch : Fin 25 → QM31Exact) (k : Fin 10) :
    (PayloadW10.withQ r ch).alpha k = ch ⟨15 + k.val, by omega⟩ := rfl

private theorem find?_append_right_false_sem {α : Type} (p : α → Bool) (A B : List α)
    (hB : ∀ b ∈ B, p b = false) :
    (A ++ B).find? p = A.find? p := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.find?_nil]
    rw [List.find?_eq_none]
    intro b hb; rw [hB b hb]; simp
  | cons a rest ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a <;> simp [ih]

private theorem open_ge27_of_stage27
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub) :
    ∀ rec ∈
      (q.op.first.map (fun b => PublishedRecord8.mk b.row b.payload) ++
       (q.op.second.toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
       (q.op.queries.toList.map fun q => PublishedRecord8.mk 31 q.payload)),
      27 ≤ rec.row := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  obtain ⟨m5, ctx5, seed5, st5, _, hop5⟩ := body_opening26 H s7 d q.op q.opening
  have ev5 := openingCode_eval (backbone21 s).arith5 m5 s.publicInput H d.variant st5
    (nonceId d.coins.1) ctx5 seed5
  have hop_eq : q.op = closedOpening6 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5 := hop5.trans (congrArg Prod.snd ev5)
  have hcut5 : (closedOpening6 (backbone21 s).arith5 m5 s.publicInput H d.variant st5
      (nonceId d.coins.1) ctx5 seed5).cut = .success := by rw [← hop_eq]; exact q.op_cut
  rw [hop_eq]
  unfold closedOpening6 at hcut5 ⊢
  split_ifs at hcut5 with hv
  · simp [emptyOpening6] at hcut5
  · rw [ite_eq_right hv]
    dsimp only at hcut5 ⊢
    generalize hw : (backbone21 s).arith5.weights _ _ = wOpt at hcut5 ⊢
    cases wOpt with
    | none => simp at hcut5
    | some w5 =>
      dsimp only at hcut5 ⊢
      generalize hev5 : (backbone21 s).arith5.evaluate _ = wordOpt at hcut5 ⊢
      cases wordOpt with
      | none => simp at hcut5
      | some word5 =>
        dsimp only at hcut5 ⊢
        generalize hqr : (queryAnswers5 H _ _).outcome = qrOut at hcut5 ⊢
        cases qrOut with
        | exhausted _ => simp at hcut5
        | accepted qs5 st5' =>
          intro rec hrec
          simp only [blockAnswers5, queryAnswers5, List.map_cons, List.map_nil,
            Option.toList_some, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hrec
          rcases hrec with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem row14_filterMap_of_stage27
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub) :
    let s := attemptInput c pc
    let s7 := attemptInput27 H s k8.val st_k
    let d := attemptData7 (backbone21 s).data k8.val st_k
    let o := (body27 H s7 d).2
    o.priorResult = finishCircle4
      (eval H (honestCode3 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum)).2 q.sc q.circ ∧
    o.priorResult.priorCall.privateRun.events.filterMap row14FilterSem =
      [PublishedRecord8.mk 14 (Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper))] := by
  intro s s7 d o
  have h6 := six_priorResult26 H s7 d
  have hm4 := (prefix_materials26 H s7 d q.ready q.sem q.accepted q.semantic).1
  have h4closed := honestCode4_closed (fun _ : Unit => d) () s7.publicInput s7.history H
    s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4
  dsimp only at h4closed
  rw [hm4] at h4closed
  obtain ⟨sc_act, hpath, h4eq⟩ := h4closed
  obtain ⟨hsc_eq, hsc_cut, hcirc_eq⟩ := stage_sumcheck27 H s7 d modelPub q
  have hsc_act_eq : sc_act = q.sc := by
    have h1 := congrArg Prod.snd (sumcheckCode_path _ _ _ _ _ _ _ _ _ hpath)
    dsimp only at h1; exact h1.symm.trans hsc_eq.symm
  subst hsc_act_eq
  have ho_prior : o.priorResult = finishCircle4
      (eval H (honestCode3 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum)).2 q.sc q.circ := by
    change o.priorResult = _ at h6
    rw [h6, h4eq]
    simp only [closedSuffix4, hsc_cut]
    have hcir_ev := congrArg Prod.snd (circleCode_eval s7.arith4
      (s7.arith4.columns (restrictMaterial4 (restrictMaterial4 ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)))
      s7.publicInput H q.sc.cursor)
    dsimp only at hcir_ev
    rw [← hcir_ev, ← hcirc_eq]
  refine ⟨ho_prior, ?_⟩
  rw [ho_prior]; dsimp only [finishCircle4]
  have hjcall := PTOP.R2L.Repair.honestCode3_val_eq_call3 s H st_k
    (eval H (preludeProgram14m d s.publicInput)).2.store k8.val q.ready q.accepted rfl
  change (eval H (honestCode3 (fun _ : Unit => Model.modelAttemptData s k8.val st_k) () s.publicInput s.history
    s.helper (Model.modelPad s H st_k k8.val) (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.privateRun.events.filterMap _ = _
  rw [hjcall]
  have hsem_run : (eval H (semanticCode s.publicInput (nonceId d.coins.1) d.coins
      (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
      (lastState3 (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready) 18)).2)
      ((eval H (preludeProgram14m d s.publicInput)).2.trace.map EEvent.read ++
        (eval H (treeCode s.publicInput (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m d s.publicInput)).2.trace.length e)))
      s.helper (Semantic.applyPadding (Model.modelPad s H st_k k8.val))
      (backbone21 s).encodeC2 (backbone21 s).maskSum)).2.outcome = .success q.sem := q.semantic
  exact row14_of_semRun_success_sem s.publicInput H
    (received (eval H (preludeProgram14m d s.publicInput)).1) s.history
    (nonceId d.coins.1) d.coins (eval H (preludeProgram14m d s.publicInput)).2.store q.ready
    (eval H (preludeProgram14m d s.publicInput)).2.trace s.helper
    (Semantic.applyPadding (Model.modelPad s H st_k k8.val))
    (backbone21 s).encodeC2 (backbone21 s).maskSum q.sem hsem_run

private theorem find_record_in_seq (ys : List Row4) (base k : Nat) (hk : k < ys.length)
    (hr : ∀ m (hm : m < ys.length), (ys[m]'hm).row = base + m) :
    (ys.map fun z => PublishedRecord8.mk z.row z.payload).find? (fun rec => rec.row == base + k) =
      some (PublishedRecord8.mk (ys[k]'hk).row (ys[k]'hk).payload) := by
  induction ys generalizing base k with
  | nil => simp at hk
  | cons y ys ih =>
    have h0 : y.row = base := by
      have h := hr 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h
      exact h
    cases k with
    | zero => simp [h0]
    | succ k' =>
      rw [List.map_cons, List.find?_cons, show (y.row == base + (k' + 1)) = false by rw [h0]; simp]
      rw [show base + (k' + 1) = (base + 1) + k' by omega]
      exact ih (base + 1) k' (by simpa using hk) (fun m hm => by
        have h := hr (m + 1) (by simpa using hm)
        simp only [List.getElem_cons_succ] at h
        omega)

private theorem claimPayloadAt14_setRoot_semOf (Pf : Nat → LiteralTranscript.Prefix)
    (semRaw : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (r1 : State)
    (v : LowWide) (h : (semRaw (Pf 14) ⟨14, by omega⟩).val = .maskSum v) :
    SemanticPayloadView.claimPayloadAt14 (HonestStoredRoots.setRoot (semOf Pf semRaw) r1) = v := by
  unfold SemanticPayloadView.claimPayloadAt14 HonestStoredRoots.setRoot semOf
  dsimp only
  rw [dite_eq_right (show (14 : Nat) ≠ 2 by omega)]
  cases hf : semRaw (Pf 14) ⟨14, by omega⟩ with
  | mk val prop =>
    rw [hf] at h
    dsimp only at h
    subst h
    rfl

private theorem coeffAt_setRoot_semOf (Pf : Nat → LiteralTranscript.Prefix)
    (semRaw : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r1Rule : LiteralTranscript.Prefix → State) (r1 : State) (j : Fin 10) :
    SemanticPayloadView.coeffAt (HonestStoredRoots.setRoot (semOf Pf semRaw) r1) j =
      SemanticPayloadView.coeffAt
        (HonestStoredRoots.setRoot (semRaw (Pf (15 + j.val))) (r1Rule (Pf (15 + j.val)))) j := by
  unfold SemanticPayloadView.coeffAt HonestStoredRoots.setRoot semOf
  simp only [dite_eq_right (show 15 + j.val ≠ 2 by omega)]

private theorem sem_records_eq_of_prior
    (r1 : State) (records : List PublishedRecord8)
    (mask_pv : Q4) (scRows : List Row4) (u25 v26 : Row4)
    (pay14 pay25 pay26 : Bytes) (payJ : Fin 10 → Bytes)
    (hrec_lt27 : ∀ r < 27, recordPayload records r =
      recordPayload (PublishedRecord8.mk 14 (Semantic.wide mask_pv) ::
        ((scRows ++ [u25, v26]).map fun z => PublishedRecord8.mk z.row z.payload)) r)
    (hsc_len : scRows.length = 10)
    (hsc_rows : ∀ j : Fin 10, ∃ z : Row4, scRows[j.val]? = some z ∧ z.row = 15 + j.val ∧ z.payload = payJ j)
    (hu_row : u25.row = 25) (hv_row : v26.row = 26)
    (h14 : Semantic.wide mask_pv = pay14)
    (h25 : u25.payload = pay25) (h26 : v26.payload = pay26) :
    (∀ r, (r < 2 ∨ (3 ≤ r ∧ r < 14)) → semanticPayloadOf r1 records r = (0, [])) ∧
    semanticPayloadOf r1 records 2 = (1, bytes r1) ∧
    semanticPayloadOf r1 records 14 = (3, pay14) ∧
    (∀ j : Fin 10, semanticPayloadOf r1 records (15 + j.val) = (2, payJ j)) ∧
    semanticPayloadOf r1 records 25 = (4, pay25) ∧
    semanticPayloadOf r1 records 26 = (5, pay26) := by
  have hnone_sc : ∀ target, 25 ≤ target →
      (scRows.map fun z => PublishedRecord8.mk z.row z.payload).find? (fun rec => rec.row == target) = none := by
    intro target ht
    rw [List.find?_eq_none]
    intro rec hrec
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hrec
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hz
    have hm10 : m < 10 := by omega
    obtain ⟨zk, hget, hrow, _⟩ := hsc_rows ⟨m, hm10⟩
    rw [List.getElem?_eq_getElem hm] at hget
    injection hget with hzk
    subst hzk
    simp only [beq_iff_eq]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    unfold semanticPayloadOf
    rcases hr with hlt2 | ⟨h3, h14'⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold semanticPayloadOf
    rw [ite_eq_left rfl]
  · unfold semanticPayloadOf
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hrec_lt27 14 (by omega)]
    change ((3 : Fin 256), recordPayload _ 14) = _
    congr 1
  · intro j
    unfold semanticPayloadOf
    rw [ite_eq_right (by omega), ite_eq_left (by have := j.isLt; omega),
      hrec_lt27 (15 + j.val) (by have := j.isLt; omega)]
    have htag2 : semanticWireTag (15 + j.val) = (2 : Fin 256) := by
      unfold semanticWireTag
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by have := j.isLt; omega)]
    rw [htag2]
    congr 1
    have hidx_all : ∀ m (hm : m < (scRows ++ [u25, v26]).length),
        ((scRows ++ [u25, v26])[m]'hm).row = 15 + m := by
      intro m hm
      by_cases hm10 : m < 10
      · have hm_sc : m < scRows.length := by omega
        rw [List.getElem_append_left hm_sc]
        obtain ⟨zk, hget, hrow, _⟩ := hsc_rows ⟨m, hm10⟩
        rw [List.getElem?_eq_getElem hm_sc] at hget
        injection hget with hzk; subst hzk; exact hrow
      · rw [List.getElem_append_right (by omega)]
        simp only [List.length_append, hsc_len, List.length_cons, List.length_nil] at hm
        have hm_cases : m = 10 ∨ m = 11 := by omega
        rcases hm_cases with rfl | rfl
        · simp only [hsc_len, Nat.sub_self, List.getElem_cons_zero]; exact hu_row
        · simp only [hsc_len, show 11 - 10 = 1 by decide, List.getElem_cons_succ, List.getElem_cons_zero]; exact hv_row
    have hj_sc : j.val < scRows.length := by omega
    have hj_all : j.val < (scRows ++ [u25, v26]).length := by rw [List.length_append]; omega
    obtain ⟨zj, hget_j, _, hpay_j⟩ := hsc_rows j
    rw [List.getElem?_eq_getElem hj_sc] at hget_j
    injection hget_j with hzj
    unfold recordPayload
    rw [List.find?_cons, show ((14 : Nat) == 15 + j.val) = false by simp only [beq_eq_false_iff_ne]; omega]
    rw [find_record_in_seq (scRows ++ [u25, v26]) 15 j.val hj_all hidx_all]
    dsimp only
    rw [List.getElem_append_left hj_sc, hzj, hpay_j]
  · unfold semanticPayloadOf
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hrec_lt27 25 (by omega)]
    change ((4 : Fin 256), recordPayload _ 25) = _
    congr 1
    unfold recordPayload
    rw [List.find?_cons, show ((14 : Nat) == 25) = false by decide,
      List.map_append, List.find?_append, hnone_sc 25 (le_refl 25)]
    simp only [Option.none_or, List.map_cons, List.find?_cons, hu_row, beq_self_eq_true]
    exact h25
  · unfold semanticPayloadOf
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hrec_lt27 26 (by omega)]
    change ((5 : Fin 256), recordPayload _ 26) = _
    congr 1
    unfold recordPayload
    rw [List.find?_cons, show ((14 : Nat) == 26) = false by decide,
      List.map_append, List.find?_append, hnone_sc 26 (by omega)]
    simp only [Option.none_or, List.map_cons, List.find?_cons, hu_row, hv_row,
      show ((25 : Nat) == 26) = false by decide, beq_self_eq_true]
    exact h26

/-! ## 3. Part B (Stages 15–17): Sumcheck Loop, Circle Rows `25..26`, & `z0 ≠ z1` -/

private structure ModelSemCircle
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) : Prop where
  hsc_al :
    let B := g32B c x w hwh pc H k8
    q.sc.cursor.alpha = List.ofFn (fun i : Fin 10 =>
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val)))))
  hsc_len : q.sc.rows.length = 10
  hsc_rows :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ∀ j : Fin 10, ∃ z : Row4, q.sc.rows[j.val]? = some z ∧ z.row = 15 + j.val ∧
      z.payload = FixedWidthDecoder.encode encodeLow
        (SemanticPayloadView.coeffAt
          (g32SemRule c x w hwh pc H k8 (Pf (15 + j.val))) j)
  hcols_coeff :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let C_pv := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
      (MRep q.sem.lambda) (MRep q.sem.chi)
    ∀ (l : Fin 29) (i : Fin 1024),
      wideEquiv.symm ((coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
        (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2) l i).val) =
        Native.embedding (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l) i)
  hcirc_rows :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ∃ u25 v26 : Row4,
      q.circ.rows = [u25, v26] ∧ u25.row = 25 ∧ v26.row = 26 ∧
      u25.payload = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 25)).row25) ∧
      v26.payload = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 26)).row26)
  hcirc_eq :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let z0W := readChal (Pf 27) 25
    let z1W := readChal (Pf 27) 26
    H (OpeningFrame5.start 2 q.circ.state).address = (chalAt [] H pub B 26).2 ∧
    (HonestOpeningRows.circles z0W z1W 0).val.1 = wideEquiv (Native.embedding (MRep q.circ.z0.1)) ∧
    (HonestOpeningRows.circles z0W z1W 0).val.2 = wideEquiv (Native.embedding (MRep q.circ.z0.2)) ∧
    (HonestOpeningRows.circles z0W z1W 1).val.1 = wideEquiv (Native.embedding (MRep q.circ.z1.1)) ∧
    (HonestOpeningRows.circles z0W z1W 1).val.2 = wideEquiv (Native.embedding (MRep q.circ.z1.2)) ∧
    q.circ.z0 ≠ q.circ.z1 ∧
    ¬ RefusedEqualCirclePoints (Pf 27)

-- expensive: whnf while matching the circle-stage aligned statement
set_option maxHeartbeats 400000 in
private theorem model_sem_circle_aligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub) (htag : pub.tag = 2)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready)
    (hfin : finiteReady readyRaw = q.ready)
    (preA : ModelSemPrefix c x w hwh pc H k8 st_k modelPub pub q readyRaw)
    (hterm :
      let sw := chooseSourcePub x w hwh
      let checks := PublicW12.publicChecks_of_wallet_w12
        sw.sp x w hwh.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
      ∀ (pre : Fin 14 → QM31Exact) (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
        qm31Equiv.symm (honestTermFn sw.pubR sw.sp sw.hsem sw.pc checks pre claims pt) =
          CompileB.sourceTerminal c.payment c.compiled
            (fun p l => qm31Equiv.symm (claims p (uLane l)))
            (List.ofFn (fun i => qm31Equiv.symm (pt i)))
            (semChalOfPre pre)) :
    ModelSemCircle c x w hwh pc H k8 st_k modelPub pub q readyRaw := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  let o := (body27 H s7 d).2
  let runOf := runOfEmitted c pc H
  let B := g32B c x w hwh pc H k8
  let Pf := g32Pf c x w hwh pc H k8 pub
  have hPf_def : ∀ m, Pf m = prefixOf [] H pub B m := fun _ => rfl
  have hrr_eq : restrictReady21 q.ready = restrictReady21 readyRaw := by
    rw [← hfin]; exact restrictReady21_finiteReady readyRaw
  have hs7_pub : s7.publicInput = pub := hpub_eq
  obtain ⟨raw, hraw, hpad⟩ := preA.hraw_pad
  obtain ⟨hsc_eq, hsc_cut, hcirc_eq⟩ := stage_sumcheck27 H s7 d modelPub q
  set lam := PayloadW10.unlift (chalVal (chalAt [] H pub B 0))
  set chi := PayloadW10.unlift (chalVal (chalAt [] H pub B 1))
  set h1H := h1OfPrefix (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
  set C_pv := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
    (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
    (MRep q.sem.lambda) (MRep q.sem.chi)
  set preRun : Fin 14 → QM31Exact := fun i => PayloadW10.unlift (chalVal (chalAt [] H pub B i.val))
  let base0 : RustSem :=
    { C := g32C c x w hwh pc H k8, h1 := h1H, g := (g32Rand c pc H k8).gCol, d := g32DCol c pc H k8,
      pad := fun b => IdentifyW6.lift (g32PadQ c pc H k8 b), chQ := fun _ => 0,
      maskFn := honestMaskFn, claimsFn := fun _ _ _ => 0, termFn := fun _ _ => 0 }
  let rBase : RustSem :=
    { C := g32C c x w hwh pc H k8, h1 := h1H, g := (g32Rand c pc H k8).gCol, d := g32DCol c pc H k8,
      pad := fun b => IdentifyW6.lift (g32PadQ c pc H k8 b), chQ := fun _ => 0,
      maskFn := honestMaskFn,
      claimsFn := PointClaimsW7.claimsRust base0,
      termFn := honestTermFn (g32Sw x w hwh).pubR (g32Sw x w hwh).sp
        (g32Sw x w hwh).hsem (g32Sw x w hwh).pc (g32Checks x w hwh) preRun }
  have hrBase_cols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (rBase.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b) := by
    intro l b
    have hbase0 : qm31Equiv.symm (base0.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b) :=
      rustSem_cols_eq_columnsAt23 c x w hwh htrace hidx hvar H runOf [] k8 readyRaw preA.hp_eq
        (Pf 2) lam chi (prefixQ_eq_chalAt H pub B 2 0 (by omega))
        (prefixQ_eq_chalAt H pub B 2 1 (by omega))
        q.sem.lambda q.sem.chi preA.hlam.symm preA.hchi.symm
        raw q.sem.helper hraw hpad base0
        (by dsimp only [base0, g32C, g32T, g32Rand])
        (by dsimp only [base0, h1H, g32Reg, g32Sorted, g32PadQ, g32T, g32Rand])
        (by dsimp only [base0, g32Rand])
        (by dsimp only [base0, g32DCol, g32Rand]) l b
    have hcol_eq : rBase.cols l b = base0.cols l b := by unfold RustSem.cols; rfl
    rw [hcol_eq]
    exact hbase0
  have hsem_chal : PTOP.ComposeArithmetic22P.semanticChallenges22 MRep (restrictSemantic21 q.sem) =
      semChalOfPre preRun := by
    have hlget : ∀ j : Fin 13, (restrictSemantic21 q.sem).later.getD j.val PVSim.Semantic.zero =
        q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (2 + j.val)))) := fun j => by
      change q.sem.later.getD j.val PVSim.Semantic.zero = _
      rw [List.getD_eq_getElem?_getD, preA.hlater j, Option.getD_some]
    unfold PTOP.ComposeArithmetic22P.semanticChallenges22 semChalOfPre
    refine congr (congr (congr (congr (congrArg PTOP.ComposeArithmetic22P.SemanticChallenges22.mk ?_) ?_) ?_) ?_) ?_
    · change MRep q.sem.lambda = _; rw [preA.hlam]; exact (qm31Equiv_mrep_of_q4_eq rfl).symm
    · change MRep q.sem.chi = _; rw [preA.hchi]; exact (qm31Equiv_mrep_of_q4_eq rfl).symm
    · have h0 := hlget ⟨0, by omega⟩; dsimp only at h0; rw [h0]; exact (qm31Equiv_mrep_of_q4_eq rfl).symm
    · funext i
      have h1 := hlget ⟨i.val + 1, by omega⟩; dsimp only at h1
      rw [show 2 + (i.val + 1) = 3 + i.val by omega] at h1
      rw [h1]; exact (qm31Equiv_mrep_of_q4_eq rfl).symm
    · have h1 := hlget ⟨11, by omega⟩; dsimp only at h1; rw [h1]; exact (qm31Equiv_mrep_of_q4_eq rfl).symm
  have heta : MRep ((restrictSemantic21 q.sem).later.getD 12 PVSim.Semantic.zero) =
      qm31Equiv.symm (PayloadW10.unlift (chalVal (chalAt [] H pub B 14))) := by
    change MRep (q.sem.later.getD 12 PVSim.Semantic.zero) = _
    rw [List.getD_eq_getElem?_getD, preA.hlater ⟨12, by omega⟩, Option.getD_some]
    exact (qm31Equiv_mrep_of_q4_eq rfl).symm
  have hsem_poly : ∀ j : Fin 10,
      let rj := PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf (15 + j.val)))
      (g32SemRule c x w hwh pc H k8 (Pf (15 + j.val)) ⟨15 + j.val, by omega⟩).val =
        .polynomial (fun k : Fin 28 => ComposeW8.lowOf ((rj.round j).coeff k.val)) := by
    intro j
    dsimp only [g32SemRule, g32SemRaw, HonestStoredRoots.setRoot, semRuleRawOfR, PayloadW10.payloads]
    rw [dite_eq_right (show 15 + j.val ≠ 2 by omega), dite_eq_right (show 15 + j.val ≠ 2 by omega),
      dite_eq_right (show 15 + j.val ≠ 14 by omega), dite_eq_left (show 15 ≤ 15 + j.val by omega)]
    apply congrArg SemanticRecordCodec.Payload.polynomial
    funext k
    have hjsub : (⟨15 + j.val - 15, by omega⟩ : Fin 10) = j := Fin.ext (by dsimp; omega)
    rw [hjsub]
    have hr_eq : rustSemOfPrefixR (g32Sw x w hwh).pubR (g32Sw x w hwh).sp
        (g32Sw x w hwh).hsem (g32Sw x w hwh).pc (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol
        (g32DCol c pc H k8) (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)
        (g32Checks x w hwh) (Pf (15 + j.val)) =
        PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf (15 + j.val))) := by
      unfold rustSemOfPrefixR PayloadW10.withQ
      dsimp only [rBase, base0]
      rw [preA.hh1_const (15 + j.val) (by omega) (by have := j.isLt; omega)]
      have hpre_eq : (fun i : Fin 14 => PayloadW10.prefixQ (Pf (15 + j.val)) ⟨i.val, by omega⟩) = preRun :=
        funext fun i => by rw [hPf_def (15 + j.val)]; exact prefixQ_eq_chalAt H pub B (15 + j.val) ⟨i.val, by omega⟩ (by dsimp only; have := i.isLt; omega)
      rw [hpre_eq]
    rw [hr_eq]
  have ha4_eq : s7.arith4 = liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
      (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard) :=
    congrArg liftArith421 (rowOf_arith4_eq c realModelGuard4)
  have hz_eq : s7.arith4.columns (restrictMaterial4 (restrictMaterial4
      ⟨s7.publicInput, d.variant, d.witness, q.ready, q.sem⟩)) = (C_pv, restrictSemantic21 q.sem) := by
    change (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 q.ready)
      (MRep q.sem.lambda) (MRep q.sem.chi), restrictSemantic21 q.sem) = _
    rw [hrr_eq]
  have hsc_cut' : (eval H (sumcheckCode
      (liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard))
      (C_pv, restrictSemantic21 q.sem) q.sem pub 10 0
      (initialCursor4
        (liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
          (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard))
        (C_pv, restrictSemantic21 q.sem) q.sem))).2.cut = none := by
    have h0 : (eval H (sumcheckCode s7.arith4 (C_pv, restrictSemantic21 q.sem) q.sem pub 10 0
        (initialCursor4 s7.arith4 (C_pv, restrictSemantic21 q.sem) q.sem))).2.cut = none := by
      rw [← hz_eq, ← hs7_pub, ← hsc_eq]
      exact hsc_cut
    rw [ha4_eq] at h0
    exact h0
  have hsc_res := sumcheck_loop_eq_chalAt c pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    C_pv q.sem rBase rfl rfl hrBase_cols hsem_chal heta (hterm preRun) hsem_poly
    10 0 rfl (initialCursor4 _ (C_pv, restrictSemantic21 q.sem) q.sem)
    preA.hsem_st rfl hsc_cut'
  dsimp only at hsc_res
  have hsc_val_eq : q.sc = (eval H (sumcheckCode
      (liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard))
      (C_pv, restrictSemantic21 q.sem) q.sem pub 10 0
      (initialCursor4
        (liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
          (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard))
        (C_pv, restrictSemantic21 q.sem) q.sem))).2 := by
    have h0 := hsc_eq
    rw [hz_eq, hs7_pub, ha4_eq] at h0
    exact h0
  have hsc_st : q.sc.cursor.state = (chalAt [] H pub B 24).2 := by
    rw [hsc_val_eq]; exact hsc_res.1
  have hsc_al : q.sc.cursor.alpha = List.ofFn (fun i : Fin 10 =>
      q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val))))) := by
    rw [hsc_val_eq]; exact hsc_res.2.1
  have hcirc_ev : q.circ = (eval H (circleCode
      (liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard))
      (C_pv, restrictSemantic21 q.sem) pub q.sc.cursor)).2 := by
    have h0 := hcirc_eq
    rw [hz_eq, hs7_pub, ha4_eq] at h0
    exact h0
  rw [circleCode_eval] at hcirc_ev
  dsimp only at hcirc_ev
  set rFull : RustSem := PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf 25))
  have hrFull_cols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (rFull.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b) := by
    intro l b
    rw [show rFull.cols = rBase.cols from withQ_cols_sem rBase (PayloadW10.prefixQ (Pf 25))]
    exact hrBase_cols l b
  have hrFull_alpha : ∀ k : Fin 10,
      rFull.alpha k = PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + k.val))) := by
    intro k
    rw [show rFull.alpha k = PayloadW10.prefixQ (Pf 25) ⟨15 + k.val, by omega⟩ from
      withQ_alpha_sem rBase (PayloadW10.prefixQ (Pf 25)) k, hPf_def 25]
    exact prefixQ_eq_chalAt H pub B 25 ⟨15 + k.val, by omega⟩ (by dsimp only; have := k.isLt; omega)
  have hcs25_alpha : ∀ n, 25 ≤ n → n ≤ 33 → ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha
        ((List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf n) i))).map Subtype.val) k =
      IdentifyW6.lift (rFull.alpha k) := by
    intro n hlo _ k
    unfold SelectedOpeningFunctionals.alpha
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (show 15 + k.val < 25 by omega), Option.getD_some, Function.comp_def]
    change IdentifyW6.lift (PayloadW10.prefixQ (Pf n) ⟨15 + k.val, by omega⟩) = _
    rw [hPf_def n, prefixQ_eq_chalAt H pub B n ⟨15 + k.val, by omega⟩ (by dsimp only; have := k.isLt; omega), hrFull_alpha k]
  set p25 := ((liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard)).encodeClaims
      ((liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard)).claimsRecord
        (C_pv, restrictSemantic21 q.sem) q.sc.cursor.alpha)).1
  have hp25_eq : p25 = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 25)).row25) := by
    have hcr : (g32OpenRule c x w hwh pc H k8 (Pf 25)).row25 =
        HonestOpeningClaims.row25 (coeffsOfRust rFull) (rowsRuleOf (Pf 25)) := by
      rw [g32OpenRule_row25]
      exact congrArg (fun m => HonestOpeningClaims.row25 m (rowsRuleOf (Pf 25)))
        (coeffsRuleOfR_eq_coeffsOfRust _ _ _ _ _ _ (Pf 25) rFull
          (withQ_C_sem rBase _)
          ((withQ_h1_sem rBase _).trans (preA.hh1_const 25 (by omega) (by omega)).symm)
          (withQ_g_sem rBase _) (withQ_d_sem rBase _))
    rw [hcr]
    exact row25_payload_eq_encodeClaims rFull C_pv hrFull_cols
      (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 25) i)))
      (readChal (Pf 25) 25) (readChal (Pf 25) 26)
      (hcs25_alpha 25 (le_refl 25) (by omega))
      q.sc.cursor.alpha
      (by rw [hsc_al]; exact congrArg List.ofFn (funext fun i => congrArg q4OfQM31Exact (hrFull_alpha i).symm))
  set u25 := rowAnswers4 pub H q.sc.cursor.state 25 4 p25
  have hu25 := row25_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    q.sc.cursor.state hsc_st p25 hp25_eq
  dsimp only at hu25
  have him25 : (chalVal (chalAt [] H pub B 25)).im = 0 :=
    chalVal_im_zero_of_row_le26 H pub B 25 (by omega) (by omega)
      (CircleRecordCodec.message (g32OpenRule c x w hwh pc H k8 (Pf 25)).row25)
      (by
        change LiteralTranscript.erase (rowMsg [] B 25 (Pf 25)) = _
        unfold rowMsg; rw [ite_eq_right (by omega)]
        rw [show B = baseRuleCausal _ _ _ _ _ _ from rfl, baseC_25]; rfl)
  have hrho25 : SelectedChallengeMap.rhoOf (readChal (Pf 26) 25) =
      qm31Equiv (MRep (Semantic.sample u25.squeezed)) := by
    rw [hPf_def 26, readChal_prefix [] H pub B 26 25 (by omega),
      rhoOf_eq_unlift_of_im_zero _ him25,
      hu25.2, ← qm31Equiv_mrep_of_q4_eq rfl, RingEquiv.apply_symm_apply]
    rfl
  have hz0_pt := circleSampleParameter_eq_circleSample4 false u25.squeezed
  simp only [Bool.false_eq_true, ↓reduceIte] at hz0_pt
  have hcirc26_0x : (HonestOpeningRows.circles (readChal (Pf 26) 25) (readChal (Pf 26) 26) 0).val.1 =
      wideEquiv (Native.embedding (MRep (circleSample4 false u25.squeezed).1)) := by
    rw [circles_0_val, hrho25]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz0_pt.1
  have hcirc26_0y : (HonestOpeningRows.circles (readChal (Pf 26) 25) (readChal (Pf 26) 26) 0).val.2 =
      wideEquiv (Native.embedding (MRep (circleSample4 false u25.squeezed).2)) := by
    rw [circles_0_val, hrho25]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz0_pt.2
  set p26 := ((liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard)).encodeEndpoint
      ((liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
        (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard)).endpointRecord
        (C_pv, restrictSemantic21 q.sem) (circleSample4 false u25.squeezed))).1
  have hp26_eq : p26 = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 26)).row26) := by
    have hcr : (g32OpenRule c x w hwh pc H k8 (Pf 26)).row26 =
        HonestOpeningClaims.row26 (coeffsOfRust rFull) (rowsRuleOf (Pf 26)) := by
      rw [g32OpenRule_row26]
      exact congrArg (fun m => HonestOpeningClaims.row26 m (rowsRuleOf (Pf 26)))
        (coeffsRuleOfR_eq_coeffsOfRust _ _ _ _ _ _ (Pf 26) rFull
          (withQ_C_sem rBase _)
          ((withQ_h1_sem rBase _).trans (preA.hh1_const 26 (by omega) (by omega)).symm)
          (withQ_g_sem rBase _) (withQ_d_sem rBase _))
    rw [hcr]
    let t26 := SelectedChallengeMap.rhoOf (readChal (Pf 26) 26)
    let pt1_q := if t26.im = 0 then AspisV8R19.SamplerCirclePolicy.point R0P.SemSource.circleFallbackParameter1
                 else AspisV8R19.SamplerCirclePolicy.point t26
    have hpt1 : (HonestOpeningRows.circles (readChal (Pf 26) 25) (readChal (Pf 26) 26) 1).val =
        (wideEquiv (Native.embedding (qm31Equiv.symm pt1_q.1)),
         wideEquiv (Native.embedding (qm31Equiv.symm pt1_q.2))) := by
      rw [circles_1_val]
      unfold R0P.SemSource.circleSampleParameter1
      by_cases him : t26.im = 0
      · rw [R0P.SemSource.circleSampleParameterWith_rejected _ _ him]
        simp only [pt1_q, him, ↓reduceIte, R0P.SemSource.circleFallback1, R0P.SemSource.embedCirclePoint]
        apply Prod.ext <;> (change _ = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE _); rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply])
      · rw [R0P.SemSource.circleSampleParameterWith_accepted _ _ him]
        simp only [pt1_q, him, ↓reduceIte, R0P.SemSource.embedCirclePoint]
        apply Prod.ext <;> (change _ = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE _); rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply])
    exact row26_payload_eq_encodeEndpoint rFull C_pv hrFull_cols
      (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 26) i)))
      (readChal (Pf 26) 25) (readChal (Pf 26) 26)
      (fun k => qm31Equiv.symm (rFull.alpha k))
      (fun j => if j = 0 then MRep (circleSample4 false u25.squeezed).1 else qm31Equiv.symm pt1_q.1)
      (fun j => if j = 0 then MRep (circleSample4 false u25.squeezed).2 else qm31Equiv.symm pt1_q.2)
      (fun k => by
        rw [hcs25_alpha 26 (by omega) (by omega) k]
        change IdentifyW6.lift (rFull.alpha k) = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (qm31Equiv.symm (rFull.alpha k)))
        rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply])
      (by simpa using hcirc26_0x) (by simpa using hcirc26_0y)
      (by simpa using congrArg Prod.fst hpt1) (by simpa using congrArg Prod.snd hpt1)
      (circleSample4 false u25.squeezed) rfl rfl
  set v26 := rowAnswers4 pub H u25.advanced 26 5 p26
  have hv26 := row26_step_eq_chalAt pub htag H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    u25.advanced hu25.1 p26 hp26_eq
  dsimp only at hv26
  have hcirc_st : q.circ.state = v26.advanced := by rw [hcirc_ev]
  have hcirc_z0 : q.circ.z0 = circleSample4 false u25.squeezed := by rw [hcirc_ev]
  have hcirc_z1 : q.circ.z1 = circleSample4 true v26.squeezed := by rw [hcirc_ev]
  obtain ⟨ho_prior, _⟩ := row14_filterMap_of_stage27 c pc H k8 st_k modelPub q
  have hne_z : q.circ.z0 ≠ q.circ.z1 := by
    have hcut := q.body_cut
    change o.priorResult.cut = .success at hcut
    rw [ho_prior] at hcut
    unfold finishCircle4 at hcut
    dsimp only at hcut
    intro heq
    rw [hcirc_ev] at hcut
    have htrue : decide (circleSample4 false u25.squeezed = circleSample4 true v26.squeezed) = true :=
      decide_eq_true (by rwa [← hcirc_z0, ← hcirc_z1])
    simp [htrue] at hcut
  have him26 : (chalVal (chalAt [] H pub B 26)).im = 0 :=
    chalVal_im_zero_of_row_le26 H pub B 26 (by omega) (by omega)
      (CircleRecordCodec.message (g32OpenRule c x w hwh pc H k8 (Pf 26)).row26)
      (by
        change LiteralTranscript.erase (rowMsg [] B 26 (Pf 26)) = _
        unfold rowMsg; rw [ite_eq_right (by omega)]
        rw [show B = baseRuleCausal _ _ _ _ _ _ from rfl, baseC_26]; rfl)
  have hrho27_0 : SelectedChallengeMap.rhoOf (readChal (Pf 27) 25) =
      qm31Equiv (MRep (Semantic.sample u25.squeezed)) := by
    rw [hPf_def 27, readChal_prefix [] H pub B 27 25 (by omega),
      rhoOf_eq_unlift_of_im_zero _ him25,
      hu25.2, ← qm31Equiv_mrep_of_q4_eq rfl, RingEquiv.apply_symm_apply]
    rfl
  have hrho27_1 : SelectedChallengeMap.rhoOf (readChal (Pf 27) 26) =
      qm31Equiv (MRep (Semantic.sample v26.squeezed)) := by
    rw [hPf_def 27, readChal_prefix [] H pub B 27 26 (by omega),
      rhoOf_eq_unlift_of_im_zero _ him26,
      hv26.2, ← qm31Equiv_mrep_of_q4_eq rfl, RingEquiv.apply_symm_apply]
    rfl
  have hz1_pt := circleSampleParameter_eq_circleSample4 true v26.squeezed
  simp only [↓reduceIte] at hz1_pt
  have hcirc27_0x : (HonestOpeningRows.circles (readChal (Pf 27) 25) (readChal (Pf 27) 26) 0).val.1 =
      wideEquiv (Native.embedding (MRep q.circ.z0.1)) := by
    rw [hcirc_z0, circles_0_val, hrho27_0]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz0_pt.1
  have hcirc27_0y : (HonestOpeningRows.circles (readChal (Pf 27) 25) (readChal (Pf 27) 26) 0).val.2 =
      wideEquiv (Native.embedding (MRep q.circ.z0.2)) := by
    rw [hcirc_z0, circles_0_val, hrho27_0]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz0_pt.2
  have hcirc27_1x : (HonestOpeningRows.circles (readChal (Pf 27) 25) (readChal (Pf 27) 26) 1).val.1 =
      wideEquiv (Native.embedding (MRep q.circ.z1.1)) := by
    rw [hcirc_z1, circles_1_val, hrho27_1]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz1_pt.1
  have hcirc27_1y : (HonestOpeningRows.circles (readChal (Pf 27) 25) (readChal (Pf 27) 26) 1).val.2 =
      wideEquiv (Native.embedding (MRep q.circ.z1.2)) := by
    rw [hcirc_z1, circles_1_val, hrho27_1]; apply wideEquiv.symm.injective; rw [RingEquiv.symm_apply_apply]; exact hz1_pt.2
  have hnot_eq_circ : ¬ RefusedEqualCirclePoints (Pf 27) :=
    not_refusedEqualCirclePoints_of_ne (Pf 27) u25.squeezed v26.squeezed hrho27_0 hrho27_1
      (by rwa [← hcirc_z0, ← hcirc_z1])
  refine ⟨hsc_al, by rw [hsc_val_eq]; exact hsc_res.2.2.1, fun j => ?_, fun l i => ?_,
    ⟨u25, v26, by rw [hcirc_ev], rfl, rfl, hp25_eq, hp26_eq⟩,
    ⟨by rw [hcirc_st]; exact hv26.1, hcirc27_0x, hcirc27_0y, hcirc27_1x, hcirc27_1y, hne_z, hnot_eq_circ⟩⟩
  · obtain ⟨zj, hget, hrow, hpay⟩ := hsc_res.2.2.2 j
    have hget' : q.sc.rows[j.val]? = some zj := by rw [hsc_val_eq]; exact hget
    have hpay' : zj.payload = FixedWidthDecoder.encode encodeLow
        (SemanticPayloadView.coeffAt
          (g32SemRule c x w hwh pc H k8 (Pf (15 + j.val))) j) := by
      rw [hPf_def (15 + j.val), show B = baseRuleCausal _ _ _ _ _ _ from rfl]
      exact (by simpa only [Nat.add_zero, Nat.zero_add, Fin.eta] using hpay)
    exact ⟨zj, hget', by omega, hpay'⟩
  · have hord : pvG.order i = PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) := by
      rw [pvG_order_eq, s2Row_eq_rowS2]
    have hcr : coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
        (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2) = coeffsOfRust rBase :=
      coeffsRuleOfR_eq_coeffsOfRust _ _ _ _ _ _ (Pf 2) rBase rfl rfl rfl rfl
    rw [hcr, HonestOpeningCausalW13.coeffsOfRust_val]
    change wideEquiv.symm (IdentifyW6.lift (rBase.cols l (LibraW6.rowS2 i))) =
      Native.embedding (C_pv l (pvG.order i))
    rw [hord, ← hrBase_cols l (LibraW6.rowS2 i)]
    apply wideEquiv.injective
    rw [RingEquiv.apply_symm_apply]
    change IdentifyW6.lift (rBase.cols l (LibraW6.rowS2 i)) =
      wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (qm31Equiv.symm (rBase.cols l (LibraW6.rowS2 i))))
    rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply]

/-! ## 4. Final Assembly: Stages 5–17 Model-to-Model Alignment Theorem -/

/-- **Main Stages 5–17 Model-to-Model Alignment Theorem**:
From any published PVSim `Stage27` run `q` + `readyRaw` + base trace equality `htrace` +
terminal evaluator equality `hterm`, proves ALL Stages 5–17 (`ModelSemAligned`)! -/
theorem model_sem_aligned_of_stage27
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub) (htag : pub.tag = 2)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (ns : Store) (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 ns).outcome = .Accepted readyRaw)
    (hfin : finiteReady readyRaw = q.ready)
    (hterm :
      let sw := chooseSourcePub x w hwh
      let checks := PublicW12.publicChecks_of_wallet_w12
        sw.sp x w hwh.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
      ∀ (pre : Fin 14 → QM31Exact) (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
        qm31Equiv.symm (honestTermFn sw.pubR sw.sp sw.hsem sw.pc checks pre claims pt) =
          CompileB.sourceTerminal c.payment c.compiled
            (fun p l => qm31Equiv.symm (claims p (uLane l)))
            (List.ofFn (fun i => qm31Equiv.symm (pt i)))
            (semChalOfPre pre)) :
    ModelSemAligned c x w hwh pc H k8 st_k modelPub pub q readyRaw := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  let o := (body27 H s7 d).2
  let Pf := g32Pf c x w hwh pc H k8 pub
  have preA := model_sem_prefix_aligned c x w hwh htrace hidx hvar
    pc H k8 st_k modelPub pub hpub_eq q ns readyRaw hmat hfin
  have cirA := model_sem_circle_aligned c x w hwh htrace hidx hvar
    pc H k8 st_k modelPub pub hpub_eq htag q readyRaw hfin preA hterm
  have hroots_c1 : modelPub.roots.1 = g32R0 c x w hwh pc H k8 := by
    rw [q.publication]; dsimp only [assemble8]
    have hc1ev := (c1_events47 H s k8.val st_k modelPub q).1
    rw [hc1ev, hpub_eq]; exact preA.hfold_q
  have hroots_c2 : modelPub.roots.2.1 =
      root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
        (g32Rand c pc H k8).salts := by
    rw [q.publication]; dsimp only [assemble8]
    have hc2ev := (c2_events49 H s k8.val st_k modelPub q).1
    rw [hc2ev, hpub_eq]; exact preA.hr1_c2
  have hopen_ge27 := open_ge27_of_stage27 c pc H k8 st_k modelPub q
  obtain ⟨ho_prior, hrow14_fm⟩ := row14_filterMap_of_stage27 c pc H k8 st_k modelPub q
  obtain ⟨u25, v26, hcirc_rows, hu_row, hv_row, hu_pay, hv_pay⟩ := cirA.hcirc_rows
  have hpr_eq : priorRecords o =
      PublishedRecord8.mk 14 (Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)) ::
        ((q.sc.rows ++ [u25, v26]).map fun z => PublishedRecord8.mk z.row z.payload) := by
    unfold priorRecords
    change o.priorResult.priorCall.privateRun.events.filterMap row14FilterSem ++ _ = _
    have ho_rows : o.priorResult.rows = q.sc.rows ++ [u25, v26] := by
      rw [ho_prior]; change q.sc.rows ++ q.circ.rows = _; rw [hcirc_rows]
    rw [hrow14_fm, ho_rows]
    rfl
  have hrec_lt27 : ∀ r < 27, recordPayload modelPub.records r =
      recordPayload (PublishedRecord8.mk 14
        (Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)) ::
        ((q.sc.rows ++ [u25, v26]).map fun z => PublishedRecord8.mk z.row z.payload)) r := by
    intro r hr
    rw [← hpr_eq]
    unfold recordPayload
    have hmr : modelPub.records = priorRecords o ++
        (q.op.first.map (fun b => PublishedRecord8.mk b.row b.payload) ++
         (q.op.second.toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
         (q.op.queries.toList.map fun q => PublishedRecord8.mk 31 q.payload)) :=
      congrArg PVSim.Causal.Publication.records q.publication
    rw [hmr, find?_append_right_false_sem]
    intro b hb
    have := hopen_ge27 b hb
    simp only [beq_eq_false_iff_ne]; omega
  set r14 := rustSemOfPrefixR (g32Sw x w hwh).pubR (g32Sw x w hwh).sp
    (g32Sw x w hwh).hsem (g32Sw x w hwh).pc (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol
    (g32DCol c pc H k8) (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8)
    (g32Checks x w hwh) (Pf 14)
  have hsem_recs := sem_records_eq_of_prior modelPub.roots.2.1 modelPub.records
    ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
    q.sc.rows u25 v26
    (encodeLow (SemanticPayloadView.claimPayloadAt14
      (HonestStoredRoots.setRoot
        (semOf Pf (g32SemRaw c x w hwh pc H k8))
        (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
          (g32Rand c pc H k8).salts))))
    (SelectedFieldSequenceCodec.encodeLow (oOf Pf (g32OpenRule c x w hwh pc H k8)).row25)
    (SelectedFieldSequenceCodec.encodeLow (oOf Pf (g32OpenRule c x w hwh pc H k8)).row26)
    (fun j => FixedWidthDecoder.encode encodeLow
      (SemanticPayloadView.coeffAt
        (HonestStoredRoots.setRoot
          (semOf Pf (g32SemRaw c x w hwh pc H k8))
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
            (g32Rand c pc H k8).salts)) j))
    hrec_lt27 cirA.hsc_len
    (fun j => by
      obtain ⟨zj, hget, hrow, hpay⟩ := cirA.hsc_rows j
      refine ⟨zj, hget, hrow, ?_⟩
      rw [hpay]
      exact congrArg (FixedWidthDecoder.encode encodeLow)
        (coeffAt_setRoot_semOf Pf (g32SemRaw c x w hwh pc H k8)
          (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 P))
            (g32Rand c pc H k8).salts)
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
            (g32Rand c pc H k8).salts) j).symm)
    hu_row hv_row
    (by
      rw [preA.hmask_eq, wide_q4OfQM31Exact_eq_encodeLow]
      exact congrArg encodeLow
        (claimPayloadAt14_setRoot_semOf Pf (g32SemRaw c x w hwh pc H k8)
          (root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2)))
            (g32Rand c pc H k8).salts)
          (ComposeW8.lowOf r14.maskSum)
          (by
            dsimp only [g32SemRaw, semRuleRawOfR, PayloadW10.payloads]
            rw [dite_eq_right (show (14 : Nat) ≠ 2 by omega), dite_eq_left rfl])).symm)
    hu_pay hv_pay
  exact ⟨preA.hp_eq, preA.hsalts, preA.offPole, preA.c1_leaf_eq, preA.c2_leaf_eq, hroots_c1, hroots_c2,
    ⟨preA.hlam, preA.hchi, preA.hlater, cirA.hsc_al⟩,
    ⟨preA.hh1_const, cirA.hcols_coeff⟩,
    cirA.hcirc_eq,
    ⟨hsem_recs.1, by rw [hsem_recs.2.1, hroots_c2], hsem_recs.2.2.1, hsem_recs.2.2.2.1,
      hsem_recs.2.2.2.2.1, hsem_recs.2.2.2.2.2⟩⟩

end CpAlign
end
