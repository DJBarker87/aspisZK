import PlatformWord
import CpAlignModelSem
import CpAlignModelOpenPre

/-!
# CpAlign Stages 18–22 Opening Rows 27–29 Alignment (`CpAlignModelOpenA`)

Slim module proving the first half of opening-stage alignment (rows `27..29`):
- `arith5_*` / `g32OpenRule_row*` / `opening_ctx_seed_eq`
- `ModelOpenSteps`
- `model_open_rows_27_28` (rows `27..28`: `y1`, `gamma`, `batch`, `inactive`, `kappa`, `weights`)
- `model_open_row_29` (row `29`: `first`, `alpha0`, `q1`, `w1`).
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
open AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestRunW5 AspisRefine.HonestExistsW5 AspisRefine.HonestPackedOpenings
open AspisRefine.HonestSparseTree AspisRefine.HonestSparseRoot AspisRefine.HonestMerkleSlotW5
open AspisRefine.HonestMerkleWireW5 AspisRefine.HonestStoredOpening AspisRefine.HonestAuthenticationAssembly
open AspisRefine.HonestMergedWire AspisRefine.HonestOpeningReadW5 AspisRefine.HonestSemanticReadW5 AspisRefine.HonestStoredW5
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open AspisRefine.HonestExplicitAcceptW17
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

theorem pvG_embedding_eq_open : pvG.embedding = Native.embedding := rfl

theorem columnsAt23_pvG_eq (c : CompiledPayment) (r : Ready21) (l ch : MF) :
    columnsAt23 modelPivot pvG MBase pvLayout MWords MTower (WR c).pre (WR c).index (WR c).variant r l ch =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower (WR c).pre (WR c).index (WR c).variant r l ch := by
  rw [← protocolLayout_eq_pvLayout c]
  rfl

theorem rowOf_arith5_eq (c : CompiledPayment) (g4 : PublicChallenges7 → Bool) :
    ∃ (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool),
      (rowOf c g4).arith5 =
        arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
          (WR c).pre (WR c).index (WR c).variant Native.node aw ae := by
  refine ⟨c.effects.allocateWeights, c.effects.allocateEvaluation, ?_⟩
  dsimp only [rowOf, rowQuickInputAllSlots, PTOP.R2L.Asm3.rowQuickInput, ManySpend.input,
    PTOP.ComposeFinal52P.I52, PTOP.ComposeArithmetic23P.instance23]
  rw [protocolLayout_eq_pvLayout c]
  rfl

attribute [local irreducible] PTOP.ProtocolRecords.round PTOP.ProtocolRecords.fold PTOP.ProtocolRecords.dual

theorem arith5_round_1024 (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (q w : Vector5 1024) (k : Fin 7) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).round q w k =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.round (n := 256)
        (fun i => PTOP.Satisfier.ext (w i)) (fun i => PTOP.Satisfier.ext (q i)) k) := by
  change roundE23 PTOP.Satisfier.ext q w k = _
  unfold roundE23
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem arith5_round_256 (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (q w : Vector5 256) (k : Fin 7) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).round q w k =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.round (n := 64)
        (fun i => PTOP.Satisfier.ext (w i)) (fun i => PTOP.Satisfier.ext (q i)) k) := by
  change roundE23 PTOP.Satisfier.ext q w k = _
  unfold roundE23
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem arith5_fold_false_256 (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (q : Vector5 1024) (a : E5) (j : Fin 256) :
    ((liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).fold q a false : Vector5 256) j =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.fold (n := 256) (PTOP.Satisfier.ext a)
        (fun i => PTOP.Satisfier.ext (q i)) j) := by
  unfold liftArith521 arithmetic523
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem arith5_fold_true_256 (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : Vector5 1024) (a : E5) (j : Fin 256) :
    ((liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).fold w a true : Vector5 256) j =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.dual (n := 256) (PTOP.Satisfier.ext a)
        (fun i => PTOP.Satisfier.ext (w i)) j) := by
  unfold liftArith521 arithmetic523
  simp only [↓reduceIte]

theorem arith5_fold_false_64 (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (q : Vector5 256) (a : E5) (j : Fin 64) :
    ((liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).fold q a false : Vector5 64) j =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.fold (n := 64) (PTOP.Satisfier.ext a)
        (fun i => PTOP.Satisfier.ext (q i)) j) := by
  unfold liftArith521 arithmetic523
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem arith5_encode_eq (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool) :
    ∀ {n : Nat} (v : Vector5 n),
      (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).encode v =
        PTOP.ComposeArithmetic23P.encodeE23 v := fun _ => rfl

theorem arith5_columns_eq (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool) (m : Material5) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).columns m =
      columnsAt23 modelPivot pvG MBase pvLayout MWords MTower (WR c).pre (WR c).index (WR c).variant
        (restrictOpening21 m).material.ready (MRep (restrictOpening21 m).material.semantic.lambda)
        (MRep (restrictOpening21 m).material.semantic.chi) := rfl

theorem arith5_y1_eq (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (C : Columns PTOP.Satisfier.F 10) (z : Circle4) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).y1 C z =
      fun l => PTOP.Satisfier.ext.symm (pvG.embedding
        (PTOP.LateRowsPivot.circleL (MRep z.1) (MRep z.2)
          (PTOP.LateRowsPivot.coefficient pvG.order (C l)))) := rfl

theorem arith5_batch_eq (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (C : Columns PTOP.Satisfier.F 10) (gamma : E5) (j : Fin 1024) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).batch C gamma j =
      PTOP.Satisfier.ext.symm (batchedLift pvG.order pvG.embedding (PTOP.Satisfier.ext gamma) C j) := rfl

theorem arith5_inactive_eq (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (qv : Vector5 1024) (m : Material5) :
    (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).inactive qv m =
      PTOP.Satisfier.ext.symm (∑ j : Fin 1024, PTOP.Satisfier.ext (qv j) *
        pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
          (PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive) j)) := rfl

theorem blockAnswers5_row (H : Hash) (st : State) (r : Nat) (pay : Bytes) :
    (blockAnswers5 H st r pay).row = r := rfl

theorem arith5_weights_some (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (m : Material5) (kap : E5) (w : Vector5 1024)
    (h : (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).weights m kap = some w) :
    w = fun j => PTOP.Satisfier.ext.symm
      (PTOP.SpecAttemptPivot.weights modelPivot
        (openingPublic23 pvG MRep (restrictOpening21 m) (PTOP.Satisfier.ext kap)) j) := by
  unfold liftArith521 arithmetic523 at h
  dsimp only at h
  by_cases haw : aw (restrictOpening21 m) kap = true
  · rw [ite_eq_left haw] at h; exact (Option.some.inj h).symm
  · rw [ite_eq_right haw] at h; cases h

theorem arith5_evaluate_some (c : CompiledPayment)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (q1 : Vector5 256) (word : Vector5 262144)
    (h : (liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)).evaluate q1 = some word) :
    word = fun u => PTOP.Satisfier.ext.symm
      (PTOP.ProtocolRecords.lineEval (fun j => PTOP.Satisfier.ext (q1 j)) (Native.node u.val)) := by
  unfold liftArith521 arithmetic523 at h
  dsimp only at h
  by_cases hae : ae q1 = true
  · rw [ite_eq_left hae] at h; exact (Option.some.inj h).symm
  · rw [ite_eq_right hae] at h; cases h

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain Native.node NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot
  AspisR1.RoundPairing.roundPolynomial AspisR1.RoundPairing.primalFold AspisR1.RoundPairing.dualFold
  PTOP.SpecAttemptPivot.weights PTOP.ProtocolRecords.lineEval
  HonestOpeningClaims.batch HonestOpeningFolds.weights
  PVSim.Causal.foldedEvents6

theorem g32OpenRule_row27 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row27 =
      HonestOpeningClaims.row27
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) := rfl

theorem g32OpenRule_row28 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row28 =
      HonestOpeningClaims.row28
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) (readChal P 27) := rfl

theorem g32OpenRule_row29 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row29 =
      HonestOpeningFolds.first
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) (readChal P 27) (readChal P 28) := rfl

theorem g32OpenRule_row30 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row30 =
      HonestOpeningFolds.second
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (rowsRuleOf P) (readChal P 27) (readChal P 28) (readChal P 29)
        (root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 P))
          (g32Rand c pc H k8).salts) := rfl

theorem g32OpenRule_row31 (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    (g32OpenRule c x w hwh pc H k8 P).row31 =
      HonestOpeningFolds.final
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (readChal P 27) (readChal P 29) (readChal P 30) := rfl

theorem g32VRule_eq (c : CompiledPayment) (x : R0P.Public HonestSpend.M31)
    (w : SpendRelation.Wspend) (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (P : LiteralTranscript.Prefix) :
    g32VRule c x w hwh pc H k8 P =
      HonestOpeningFolds.V
        (coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
          (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) P)
        (readChal P 27) (readChal P 29) := rfl

attribute [local irreducible] g32OpenRule g32VRule g32SemRule g32C2Rule g32R0

theorem coeffsRuleOfR_eq_of_h1 (C : R0P.Trace HonestSpend.M31)
    (gCol dCol : Fin 1024 → QM31Exact) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sorted : List (Fin 1024)) (padQ : Fin 1024 → QM31Exact)
    (P1 P2 : LiteralTranscript.Prefix)
    (hh1 : h1OfPrefix reg sorted padQ P1 = h1OfPrefix reg sorted padQ P2) :
    coeffsRuleOfR C gCol dCol reg sorted padQ P1 = coeffsRuleOfR C gCol dCol reg sorted padQ P2 := by
  unfold coeffsRuleOfR; rw [hh1]

theorem rowsRuleOf_eq_of_chals (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (n : Nat) (hlo : 27 ≤ n) (hhi : n ≤ 33) :
    rowsRuleOf (prefixOf [] H pub B n) = rowsRuleOf (prefixOf [] H pub B 27) := by
  unfold rowsRuleOf
  have hcs : List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (prefixOf [] H pub B n) i)) =
      List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (prefixOf [] H pub B 27) i)) := by
    apply congrArg List.ofFn
    funext i
    rw [prefixQ_eq_chalAt H pub B n i (by omega), prefixQ_eq_chalAt H pub B 27 i (by omega)]
  rw [hcs, readChal_prefix [] H pub B n 25 (by omega), readChal_prefix [] H pub B 27 25 (by omega),
    readChal_prefix [] H pub B n 26 (by omega), readChal_prefix [] H pub B 27 26 (by omega)]

private theorem prelude_reads_pf_bf (d : AttemptData) (pub : AspisRR.Public) (H : Bytes → State)
    (sec : PVSim.Prelude.Secrets) (hgs : PVSim.Prelude.getSecrets d.coins d.available = .ok sec) :
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes d.variant (H pf.address) sec.nonce
    (pf.address, H pf.address) ∈ (eval H (preludeProgram14m d pub)).1 ∧
    (bf.address, H bf.address) ∈ (eval H (preludeProgram14m d pub)).1 := by
  dsimp only
  unfold preludeProgram14m PVSim.Causal.preludeCode
  rw [hgs]
  simp only [askAll, eval, answerAt, List.getElem?_cons_zero, Option.getD_some,
    List.mem_cons, true_or, or_true, and_self]

theorem opening_ctx_seed_eq
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hgs : PVSim.Prelude.getSecrets (coinsOf50 pc k8) (c.effects.data k8.val).available =
      .ok (runOfEmitted c pc H k8).2) :
    let s := attemptInput c pc
    let d := attemptData7 (backbone21 s).data k8.val st_k
    let m5 := restrictMaterial5 ⟨restrictMaterial4
      ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
    q.op = closedOpening6 (backbone21 s).arith5 m5 pub H 2 q.circ.state (nonceId d.coins.1)
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.saltSeed := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  obtain ⟨m5, ctx5, seed5, st5, hm, hop⟩ := body_opening26 H s7 d q.op q.opening
  have hp := (prefix_materials26 H s7 d q.ready q.sem q.accepted q.semantic).2
  have hcut : (body27 H s7 d).2.priorResult.cut = .success := q.body_cut
  have hsc : (body27 H s7 d).2.priorResult.sumcheck = some q.sc := q.sumcheck
  have hcirc : (body27 H s7 d).2.priorResult.circle = some q.circ := q.circle
  unfold body27 at hcut hsc hcirc
  rw [six_priorResult26] at hcut hsc hcirc
  unfold openingMaterial6 at hm
  rw [hcut, hsc, hcirc, hp] at hm
  have hd_coins : d.coins = coinsOf50 pc k8 := by
    simp [d, s, attemptData7, backbone21, attemptInput, withCoins50, k8.isLt]
  have hd_avail : d.available = (c.effects.data k8.val).available := by
    simp [d, s, attemptData7, backbone21, attemptInput, withCoins50, k8.isLt, rowOf_available]
  have hd_var : d.variant = 2 := rfl
  have hs7_pub : s7.publicInput = pub := hpub_eq
  rw [hd_coins, hd_avail, hgs] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨hm_eq, hctx_eq, hseed_eq, hst_eq⟩ := hm
  have hpf_bf := prelude_reads_pf_bf d pub H (runOfEmitted c pc H k8).2 (by rw [hd_coins, hd_avail]; exact hgs)
  dsimp only at hpf_bf
  have hp4_sub : ∀ av ∈ (eval H (preludeProgram14m d pub)).1,
      av ∈ (eval H (honestCode4 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4)).1 := by
    intro av hav
    rw [hs7_pub]
    unfold honestCode4 honestCode3
    simp only [eval_bind, record_eval, List.mem_append]
    exact Or.inl (Or.inl hav)
  have hpf_ans : received (eval H (honestCode4 (fun _ : Unit => d) () s7.publicInput s7.history
      s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4)).1 (ExtraFrame.statement pub.pubBytes).address =
      H (ExtraFrame.statement pub.pubBytes).address :=
    received_answer8 H _ _ (hp4_sub _ hpf_bf.1)
  have hbf_ans : received (eval H (honestCode4 (fun _ : Unit => d) () s7.publicInput s7.history
      s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4)).1
      (ExtraFrame.precommit pub.pubBytes d.variant (H (ExtraFrame.statement pub.pubBytes).address)
        (runOfEmitted c pc H k8).2.nonce).address =
      H (ExtraFrame.precommit pub.pubBytes d.variant (H (ExtraFrame.statement pub.pubBytes).address)
        (runOfEmitted c pc H k8).2.nonce).address :=
    received_answer8 H _ _ (hp4_sub _ hpf_bf.2)
  have hctx_run : ctx5 = (runOfEmitted c pc H k8).1 := by
    rw [← hctx_eq]
    have hpf' : received (eval H (honestCode4 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4)).1 (ExtraFrame.statement s7.publicInput.pubBytes).address =
        H (ExtraFrame.statement pub.pubBytes).address := by
      rw [hs7_pub] at hpf_ans ⊢; exact hpf_ans
    rw [hpf']
    have hbf' : received (eval H (honestCode4 (fun _ : Unit => d) () s7.publicInput s7.history
        s7.helper s7.padding s7.encodeC2 s7.maskSum s7.arith4)).1
        (ExtraFrame.precommit s7.publicInput.pubBytes d.variant (H (ExtraFrame.statement pub.pubBytes).address)
          (runOfEmitted c pc H k8).2.nonce).address =
        H (ExtraFrame.precommit pub.pubBytes 2 (H (ExtraFrame.statement pub.pubBytes).address)
          (runOfEmitted c pc H k8).2.nonce).address := by
      rw [hs7_pub, hd_var] at hbf_ans ⊢; exact hbf_ans
    rw [hbf']
    unfold runOfEmitted
    rw [hgs]
    simp only [hpub_eq]
  have hs7_a5 : s7.arith5 = (backbone21 s).arith5 := rfl
  have hop_ev := openingCode_eval s7.arith5 m5 s7.publicInput H d.variant st5 (nonceId d.coins.1) ctx5 seed5
  have hop' : q.op = closedOpening6 s7.arith5 m5 s7.publicInput H d.variant st5 (nonceId d.coins.1) ctx5 seed5 :=
    hop.trans (congrArg Prod.snd hop_ev)
  rw [hs7_a5, hs7_pub, hd_var, ← hm_eq, ← hst_eq, hctx_run, ← hseed_eq, hs7_pub] at hop'
  exact hop'

/-- Intermediate opening-steps bundle (rows `27..31`, `r2`, queries, folded tree events). -/
structure ModelOpenSteps
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub) : Prop where
  notRef31 :
    let B := g32B c x w hwh pc H k8
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1
  r2_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    modelPub.roots.2.2 = root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts
  open_records_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let oF := oOf Pf (g32OpenRule c x w hwh pc H k8)
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    let r2 := root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts
    recordPayload modelPub.records 27 = SelectedFieldSequenceCodec.encodeLow oF.row27 ∧
    recordPayload modelPub.records 28 = FoldedLeafCodec.encodeWide oF.row28 ∧
    recordPayload modelPub.records 29 = SelectedFieldSequenceCodec.encodeWide oF.row29 ∧
    recordPayload modelPub.records 30 = bytes r2 ++ SelectedFieldSequenceCodec.encodeWide oF.row30.2 ∧
    recordPayload modelPub.records 31 = SelectedFieldSequenceCodec.encodeWide oF.row31
  row31_chal :
    let B := g32B c x w hwh pc H k8
    ∃ s32 : State,
      chalAt [] H pub B 31 = UnifiedSampler.liftQuery (.ok modelPub.queries, s32)
  folded_tree_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    ∃ d3 : PModel.Input,
      q.op.tree = foldedEvents6 pub H d3 18 ∧
      (∀ i < 2 ^ 18, d3.payload i = FoldedLeafCodec.encodeFolded (vD i)) ∧
      (∀ i < 2 ^ 18, d3.salt i = (g32Rand c pc H k8).salts 2 i)


end CpAlign
end
