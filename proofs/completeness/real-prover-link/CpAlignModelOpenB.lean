import PlatformWord
import CpAlignModelOpenA

/-!
# CpAlign Stages 18–22 Opening Rows 30–31 Assembly (`CpAlignModelOpenB`)

Slim module assembling `model_open_steps_aligned` (rows `27..31`, folded Tree-2 `d3`,
root `r2`, queries `qs`, `¬ Row31Refused`, and `ModelOpenSteps`).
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

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain Native.node NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot
  AspisR1.RoundPairing.roundPolynomial AspisR1.RoundPairing.primalFold AspisR1.RoundPairing.dualFold
  PTOP.ProtocolRecords.round PTOP.ProtocolRecords.fold PTOP.ProtocolRecords.dual
  PTOP.SpecAttemptPivot.weights PTOP.ProtocolRecords.lineEval
  HonestOpeningClaims.batch HonestOpeningFolds.weights
  PVSim.Causal.foldedEvents6
  g32OpenRule g32VRule g32SemRule g32C2Rule g32R0

theorem model_open_steps_aligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) (hfin : finiteReady readyRaw = q.ready)
    (hgs : PVSim.Prelude.getSecrets (coinsOf50 pc k8) (c.effects.data k8.val).available =
      .ok (runOfEmitted c pc H k8).2)
    (hprior_lt27 : ∀ rec ∈ priorRecords (body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2, rec.row < 27)
    (semAl : ModelSemAligned c x w hwh pc H k8 st_k
      modelPub pub q readyRaw) :
    ModelOpenSteps c x w hwh pc H k8 st_k modelPub pub q := by
  let s := attemptInput c pc
  let s7 := attemptInput27 H s k8.val st_k
  let d := attemptData7 (backbone21 s).data k8.val st_k
  let B := g32B c x w hwh pc H k8
  let Pf := g32Pf c x w hwh pc H k8 pub
  have hPf_def : ∀ n, Pf n = prefixOf [] H pub B n := fun _ => rfl
  obtain ⟨aw, ae, ha5_row⟩ := rowOf_arith5_eq c realModelGuard4
  let m5 := restrictMaterial5 ⟨restrictMaterial4
    ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
  let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
    liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
      (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
  have ha5 : (backbone21 s).arith5 = A5 := by
    change liftArith521 (rowOf c realModelGuard4).arith5 = A5
    rw [ha5_row]; rfl
  have hop_eq := opening_ctx_seed_eq c pc H k8 st_k modelPub pub hpub_eq q hgs
  dsimp only at hop_eq
  rw [ha5] at hop_eq
  obtain ⟨g27, qPV, k28, wPV, b29, q1PV, w1PV, wordPV, d3, b30, fmPV, qr31, qs, s32,
      hg27_def, hqPV_def, hk28_def, hw_opt, hb29_def, hq1_def, hw1_def, hev_opt, hd3_def,
      hb30_def, hfm_def, hqr31_def, hq_out, hop_first, hop_second, hop_queries, hop_rho, htree_eq⟩ :=
    closedOpening6_success_decompose A5 m5 pub H q.circ.state (nonceId d.coins.1)
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2.saltSeed q.op hop_eq q.op_cut
  obtain ⟨hg27_pay, hg27_adv, hqPV_eq⟩ :=
    model_open_row_27 c x w hwh pc H k8 st_k
      modelPub pub q readyRaw hfin semAl aw ae g27 qPV hg27_def hqPV_def
  obtain ⟨hk28_pay, hk28_adv, hwPV_val⟩ :=
    model_open_row_28 c x w hwh pc H k8 st_k
      modelPub pub q readyRaw semAl aw ae g27 qPV k28 wPV hg27_adv hqPV_eq hk28_def hw_opt
  obtain ⟨hb29_pay, hb29_adv, hq1_eq, hw1_eq⟩ :=
    model_open_row_29 c x w hwh pc H k8 st_k
      modelPub pub q readyRaw semAl aw ae qPV k28 wPV b29 q1PV w1PV
      hk28_adv hqPV_eq hwPV_val hb29_def hq1_def hw1_def
  let mH := coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
    (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
  let rr := rowsRuleOf (Pf 27)
  let gammaW := chalVal (chalAt [] H pub B 27)
  let kappaW := chalVal (chalAt [] H pub B 28)
  let a0W := chalVal (chalAt [] H pub B 29)
  have hm_const : ∀ n, 2 ≤ n → n ≤ 33 →
      coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
        (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf n) = mH := fun n hlo hhi =>
    coeffsRuleOfR_eq_of_h1 _ _ _ _ _ _ _ _ (semAl.cols_eq.1 n hlo hhi)
  have hrr_const : ∀ n, 27 ≤ n → n ≤ 33 → rowsRuleOf (Pf n) = rr := fun n hlo hhi => by
    rw [hPf_def n]; exact rowsRuleOf_eq_of_chals H pub B n hlo hhi
  -- Folded codeword `wordPV` and zero-padded Tree-2 `d3`
  have hword_eq : ∀ u : Fin 262144,
      wordPV u = PTOP.Satisfier.ext.symm (wideEquiv.symm (g32VRule c x w hwh pc H k8 (Pf 30) u)) := by
    have hw_def := arith5_evaluate_some c aw ae q1PV wordPV hev_opt
    intro u
    rw [hw_def, g32VRule_eq, hm_const 30 (by omega) (by omega),
      hPf_def 30, readChal_prefix [] H pub B 30 27 (by omega), readChal_prefix [] H pub B 30 29 (by omega)]
    apply congrArg PTOP.Satisfier.ext.symm
    dsimp only [HonestOpeningFolds.V, gammaW, a0W]
    rw [show (fun j => PTOP.Satisfier.ext (q1PV j)) =
      fun j => wideEquiv.symm (HonestOpeningFolds.q1 mH gammaW a0W j) from funext hq1_eq]
    exact (exactFinalEncoder_eq_lineEval (HonestOpeningFolds.q1 mH gammaW a0W) u).symm
  have hd3_pay : ∀ i < 2 ^ 18,
      d3.payload i = FoldedLeafCodec.encodeFolded (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)) i) := by
    intro i _
    rw [hd3_def]
    exact foldedPayload5_eq_encodeFolded_zeroPad A5 (funext (arith5_encode_eq c aw ae)) wordPV
      (g32VRule c x w hwh pc H k8 (Pf 30)) hword_eq i
  have hd3_salt : ∀ i < 2 ^ 18, d3.salt i = (g32Rand c pc H k8).salts 2 i := by
    intro i hi
    have hsalts2 := semAl.hsalts 2 i hi
    simp only [Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hsalts2
    rw [hsalts2, hd3_def]
    have hi' : i < 262144 := hi
    simp only [answerAt, List.getElem?_map, show (2 ^ 18 : Nat) = 262144 by decide,
      List.getElem?_range hi', Option.map_some, Option.getD_some]
  have hr2_fold : foldedRoot6 pub H d3 18 =
      root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)))
        (g32Rand c pc H k8).salts :=
    foldRow_folded_eq_layerN_open pub H d3 (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)))
      (g32Rand c pc H k8).salts hd3_pay hd3_salt 18 (le_refl 18) 0 (by decide)
  have hA5_enc : ∀ {n : Nat} (v : Vector5 n), A5.encode v = encodeE23 v := arith5_encode_eq c aw ae
  -- Row 30 (`r2 || c1` -> `alpha1`)
  have hpay30_eq : bytes (foldedRoot6 pub H d3 18) ++ (A5.encode (A5.round q1PV w1PV)).1 =
      OpeningRecordCodec.stateBytes ((g32OpenRule c x w hwh pc H k8 (Pf 30)).row30.1) ++
      SelectedFieldSequenceCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 30)).row30.2) := by
    rw [hA5_enc, g32OpenRule_row30, hm_const 30 (by omega) (by omega), hrr_const 30 (by omega) (by omega)]
    refine congrArg₂ HAppend.hAppend (by rw [hr2_fold]; rfl) ?_
    rw [hPf_def 30, readChal_prefix [] H pub B 30 27 (by omega),
      readChal_prefix [] H pub B 30 28 (by omega), readChal_prefix [] H pub B 30 29 (by omega)]
    apply encodeE23_eq_encodeWide_seq
    intro k7
    rw [show A5.round q1PV w1PV k7 = PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.round (n := 64)
      (fun i => PTOP.Satisfier.ext (w1PV i)) (fun i => PTOP.Satisfier.ext (q1PV i)) k7) from
      arith5_round_256 c aw ae q1PV w1PV k7,
      show (fun i => PTOP.Satisfier.ext (w1PV i)) =
        fun i => wideEquiv.symm (HonestOpeningFolds.w1 rr kappaW a0W i) from funext hw1_eq,
      show (fun i => PTOP.Satisfier.ext (q1PV i)) =
        fun i => wideEquiv.symm (HonestOpeningFolds.q1 mH gammaW a0W i) from funext hq1_eq,
      ← second_eq_round _ _ _ _ _ (root2OfN AspisRR.RoundKS23.node H
        (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))) (g32Rand c pc H k8).salts),
      ← hPf_def 30]
  have hb30 := row30_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    b29.advanced hb29_adv _ hpay30_eq
  rw [← hb30_def] at hb30
  dsimp only at hb30
  let a1W := chalVal (chalAt [] H pub B 30)
  have ha1_ext : PTOP.Satisfier.ext (ordinarySample5 b30.squeezed) = wideEquiv.symm a1W := by
    rw [hb30.2, e5OfWideExact_eq_ext_symm, Equiv.apply_symm_apply]; rfl
  -- Row 31 (`finalMessage` -> `queries`)
  have hpay31_eq : (A5.encode fmPV).1 =
      SelectedFieldSequenceCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 31)).row31) := by
    rw [hA5_enc, g32OpenRule_row31, hm_const 31 (by omega) (by omega),
      hPf_def 31, readChal_prefix [] H pub B 31 27 (by omega),
      readChal_prefix [] H pub B 31 29 (by omega), readChal_prefix [] H pub B 31 30 (by omega)]
    apply encodeE23_eq_encodeWide_seq
    intro d64
    rw [hfm_def, show (A5.fold q1PV (ordinarySample5 b30.squeezed) false : Vector5 64) d64 =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.fold (n := 64)
        (PTOP.Satisfier.ext (ordinarySample5 b30.squeezed)) (fun i => PTOP.Satisfier.ext (q1PV i)) d64) from
      arith5_fold_false_64 c aw ae q1PV (ordinarySample5 b30.squeezed) d64,
      ha1_ext, show (fun i => PTOP.Satisfier.ext (q1PV i)) =
      fun i => wideEquiv.symm (HonestOpeningFolds.q1 mH gammaW a0W i) from funext hq1_eq,
      ← primalFold_eq_fold, primalFold_final_eq]
  have h31 := row31_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    b30.advanced hb30.1 _ hpay31_eq qs s32 (by rw [← hqr31_def]; exact hq_out)
  dsimp only at h31
  have hr2_pub : modelPub.roots.2.2 =
      root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)))
        (g32Rand c pc H k8).salts := by
    rw [q.publication]; dsimp only [assemble8]
    have hfev := (folded_events49 H s k8.val st_k modelPub q d3 (by rw [hpub_eq]; exact htree_eq)).1
    rw [hfev, hpub_eq]; exact hr2_fold
  have hqs_pub : modelPub.queries = qs := by
    have hch : some (PublicChallenges7.mk q.sem.lambda q.sem.chi q.sem.later q.sc.cursor.alpha
        q.circ.z0 q.circ.z1 (gammaSample5 g27.squeezed) (ordinarySample5 k28.squeezed)
        (ordinarySample5 b29.squeezed) (ordinarySample5 b30.squeezed)
        qr31.outcome.positions (Semantic.sample (blockAnswers5 H s32 32 []).squeezed)) = some q.received := by
      have h := q.challenges
      unfold challenges7 at h
      rw [hop_first, hop_second, hop_queries, hop_rho] at h
      exact h
    have hrec := Option.some.inj hch
    have hmq := congrArg PVSim.Causal.Publication.queries q.publication
    rw [hmq]; dsimp only [assemble8]
    rw [← hrec, hq_out]; rfl
  have hrecs_open := open_records_extract
    (priorRecords (body27 H s7 d).2) hprior_lt27 g27 k28 b29 b30 qr31
    (by rw [hg27_def]; exact blockAnswers5_row ..)
    (by rw [hk28_def]; exact blockAnswers5_row ..)
    (by rw [hb29_def]; exact blockAnswers5_row ..)
    (by rw [hb30_def]; exact blockAnswers5_row ..)
  have hmr_eq : modelPub.records = priorRecords (body27 H s7 d).2 ++
      (([g27, k28, b29].map fun b => PublishedRecord8.mk b.row b.payload) ++
       ((some b30).toList.map fun b => PublishedRecord8.mk b.row b.payload) ++
       ((some qr31).toList.map fun q => PublishedRecord8.mk 31 q.payload)) := by
    have hmr := congrArg PVSim.Causal.Publication.records q.publication
    rw [hmr]; dsimp only [assemble8]
    rw [hop_first, hop_second, hop_queries]
    rfl
  rw [← hmr_eq] at hrecs_open
  have h30_rt : OpeningRecordCodec.stateBytes ((g32OpenRule c x w hwh pc H k8 (Pf 30)).row30.1) =
      bytes (root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)))
        (g32Rand c pc H k8).salts) := by
    rw [g32OpenRule_row30]; rfl
  refine ⟨h31.2.1, hr2_pub, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨s32, by rw [hqs_pub]; exact h31.1⟩,
    ⟨d3, htree_eq, hd3_pay, hd3_salt⟩⟩
  · exact hrecs_open.1.trans hg27_pay
  · exact hrecs_open.2.1.trans hk28_pay
  · exact hrecs_open.2.2.1.trans hb29_pay
  · exact hrecs_open.2.2.2.1.trans (by rw [hb30_def]; exact hpay30_eq.trans (congrArg (· ++ _) h30_rt))
  · exact hrecs_open.2.2.2.2.trans (by rw [hqr31_def]; exact hpay31_eq)

end CpAlign
end
