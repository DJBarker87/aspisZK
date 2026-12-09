import PlatformWord
import CpAlignModelOpenA0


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

private theorem restrictReady21_restrictReady (r : PVSim.Prelude.Ready) :
    restrictReady21 (restrictReady r) = restrictReady21 r := rfl

private theorem restrictOpening21_ready (m : Material5) :
    (restrictOpening21 m).material.ready = restrictReady21 m.material.ready := rfl

private theorem restrictMaterial5_ready (m : Material5) :
    (restrictMaterial5 m).material.ready = restrictReady m.material.ready := rfl

private theorem restrictMaterial4_ready (m : Material4) :
    (restrictMaterial4 m).ready = restrictReady m.ready := rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain Native.node NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot
  AspisR1.RoundPairing.roundPolynomial AspisR1.RoundPairing.primalFold AspisR1.RoundPairing.dualFold
  PTOP.ProtocolRecords.round PTOP.ProtocolRecords.fold PTOP.ProtocolRecords.dual
  PTOP.SpecAttemptPivot.weights PTOP.ProtocolRecords.lineEval
  HonestOpeningClaims.batch HonestOpeningFolds.weights
  PVSim.Causal.foldedEvents6 PVSim.Causal.restrictReady PVSim.Causal.finiteReady
  PTOP.ComposeArithmetic23P.columnsAt23 PTOP.ComposeArithmetic23P.arithmeticColumns23
  g32OpenRule g32VRule g32SemRule g32C2Rule g32R0

private theorem arith5_columns_m5_eq
    (c : CompiledPayment) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) (hfin : finiteReady readyRaw = q.ready)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool) :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    let m5 := restrictMaterial5 ⟨restrictMaterial4
      ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
    let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
      liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
    A5.columns (restrictMaterial5 m5) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
        (MRep q.sem.lambda) (MRep q.sem.chi) := by
  intro d m5 A5
  have hready_m5 : (restrictOpening21 (restrictMaterial5 m5)).material.ready = restrictReady21 readyRaw := by
    rw [restrictOpening21_ready, restrictMaterial5_ready, restrictReady21_restrictReady]
    dsimp only [m5]
    rw [restrictMaterial5_ready, restrictReady21_restrictReady]
    change restrictReady21 (restrictMaterial4 ⟨pub, d.variant, d.witness, q.ready, q.sem⟩).ready = _
    rw [restrictMaterial4_ready, restrictReady21_restrictReady, ← hfin, restrictReady21_finiteReady]
  have hlam_m5 : (restrictOpening21 (restrictMaterial5 m5)).material.semantic.lambda = q.sem.lambda := rfl
  have hchi_m5 : (restrictOpening21 (restrictMaterial5 m5)).material.semantic.chi = q.sem.chi := rfl
  rw [show A5.columns (restrictMaterial5 m5) =
    columnsAt23 modelPivot pvG MBase pvLayout MWords MTower (WR c).pre (WR c).index (WR c).variant
      (restrictOpening21 (restrictMaterial5 m5)).material.ready
      (MRep (restrictOpening21 (restrictMaterial5 m5)).material.semantic.lambda)
      (MRep (restrictOpening21 (restrictMaterial5 m5)).material.semantic.chi) from
    arith5_columns_eq c aw ae (restrictMaterial5 m5)]
  rw [hready_m5, hlam_m5, hchi_m5]
  exact columnsAt23_pvG_eq c (restrictReady21 readyRaw) (MRep q.sem.lambda) (MRep q.sem.chi)

private theorem model_open_row_27_pay
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) (hfin : finiteReady readyRaw = q.ready)
    (semAl : ModelSemAligned c x w hwh pc H k8 st_k
      modelPub pub q readyRaw)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (g27 : Block5) :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    let m5 := restrictMaterial5 ⟨restrictMaterial4
      ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
    let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
      liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
    g27 = blockAnswers5 H (H (OpeningFrame5.start 2 q.circ.state).address) 27
      (A5.encode (A5.y1 (A5.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 →
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    g27.payload = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 27)).row27) ∧
    g27.advanced = (chalAt [] H pub B 27).2 ∧
    PTOP.Satisfier.ext (gammaSample5 g27.squeezed) = wideEquiv.symm (chalVal (chalAt [] H pub B 27)) := by
  intro d m5 A5 hg27_def B Pf
  have hPf_def : ∀ n, Pf n = prefixOf [] H pub B n := fun _ => rfl
  let C_pv := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
    (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) (MRep q.sem.lambda) (MRep q.sem.chi)
  have hcols_m5 : A5.columns (restrictMaterial5 m5) = C_pv :=
    arith5_columns_m5_eq c pc H k8 st_k modelPub pub q readyRaw hfin aw ae
  have hmz1 : (restrictMaterial5 m5).z1 = q.circ.z1 := rfl
  let mH := coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
    (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
  have hm_const27 : coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 27) = mH :=
    coeffsRuleOfR_eq_of_h1 _ _ _ _ _ _ _ _ (semAl.cols_eq.1 27 (by omega) (by omega))
  let alphaF : Fin 10 → PTOP.Satisfier.F := fun k =>
    qm31Equiv.symm (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + k.val))))
  let zxF : Fin 2 → PTOP.Satisfier.F := fun j => if j = 0 then MRep q.circ.z0.1 else MRep q.circ.z1.1
  let zyF : Fin 2 → PTOP.Satisfier.F := fun j => if j = 0 then MRep q.circ.z0.2 else MRep q.circ.z1.2
  have halpha_rows : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha
        ((List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 27) i))).map Subtype.val) k =
      wideEquiv (Native.embedding (alphaF k)) := by
    intro k
    unfold SelectedOpeningFunctionals.alpha
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (show 15 + k.val < 25 by omega), Option.getD_some, Function.comp_def]
    change IdentifyW6.lift (PayloadW10.prefixQ (Pf 27) ⟨15 + k.val, by omega⟩) =
      wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (alphaF k))
    rw [hPf_def 27, prefixQ_eq_chalAt H pub B 27 ⟨15 + k.val, by omega⟩ (by dsimp only; have := k.isLt; omega),
      wideEquiv_algebraMap, RingEquiv.apply_symm_apply]
  have hA5_enc : ∀ {n : Nat} (v : Vector5 n), A5.encode v = encodeE23 v := arith5_encode_eq c aw ae
  have hA5_y1 : ∀ C z, A5.y1 C z = fun l => PTOP.Satisfier.ext.symm (pvG.embedding
      (PTOP.LateRowsPivot.circleL (MRep z.1) (MRep z.2)
        (PTOP.LateRowsPivot.coefficient pvG.order (C l)))) := arith5_y1_eq c aw ae
  have hpay27_eq : (A5.encode (A5.y1 (A5.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 =
      SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 27)).row27) := by
    rw [hcols_m5, hmz1, hA5_enc, hA5_y1, g32OpenRule_row27, hm_const27]
    exact row27_payload_eq_encodeY1 mH C_pv semAl.cols_eq.2
      (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 27) i)))
      (readChal (Pf 27) 25) (readChal (Pf 27) 26) alphaF zxF zyF halpha_rows
      (by simpa [zxF] using semAl.circ_eq.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.1)
      (by simpa [zxF] using semAl.circ_eq.2.2.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.2.2.1)
      q.circ.z1 (by simp [zxF]) (by simp [zyF])
  have hg27 := row27_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    (H (OpeningFrame5.start 2 q.circ.state).address) semAl.circ_eq.1 _ hpay27_eq
  rw [← hg27_def] at hg27; dsimp only at hg27
  refine ⟨by rw [hg27_def]; exact hpay27_eq, hg27.1, ?_⟩
  rw [hg27.2, e5OfWideExact_eq_ext_symm, Equiv.apply_symm_apply]; rfl

theorem model_open_row_27
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready) (hfin : finiteReady readyRaw = q.ready)
    (semAl : ModelSemAligned c x w hwh pc H k8 st_k
      modelPub pub q readyRaw)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (g27 : Block5) (qPV : Vector5 1024) :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    let m5 := restrictMaterial5 ⟨restrictMaterial4
      ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
    let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
      liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
    g27 = blockAnswers5 H (H (OpeningFrame5.start 2 q.circ.state).address) 27
      (A5.encode (A5.y1 (A5.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 →
    qPV = A5.batch (A5.columns (restrictMaterial5 m5)) (gammaSample5 g27.squeezed) →
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let mH := coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
    let gammaW := chalVal (chalAt [] H pub B 27)
    g27.payload = SelectedFieldSequenceCodec.encodeLow ((g32OpenRule c x w hwh pc H k8 (Pf 27)).row27) ∧
    g27.advanced = (chalAt [] H pub B 27).2 ∧
    (∀ j : Fin 1024, PTOP.Satisfier.ext (qPV j) = wideEquiv.symm (HonestOpeningClaims.batch mH gammaW j)) := by
  intro d m5 A5 hg27_def hqPV_def B Pf mH gammaW
  obtain ⟨hpay, hadv, hgamma_ext⟩ :=
    model_open_row_27_pay c x w hwh pc H k8 st_k
      modelPub pub q readyRaw hfin semAl aw ae g27 hg27_def
  let C_pv := columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
    (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw) (MRep q.sem.lambda) (MRep q.sem.chi)
  have hcols_m5 : A5.columns (restrictMaterial5 m5) = C_pv :=
    arith5_columns_m5_eq c pc H k8 st_k modelPub pub q readyRaw hfin aw ae
  have hA5_batch : ∀ C gamma j, A5.batch C gamma j =
      PTOP.Satisfier.ext.symm (batchedLift pvG.order pvG.embedding (PTOP.Satisfier.ext gamma) C j) :=
    arith5_batch_eq c aw ae
  refine ⟨hpay, hadv, fun j => ?_⟩
  rw [hqPV_def, hcols_m5, hA5_batch, Equiv.apply_symm_apply, hgamma_ext, pvG_embedding_eq_open]
  exact (batch_eq_batchedLift mH C_pv semAl.cols_eq.2 gammaW j).symm

theorem model_open_row_28
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready)
    (semAl : ModelSemAligned c x w hwh pc H k8 st_k
      modelPub pub q readyRaw)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (g27 : Block5) (qPV : Vector5 1024) (k28 : Block5) (wPV : Vector5 1024) :
    let d := attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k
    let m5 := restrictMaterial5 ⟨restrictMaterial4
      ⟨pub, d.variant, d.witness, q.ready, q.sem⟩, q.sc.cursor.alpha, q.circ.z0, q.circ.z1⟩
    let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
      liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let mH := coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
    let rr := rowsRuleOf (Pf 27)
    let gammaW := chalVal (chalAt [] H pub B 27)
    let kappaW := chalVal (chalAt [] H pub B 28)
    g27.advanced = (chalAt [] H pub B 27).2 →
    (∀ j : Fin 1024, PTOP.Satisfier.ext (qPV j) = wideEquiv.symm (HonestOpeningClaims.batch mH gammaW j)) →
    k28 = blockAnswers5 H g27.advanced 28 (A5.encode (fun _ : Fin 1 => A5.inactive qPV (restrictMaterial5 m5))).1 →
    A5.weights (restrictMaterial5 m5) (ordinarySample5 k28.squeezed) = some wPV →
    k28.payload = FoldedLeafCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 28)).row28) ∧
    k28.advanced = (chalAt [] H pub B 28).2 ∧
    (∀ j : Fin 1024, PTOP.Satisfier.ext (wPV j) = wideEquiv.symm (HonestOpeningFolds.weights rr kappaW j)) := by
  intro d m5 A5 B Pf mH rr gammaW kappaW hg27_adv hqPV_eq hk28_def hw_opt
  have hPf_def : ∀ n, Pf n = prefixOf [] H pub B n := fun _ => rfl
  have hm_const28 : coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 28) = mH :=
    coeffsRuleOfR_eq_of_h1 _ _ _ _ _ _ _ _ (semAl.cols_eq.1 28 (by omega) (by omega))
  have hrr_const28 : rowsRuleOf (Pf 28) = rr := by
    rw [hPf_def 28]; exact rowsRuleOf_eq_of_chals H pub B 28 (by omega) (by omega)
  let alphaF : Fin 10 → PTOP.Satisfier.F := fun k =>
    qm31Equiv.symm (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + k.val))))
  let zxF : Fin 2 → PTOP.Satisfier.F := fun j => if j = 0 then MRep q.circ.z0.1 else MRep q.circ.z1.1
  let zyF : Fin 2 → PTOP.Satisfier.F := fun j => if j = 0 then MRep q.circ.z0.2 else MRep q.circ.z1.2
  have halpha_rows : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha
        ((List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 27) i))).map Subtype.val) k =
      wideEquiv (Native.embedding (alphaF k)) := by
    intro k
    unfold SelectedOpeningFunctionals.alpha
    simp only [List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (show 15 + k.val < 25 by omega), Option.getD_some, Function.comp_def]
    change IdentifyW6.lift (PayloadW10.prefixQ (Pf 27) ⟨15 + k.val, by omega⟩) =
      wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (alphaF k))
    rw [hPf_def 27, prefixQ_eq_chalAt H pub B 27 ⟨15 + k.val, by omega⟩ (by dsimp only; have := k.isLt; omega),
      wideEquiv_algebraMap, RingEquiv.apply_symm_apply]
  have hA5_enc : ∀ {n : Nat} (v : Vector5 n), A5.encode v = encodeE23 v := arith5_encode_eq c aw ae
  have hpay28_eq : (A5.encode (fun _ : Fin 1 => A5.inactive qPV (restrictMaterial5 m5))).1 =
      FoldedLeafCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 28)).row28) := by
    rw [hA5_enc, show (fun _ : Fin 1 => A5.inactive qPV (restrictMaterial5 m5)) =
        fun _ : Fin 1 => PTOP.Satisfier.ext.symm (∑ j : Fin 1024, PTOP.Satisfier.ext (qPV j) *
          pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
            (PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive) j)) from
      funext fun _ => arith5_inactive_eq c aw ae qPV (restrictMaterial5 m5)]
    rw [g32OpenRule_row28, hm_const28, hrr_const28,
      hPf_def 28, readChal_prefix [] H pub B 28 27 (by omega)]
    exact row28_payload_eq_encodeInactive mH
      (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 27) i)))
      (readChal (Pf 27) 25) (readChal (Pf 27) 26) alphaF zxF zyF halpha_rows
      (by simpa [zxF] using semAl.circ_eq.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.1)
      (by simpa [zxF] using semAl.circ_eq.2.2.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.2.2.1)
      gammaW qPV hqPV_eq
  have hk28 := row28_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    g27.advanced hg27_adv _ hpay28_eq
  rw [← hk28_def] at hk28; dsimp only at hk28
  have hkappa_ext : PTOP.Satisfier.ext (ordinarySample5 k28.squeezed) = wideEquiv.symm kappaW := by
    rw [hk28.2, e5OfWideExact_eq_ext_symm, Equiv.apply_symm_apply]; rfl
  have hopen_al : (openingPublic23 pvG MRep (restrictOpening21 (restrictMaterial5 m5)) (wideEquiv.symm kappaW)).alpha = alphaF := by
    funext k
    change MRep (q.sc.cursor.alpha.getD k.val PVSim.Semantic.zero) = alphaF k
    rw [semAl.chal_sem.2.2.2, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]
    exact (qm31Equiv_mrep_of_q4_eq rfl).symm
  have hopen_zx : (openingPublic23 pvG MRep (restrictOpening21 (restrictMaterial5 m5)) (wideEquiv.symm kappaW)).zx = zxF := by
    funext jj; fin_cases jj <;> rfl
  have hopen_zy : (openingPublic23 pvG MRep (restrictOpening21 (restrictMaterial5 m5)) (wideEquiv.symm kappaW)).zy = zyF := by
    funext jj; fin_cases jj <;> rfl
  have hwPV_val : ∀ j : Fin 1024,
      PTOP.Satisfier.ext (wPV j) = wideEquiv.symm (HonestOpeningFolds.weights rr kappaW j) := by
    have hw_def := arith5_weights_some c aw ae (restrictMaterial5 m5) (ordinarySample5 k28.squeezed) wPV hw_opt
    intro j
    rw [hw_def, Equiv.apply_symm_apply, hkappa_ext]
    refine (weights_eq_pvsim rr (restrictOpening21 (restrictMaterial5 m5)) kappaW ?_ j).symm
    intro rj i
    rw [hopen_al, hopen_zx, hopen_zy]
    have hrow := honestOpeningRows_eq_rawVector
      (List.ofFn (fun i : Fin 25 => ComposeW8.lowOf (PayloadW10.prefixQ (Pf 27) i)))
      (readChal (Pf 27) 25) (readChal (Pf 27) 26) alphaF zxF zyF halpha_rows
      (by simpa [zxF] using semAl.circ_eq.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.1)
      (by simpa [zxF] using semAl.circ_eq.2.2.2.1) (by simpa [zyF] using semAl.circ_eq.2.2.2.2.1) rj i
    apply wideEquiv.injective; rw [RingEquiv.apply_symm_apply]; exact hrow
  exact ⟨by rw [hk28_def]; exact hpay28_eq, hk28.1, hwPV_val⟩

theorem model_open_row_29
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (readyRaw : PVSim.Prelude.Ready)
    (semAl : ModelSemAligned c x w hwh pc H k8 st_k
      modelPub pub q readyRaw)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (qPV : Vector5 1024) (k28 : Block5) (wPV : Vector5 1024)
    (b29 : Block5) (q1PV w1PV : Vector5 256) :
    let A5 : Arith5 (Columns PTOP.Satisfier.F 10) :=
      liftArith521 (arithmetic523 modelPivot pvG MBase pvLayout MWords MTower MRep PTOP.Satisfier.ext
        (WR c).pre (WR c).index (WR c).variant Native.node aw ae)
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let mH := coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 2)
    let rr := rowsRuleOf (Pf 27)
    let gammaW := chalVal (chalAt [] H pub B 27)
    let kappaW := chalVal (chalAt [] H pub B 28)
    let a0W := chalVal (chalAt [] H pub B 29)
    k28.advanced = (chalAt [] H pub B 28).2 →
    (∀ j : Fin 1024, PTOP.Satisfier.ext (qPV j) = wideEquiv.symm (HonestOpeningClaims.batch mH gammaW j)) →
    (∀ j : Fin 1024, PTOP.Satisfier.ext (wPV j) = wideEquiv.symm (HonestOpeningFolds.weights rr kappaW j)) →
    b29 = blockAnswers5 H k28.advanced 29 (A5.encode (A5.round qPV wPV)).1 →
    q1PV = A5.fold (n := 256) qPV (ordinarySample5 b29.squeezed) false →
    w1PV = A5.fold (n := 256) wPV (ordinarySample5 b29.squeezed) true →
    b29.payload = SelectedFieldSequenceCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 29)).row29) ∧
    b29.advanced = (chalAt [] H pub B 29).2 ∧
    (∀ d256 : Fin 256, PTOP.Satisfier.ext (q1PV d256) = wideEquiv.symm (HonestOpeningFolds.q1 mH gammaW a0W d256)) ∧
    (∀ d256 : Fin 256, PTOP.Satisfier.ext (w1PV d256) = wideEquiv.symm (HonestOpeningFolds.w1 rr kappaW a0W d256)) := by
  intro A5 B Pf mH rr gammaW kappaW a0W hk28_adv hqPV_eq hwPV_val hb29_def hq1_def hw1_def
  have hPf_def : ∀ n, Pf n = prefixOf [] H pub B n := fun _ => rfl
  have hm_const29 : coeffsRuleOfR (g32C c x w hwh pc H k8) (g32Rand c pc H k8).gCol (g32DCol c pc H k8)
      (g32Reg x w hwh) (g32Sorted x w hwh) (g32PadQ c pc H k8) (Pf 29) = mH :=
    coeffsRuleOfR_eq_of_h1 _ _ _ _ _ _ _ _ (semAl.cols_eq.1 29 (by omega) (by omega))
  have hrr_const29 : rowsRuleOf (Pf 29) = rr := by
    rw [hPf_def 29]; exact rowsRuleOf_eq_of_chals H pub B 29 (by omega) (by omega)
  have hA5_enc : ∀ {n : Nat} (v : Vector5 n), A5.encode v = encodeE23 v := arith5_encode_eq c aw ae
  have hpay29_eq : (A5.encode (A5.round qPV wPV)).1 =
      SelectedFieldSequenceCodec.encodeWide ((g32OpenRule c x w hwh pc H k8 (Pf 29)).row29) := by
    rw [hA5_enc, g32OpenRule_row29, hm_const29, hrr_const29,
      hPf_def 29, readChal_prefix [] H pub B 29 27 (by omega), readChal_prefix [] H pub B 29 28 (by omega)]
    apply encodeE23_eq_encodeWide_seq
    intro k7
    rw [show A5.round qPV wPV k7 = PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.round (n := 256)
      (fun i => PTOP.Satisfier.ext (wPV i)) (fun i => PTOP.Satisfier.ext (qPV i)) k7) from
      arith5_round_1024 c aw ae qPV wPV k7,
      show (fun i => PTOP.Satisfier.ext (wPV i)) = fun i => wideEquiv.symm (HonestOpeningFolds.weights rr kappaW i) from funext hwPV_val,
      show (fun i => PTOP.Satisfier.ext (qPV i)) = fun i => wideEquiv.symm (HonestOpeningClaims.batch mH gammaW i) from funext hqPV_eq,
      ← first_eq_round]
  have hb29 := row29_step_eq_chalAt pub H
    (g32SemRule c x w hwh pc H k8)
    (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
    (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8)
    k28.advanced hk28_adv _ hpay29_eq
  rw [← hb29_def] at hb29; dsimp only at hb29
  have ha0_ext : PTOP.Satisfier.ext (ordinarySample5 b29.squeezed) = wideEquiv.symm a0W := by
    rw [hb29.2, e5OfWideExact_eq_ext_symm, Equiv.apply_symm_apply]; rfl
  refine ⟨by rw [hb29_def]; exact hpay29_eq, hb29.1, ?_, ?_⟩
  · intro d256
    rw [hq1_def, show (A5.fold qPV (ordinarySample5 b29.squeezed) false : Vector5 256) d256 =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.fold (n := 256)
        (PTOP.Satisfier.ext (ordinarySample5 b29.squeezed)) (fun i => PTOP.Satisfier.ext (qPV i)) d256) from
      arith5_fold_false_256 c aw ae qPV (ordinarySample5 b29.squeezed) d256,
      Equiv.apply_symm_apply, ha0_ext, show (fun i => PTOP.Satisfier.ext (qPV i)) =
      fun i => wideEquiv.symm (HonestOpeningClaims.batch mH gammaW i) from funext hqPV_eq]
    exact (primalFold_eq_fold a0W (HonestOpeningClaims.batch mH gammaW) d256).symm
  · intro d256
    rw [hw1_def, show (A5.fold wPV (ordinarySample5 b29.squeezed) true : Vector5 256) d256 =
      PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.dual (n := 256)
        (PTOP.Satisfier.ext (ordinarySample5 b29.squeezed)) (fun i => PTOP.Satisfier.ext (wPV i)) d256) from
      arith5_fold_true_256 c aw ae wPV (ordinarySample5 b29.squeezed) d256,
      Equiv.apply_symm_apply, ha0_ext, show (fun i => PTOP.Satisfier.ext (wPV i)) =
      fun i => wideEquiv.symm (HonestOpeningFolds.weights rr kappaW i) from funext hwPV_val]
    exact (dualFold_eq_dual a0W (HonestOpeningFolds.weights rr kappaW) d256).symm

end CpAlign
end
