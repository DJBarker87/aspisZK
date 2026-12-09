import PlatformWord
import CpAlignModelOpenB
import CpAlignZeroPadAccept

/-!
# CpAlign Stages 18–23 Model-to-Model Assembly (`CpAlignModelOpen`)

Pure model-to-model end-to-end assembly for **Stages 18–23** (opening rows `27..32`, challenges
`gamma`/`kappa`/`alpha0`/`alpha1`/`queries`/`rho`, zero-padded Tree-2 leaves & root `r2`,
22 queried openings, all-depth Merkle tree node readbacks, and zero-padded G32 acceptance
`Accepts D H ⟨pub, pf, p.wire⟩`).

Imports only `PlatformWord` and `CpAlignModelOpenA` (zero `CpTracePack` or `ProverAspis.verifier`
dependency).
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
open AspisRefine AspisRefine.CompleteV2 AspisRefine.CompleteV2Row8 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestStoredW5 AspisRefine.HonestSemanticReadW5 AspisRefine.HonestOpeningReadW5
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestRunW5 AspisRefine.HonestExistsW5 AspisRefine.HonestPackedOpenings
open AspisRefine.HonestSparseTree AspisRefine.HonestSparseRoot AspisRefine.HonestMerkleSlotW5
open AspisRefine.HonestMerkleWireW5 AspisRefine.HonestStoredOpening AspisRefine.HonestAuthenticationAssembly
open AspisRefine.HonestMergedWire AspisRefine.HonestStoredRoots
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestOpeningCausalW13 AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningCausalW15
open AspisRefine.NodeMerkleW14 AspisRefine.PayloadW10 AspisRefine.G37
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.ConsumerBridge
open PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick PTOP.EarlyRows
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.ComposeReadback47P PTOP.ComposeReadback49P
open PTOP.AspisPrivacyCertificate50P PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain Native.node NonVacuityW12.honestTrace honestReg
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot

/-- **Complete Stages 5–23 Pure Model-to-Model Alignment Bundle (`ModelOpenAligned`)**:
Produces the zero-padded G32 `Accepts D H ⟨pub, pf, p.wire⟩` together with EVERY logical stage
equality required by `CpAlignFrontOpenings.front_openings_eq_of_stage_eq` and
`CpAlignMerkleTrees.paddedTreeSlot_eq_slotBytesN`! -/
structure ModelOpenAligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22) : Prop where
  offPole :
    let B := g32B c x w hwh pc H k8
    HonestCopyHelper.OffPole
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 0)))
      (PayloadW10.unlift (chalVal (chalAt [] H pub B 1)))
      (AspisRefine.WideW1X.mapTrace AspisRefine.WideW1X.embedQ (g32T x w hwh))
  notRef31 :
    let B := g32B c x w hwh pc H k8
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1
  notEqCirc :
    let Pf := g32Pf c x w hwh pc H k8 pub
    ¬ RefusedEqualCirclePoints (Pf 27)
  accepts :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) notRef31)
    let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let pre := preC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2
    let sem := semC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
    let o := oC (g32SemRule c x w hwh pc H k8)
      (g32R0 c x w hwh pc H k8) (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8)
      (g32OpenRule c x w hwh pc H k8) (g32VRule c x w hwh pc H k8) H pub
    let rhoV := chalVal (chalAt (S0 pre) H pub B 32)
    let data := dataOf (S0 pre) H pub B o (g32SemRule c x w hwh pc H k8)
      ⟨S0 pre, sem⟩ q22
    let F := AspisAcceptance.natVec data.f
    let U := AspisAcceptance.uvecg LiteralOpeningView.eK data q22 (SelectedChallengeMap.rhoOf rhoV)
    let pairs := pairsOf pre H pub F U B
    let p := PackedW10.result q22 (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8 (Pf 2))
      (g32VRule c x w hwh pc H k8 (Pf 30)) (g32Rand c pc H k8).salts n0 n1 n2 pairs
    let pf := proofOf (storedOf pre H pub F U B) H pub (finalStep F U B)
    Accepts D H ⟨pub, pf, p.wire⟩
  roots_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    modelPub.roots.1 = g32R0 c x w hwh pc H k8 ∧
    modelPub.roots.2.1 = root1OfN AspisRR.RoundKS23.node H
      (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))) (g32Rand c pc H k8).salts ∧
    modelPub.roots.2.2 = root2OfN AspisRR.RoundKS23.node H
      (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))) (g32Rand c pc H k8).salts
  queries_eq :
    let B := g32B c x w hwh pc H k8
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) notRef31)
    modelPub.queries = List.ofFn (fun i : Fin 22 => (q22 i).val)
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
  open_records_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let oF := oOf Pf (g32OpenRule c x w hwh pc H k8)
    let r2 := root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30)))
      (g32Rand c pc H k8).salts
    recordPayload modelPub.records 27 = SelectedFieldSequenceCodec.encodeLow oF.row27 ∧
    recordPayload modelPub.records 28 = FoldedLeafCodec.encodeWide oF.row28 ∧
    recordPayload modelPub.records 29 = SelectedFieldSequenceCodec.encodeWide oF.row29 ∧
    recordPayload modelPub.records 30 = bytes r2 ++ SelectedFieldSequenceCodec.encodeWide oF.row30.2 ∧
    recordPayload modelPub.records 31 = SelectedFieldSequenceCodec.encodeWide oF.row31
  openings_eq :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) notRef31)
    let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    ∀ pos : Fin 22,
      let op := modelPub.openings[pos.val]'(by rw [hpub_ops_len]; exact pos.isLt)
      op.c1.leaf.payload = MixedLeafEncoding.encodeC1 (c1D (q22 pos).val) ∧
      op.c2.leaf.payload = MixedLeafEncoding.encodeC2 (c2D (q22 pos).val) ∧
      op.c1.leaf.salt = (g32Rand c pc H k8).salts 0 (q22 pos).val ∧
      op.c2.leaf.salt = (g32Rand c pc H k8).salts 1 (q22 pos).val ∧
      op.folded.leaf.payload = FoldedLeafCodec.encodeFolded (vD ((q22 pos).val / 4)) ∧
      op.folded.leaf.salt = (g32Rand c pc H k8).salts 2 ((q22 pos).val / 4)
  nodes_eq :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    let es := (body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    (∀ d < 18, ∀ pos < 2 ^ (18 - d),
      nodeData8 es .C1 d pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 0 i)) d pos)) ∧
    (∀ d < 18, ∀ pos < 2 ^ (18 - d),
      nodeData8 es .C2 d pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 1 i)) d pos)) ∧
    (∀ d < 18, ∀ pos < 2 ^ (18 - d),
      nodeData8 es .folded d pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 2 i)) d pos))

/-- **Main Stages 5–23 Pure Model-to-Model Alignment Theorem**:
From any published PVSim `Stage27` run `q` + `readyRaw` + `htrace` + `hterm`, proves ALL Stages
5–23 and zero-padded G32 `Accepts D H ⟨pub, pf, p.wire⟩`! -/
theorem model_open_aligned_of_stage27
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (pc : PC50) (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (hpub_eq : (attemptInput c pc).publicInput = pub)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some x)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22)
    (ns : Store) (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOfEmitted c pc H k8).1 (runOfEmitted c pc H k8).2 ns).outcome = .Accepted readyRaw)
    (hfin : finiteReady readyRaw = q.ready)
    (hgs : PVSim.Prelude.getSecrets (coinsOf50 pc k8) (c.effects.data k8.val).available =
      .ok (runOfEmitted c pc H k8).2)
    (hprior_lt27 : ∀ rec ∈ priorRecords (body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2, rec.row < 27)
    (hterm :
      let sw := chooseSourcePub x w hwh
      let checks := PublicW12.publicChecks_of_wallet_w12
        sw.sp x w hwh.1 sw.hpub sw.pc sw.hprov sw.hfeeCanon
      ∀ (pre : Fin 14 → QM31Exact) (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
        qm31Equiv.symm (honestTermFn sw.pubR sw.sp sw.hsem sw.pc checks pre claims pt) =
          CompileB.sourceTerminal c.payment c.compiled
            (fun p l => qm31Equiv.symm (claims p (uLane l)))
            (List.ofFn (fun j => qm31Equiv.symm (pt j)))
            (semChalOfPre pre)) :
    ModelOpenAligned c x w hwh pc H D k8 st_k
      modelPub pub q hpub_ops_len := by
  have semAl := model_sem_aligned_of_stage27 c x w hwh
    htrace hidx hvar pc H k8 st_k modelPub pub hpub_eq htag q ns readyRaw hmat hfin hterm
  have opSt := model_open_steps_aligned c x w hwh pc H k8 st_k
    modelPub pub hpub_eq q readyRaw hfin hgs hprior_lt27 semAl
  let B := g32B c x w hwh pc H k8
  let Pf := g32Pf c x w hwh pc H k8 pub
  let E : LiteralByteProtocol.Extractor := fun _ _ => none
  let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
    (baseC_31 _ _ _ _ _ _ _) opSt.notRef31)
  have hq22_spec : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q22 :=
    Classical.choose_spec (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) opSt.notRef31)
  obtain ⟨s32, hchal31⟩ := opSt.row31_chal
  have hq_eq : modelPub.queries = List.ofFn (fun i : Fin 22 => (q22 i).val) :=
    queries_of_row31_accepted D E H pub B modelPub.queries s32 hchal31 q22 hq22_spec
  have hacc := explicit_accept_ks23_zeroPad x w hwh pub htag hpubW
    H D (g32Rand c pc H k8) semAl.offPole opSt.notRef31
  -- All-depth node readbacks and 22 queried openings
  let s := attemptInput c pc
  let d := attemptData7 (backbone21 s).data k8.val st_k
  let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
  let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
  let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
  let es := (body27 H (attemptInput27 H s k8.val st_k) d).2.priorResult.priorCall.privateRun.events ++ q.op.tree
  obtain ⟨d3, htree_eq, hd3_pay, hd3_salt⟩ := opSt.folded_tree_eq
  have hc1_ev := c1_events47 H s k8.val st_k modelPub q
  have hc2_ev := c2_events49 H s k8.val st_k modelPub q
  have hf_ev := folded_events49 H s k8.val st_k modelPub q d3 (by rw [hpub_eq]; exact htree_eq)
  have hd1_pay : ∀ i < 2 ^ 18, (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready).payload i =
      MixedLeafEncoding.encodeC1 (c1D i) := fun i hi => by
    change q.ready.payload i = _; rw [← hfin]; exact semAl.c1_leaf_eq i hi
  have hd1_salt : ∀ i < 2 ^ 18, (PVSim.PreludeJoin.input (nonceId d.coins.1) q.ready).salt i =
      (g32Rand c pc H k8).salts 0 i := fun i hi => by
    have hs0 := semAl.hsalts 0 i hi
    simp only [Fin.val_zero, ↓reduceIte] at hs0
    rw [hs0]; change q.ready.c1Salt i = _; rw [← hfin]; exact PVSim.Causal.finiteSalts_lookup readyRaw.c1Salt (2 ^ 18) i hi
  have hd2_pay : ∀ i < 2 ^ 18,
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).payload i =
      MixedLeafEncoding.encodeC2 (c2D i) := fun i hi => semAl.c2_leaf_eq i hi
  have hd2_salt : ∀ i < 2 ^ 18,
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))).salt i =
      (g32Rand c pc H k8).salts 1 i := fun i hi => by
    have hs1 := semAl.hsalts 1 i hi
    simp only [Fin.val_one, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hs1
    rw [hs1]; change q.ready.c2Salt i = _; rw [← hfin]; exact PVSim.Causal.finiteSalts_lookup readyRaw.c2Salt (2 ^ 18) i hi
  dsimp only at hc1_ev hc2_ev hf_ev
  have hpre0 : (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 0 i)) =
      fun i => H (BinMerkle32Leaf.leafInput 0x71 (MixedLeafEncoding.encodeC1 (c1D i)) (bytes ((g32Rand c pc H k8).salts 0 i))) := rfl
  have hpre1 : (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 1 i)) =
      fun i => H (BinMerkle32Leaf.leafInput 0xf1 (MixedLeafEncoding.encodeC2 (c2D i)) (bytes ((g32Rand c pc H k8).salts 1 i))) := rfl
  have hpre2 : (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 2 i)) =
      fun i => H (BinMerkle32Leaf.leafInput 0x72 (FoldedLeafCodec.encodeFolded (vD i)) (bytes ((g32Rand c pc H k8).salts 2 i))) := rfl
  have hnodes1 : ∀ depth < 18, ∀ pos < 2 ^ (18 - depth),
      nodeData8 es .C1 depth pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 0 i)) depth pos) := by
    intro depth hdl pos hpos
    rw [hpre0]
    cases depth with
    | zero =>
      simp only [Nat.sub_zero] at hpos
      change (leafData8 es .C1 pos).map OpenedLeaf8.digest = _
      rw [hc1_ev.2.1 pos hpos, Option.map_some, hpub_eq]
      exact congrArg some
        (foldRow_c1_eq_layerN_open pub H _ c1D (g32Rand c pc H k8).salts hd1_pay hd1_salt 0 (by omega) pos hpos)
    | succ depth' =>
      rw [hc1_ev.2.2 depth' pos (by omega) hpos, hpub_eq]
      exact congrArg some
        (foldRow_c1_eq_layerN_open pub H _ c1D (g32Rand c pc H k8).salts hd1_pay hd1_salt
          (depth' + 1) (by omega) pos hpos)
  have hnodes2 : ∀ depth < 18, ∀ pos < 2 ^ (18 - depth),
      nodeData8 es .C2 depth pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 1 i)) depth pos) := by
    intro depth hdl pos hpos
    rw [hpre1]
    cases depth with
    | zero =>
      simp only [Nat.sub_zero] at hpos
      change (leafData8 es .C2 pos).map OpenedLeaf8.digest = _
      rw [hc2_ev.2.1 pos hpos, Option.map_some, hpub_eq]
      exact congrArg some
        (foldRow_c2_eq_layerN_open pub H _ c2D (g32Rand c pc H k8).salts hd2_pay hd2_salt 0 (by omega) pos hpos)
    | succ depth' =>
      rw [hc2_ev.2.2 depth' pos (by omega) hpos, hpub_eq]
      exact congrArg some
        (foldRow_c2_eq_layerN_open pub H _ c2D (g32Rand c pc H k8).salts hd2_pay hd2_salt
          (depth' + 1) (by omega) pos hpos)
  have hnodes3 : ∀ depth < 18, ∀ pos < 2 ^ (18 - depth),
      nodeData8 es .folded depth pos = some (layerN AspisRR.RoundKS23.node H
        (fun i => H (preimage c1D c2D vD (g32Rand c pc H k8).salts 2 i)) depth pos) := by
    intro depth hdl pos hpos
    rw [hpre2]
    cases depth with
    | zero =>
      simp only [Nat.sub_zero] at hpos
      change (leafData8 es .folded pos).map OpenedLeaf8.digest = _
      rw [hf_ev.2.1 pos hpos, Option.map_some, hpub_eq]
      exact congrArg some
        (foldRow_folded_eq_layerN_open pub H d3 vD (g32Rand c pc H k8).salts hd3_pay hd3_salt 0 (by omega) pos hpos)
    | succ depth' =>
      rw [hf_ev.2.2 depth' pos (by omega) hpos, hpub_eq]
      exact congrArg some
        (foldRow_folded_eq_layerN_open pub H d3 vD (g32Rand c pc H k8).salts hd3_pay hd3_salt
          (depth' + 1) (by omega) pos hpos)
  have hopen_all : ∀ pos : Fin 22,
      let op := modelPub.openings[pos.val]'(by rw [hpub_ops_len]; exact pos.isLt)
      op.c1.leaf.payload = MixedLeafEncoding.encodeC1 (c1D (q22 pos).val) ∧
      op.c2.leaf.payload = MixedLeafEncoding.encodeC2 (c2D (q22 pos).val) ∧
      op.c1.leaf.salt = (g32Rand c pc H k8).salts 0 (q22 pos).val ∧
      op.c2.leaf.salt = (g32Rand c pc H k8).salts 1 (q22 pos).val ∧
      op.folded.leaf.payload = FoldedLeafCodec.encodeFolded (vD ((q22 pos).val / 4)) ∧
      op.folded.leaf.salt = (g32Rand c pc H k8).salts 2 ((q22 pos).val / 4) := by
    intro pos
    have hmops : modelPub.openings = modelPub.queries.map (fun qIdx =>
        QueryOpening8.mk qIdx (openingData8 es .C1 qIdx) (openingData8 es .C2 qIdx)
          (openingData8 es .folded (qIdx / 4))) := by
      have h1 := congrArg PVSim.Causal.Publication.openings q.publication
      have h2 := congrArg PVSim.Causal.Publication.queries q.publication
      rw [h1, h2]; rfl
    have hidx_pos : modelPub.queries[pos.val]'(by rw [hq_eq, List.length_ofFn]; exact pos.isLt) = (q22 pos).val := by
      simp only [hq_eq, List.getElem_ofFn]
    have hop_pos : modelPub.openings[pos.val]'(by rw [hpub_ops_len]; exact pos.isLt) =
        QueryOpening8.mk (q22 pos).val (openingData8 es .C1 (q22 pos).val) (openingData8 es .C2 (q22 pos).val)
          (openingData8 es .folded ((q22 pos).val / 4)) := by
      have hget : (modelPub.openings[pos.val]?) =
          some (QueryOpening8.mk (q22 pos).val (openingData8 es .C1 (q22 pos).val) (openingData8 es .C2 (q22 pos).val)
            (openingData8 es .folded ((q22 pos).val / 4))) := by
        rw [hmops, List.getElem?_map, List.getElem?_eq_getElem (by rw [hq_eq, List.length_ofFn]; exact pos.isLt),
          hidx_pos, Option.map_some]
      rw [List.getElem?_eq_getElem (by rw [hpub_ops_len]; exact pos.isLt)] at hget
      exact Option.some.inj hget
    have hlt26 : (q22 pos).val < 2 ^ 18 := (q22 pos).isLt
    have hltdiv : (q22 pos).val / 4 < 2 ^ 18 := by omega
    rw [hop_pos]
    dsimp only [openingData8]
    rw [hc1_ev.2.1 (q22 pos).val hlt26, hc2_ev.2.1 (q22 pos).val hlt26,
      hf_ev.2.1 ((q22 pos).val / 4) hltdiv]
    simp only [Option.getD_some]
    exact ⟨hd1_pay _ hlt26, hd2_pay _ hlt26, hd1_salt _ hlt26, hd2_salt _ hlt26,
      hd3_pay _ hltdiv, hd3_salt _ hltdiv⟩
  exact ⟨semAl.offPole, opSt.notRef31, semAl.circ_eq.2.2.2.2.2.2, hacc,
    ⟨semAl.r0_eq, semAl.r1_eq, opSt.r2_eq⟩, hq_eq, semAl.sem_records_eq, opSt.open_records_eq,
    hopen_all, ⟨hnodes1, hnodes2, hnodes3⟩⟩

end CpAlign
end
