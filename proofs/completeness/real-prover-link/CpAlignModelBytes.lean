import PlatformWord
import CpAlignModelOpen
import CpAlignFrontOpenings
import CpAlignMerkleTrees
import CpAlignHeader
import CpAlignEmittedRun

/-!
# CpAlign Model-to-Model Byte-Slice Alignment (`CpAlignModelBytes`)

Chains `CpAlignModelOpen.ModelOpenAligned` (Stages 5–23) with `CpAlignFrontOpenings`,
`CpAlignMerkleTrees`, and `CpAlignHeader` to prove exact byte-for-byte equality on ALL
55,423 non-certificate bytes (`8..55,431`) between the emitted compact core proof
`compactProofVecOfPublication modelPub` (plus `paddedTreeSlot 0/1/2` over `nodeValOfEvents es`)
and the zero-padded G32 accepted wire `p.wire`:

1. **`p_eq_honestStoredRoots_zeroPad`**: exact structural identity between `PackedW10.result`
   and `HonestStoredRoots.result` with zero-padded Tree-2 `vD := foldedZeroPad (vRule (Pf 30))`.
2. **`front_openings_eq_of_modelOpenAligned`**: ALL 28,351 bytes (`8..28,359`) match
   `(((Vec.deref (compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8).map codecByte =
     (p.wire.drop 8).take 28351`.
3. **`merged_slots_eq_of_modelOpenAligned`**: ALL 27,072 bytes (`28,359..55,431`) match
   `(paddedTreeSlot 0 M0 (nodeValOfEvents es 0) ++ paddedTreeSlot 1 M1 (nodeValOfEvents es 1) ++
     paddedTreeSlot 2 M2 (nodeValOfEvents es 2)).map codecByte = (p.wire.drop 28359).take 27072`.
4. **`wire_header_len_parse_of_modelOpenAligned`**: `p.wire.length = 55815`,
   `p.wire.take 8 = AspisOneTx.summedMagic`, and `AspisOneTx.parseSummed p.wire = some p`.
5. **`not_leafDupColl_of_zeroPad`**: unconditionally proves `¬ AspisRefine.Collision.LeafDupColl H p q22`
   (no cryptographic collision assumption needed on an honest proof!).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortFrozenOrder
open AspisRefine AspisRefine.CompleteV2 AspisRefine.CompleteV2Row8 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFieldsW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestStoredW5 AspisRefine.HonestSemanticReadW5 AspisRefine.HonestOpeningReadW5
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestRunW5 AspisRefine.HonestExistsW5 AspisRefine.HonestPackedOpenings
open AspisRefine.HonestSparseTree AspisRefine.HonestSparseRoot AspisRefine.HonestMerkleSlotW5
open AspisRefine.HonestMerkleWireW5 AspisRefine.HonestStoredOpening AspisRefine.HonestAuthenticationAssembly
open AspisRefine.HonestMergedWire AspisRefine.HonestStoredRoots
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestOpeningCausalW13 AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningCausalW15
open AspisRefine.NodeMerkleW14 AspisRefine.G37
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.ComposeArithmetic27P PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  NonVacuityW12.honestTrace honestReg baseRuleCausal prefixOf

/-! ## 1. `sourceState` and `vQ` Helpers -/

private theorem sourceByte_eq_codecByte : PTOP.R2L.sourceByte = AspisRefine.codecByte := by
  funext b; apply Fin.ext
  have hb : b.val < 256 := b.hBounds
  simp [PTOP.R2L.sourceByte, AspisRefine.codecByte, Nat.mod_eq_of_lt hb]

theorem sourceState_map_codecByte (s : State) :
    (PTOP.R2L.sourceState s).val.map AspisRefine.codecByte = bytes s := by
  rw [← sourceByte_eq_codecByte]
  exact PTOP.R2L.sourceState_bytes s

private theorem vQ_foldedZeroPad_eq_folded_mb (q : Fin 22 → Fin 262144) (w : LiteralTranscript.VWord) :
    vQ q (foldedZeroPad w) = vQ q (HonestWordPacking.folded w) := by
  funext j
  unfold vQ
  have hlt : qv q j < 262144 := (q ⟨j % 22, Nat.mod_lt j (by decide)⟩).isLt
  exact foldedZeroPad_eq_folded_of_lt w (qv q j / 4) (by omega)

private theorem setFoldedRoot_rows_eq (o : SelectedOpeningData.Payloads) (r2 : State) :
    (HonestStoredRoots.setFoldedRoot o r2).row25 = o.row25 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row26 = o.row26 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row27 = o.row27 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row28 = o.row28 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row29 = o.row29 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row30.2 = o.row30.2 ∧
    (HonestStoredRoots.setFoldedRoot o r2).row31 = o.row31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Exact `PackedW10.result = HonestStoredRoots.result` Identity -/

/-- Exact structural equality between the zero-padded `PackedW10.result` wire of `ModelOpenAligned`
and `HonestStoredRoots.result` (used by `CpAlignFrontOpenings` and `CpAlignMerkleTrees`). -/
theorem p_eq_honestStoredRoots_zeroPad
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State)
    (k8 : Fin 8) (pub : AspisRR.Public)
    (q22 : Fin 22 → Fin 262144) (pairs : Fin 6 → HonestCertificate.Pair) :
    let Pf := g32Pf c x w hwh pc H k8 pub
    let c1D := HonestWordPacking.c1 (g32C1w c x w hwh pc H k8)
    let c2D := HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 (Pf 2))
    let vD := foldedZeroPad (g32VRule c x w hwh pc H k8 (Pf 30))
    let n0 := merkleN0 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n1 := merkleN1 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    let n2 := merkleN2 AspisRR.RoundKS23.node H c1D c2D vD (g32Rand c pc H k8).salts q22
    PackedW10.result q22 (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (g32C1w c x w hwh pc H k8) (g32C2Rule c x w hwh pc H k8 (Pf 2))
      (g32VRule c x w hwh pc H k8 (Pf 30)) (g32Rand c pc H k8).salts n0 n1 n2 pairs =
    HonestStoredRoots.result
      (g32R0 c x w hwh pc H k8)
      (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts)
      (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
      (semOf Pf (g32SemRaw c x w hwh pc H k8))
      (oOf Pf (g32OpenRaw c x w hwh pc H k8))
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 vD) (sQ q22 (g32Rand c pc H k8).salts)
      n0 n1 n2 pairs := by
  intro Pf c1D c2D vD n0 n1 n2
  rw [vQ_foldedZeroPad_eq_folded_mb q22 (g32VRule c x w hwh pc H k8 (Pf 30))]
  change HonestStoredOpening.result (g32R0 c x w hwh pc H k8)
      (semOf Pf (g32SemRule c x w hwh pc H k8))
      (oOf Pf (g32OpenRule c x w hwh pc H k8))
      (c1Q q22 c1D) (c2Q q22 c2D) (vQ q22 (HonestWordPacking.folded (g32VRule c x w hwh pc H k8 (Pf 30))))
      (sQ q22 (g32Rand c pc H k8).salts) n0 n1 n2 pairs = _
  have hsem_eq : semOf Pf (g32SemRule c x w hwh pc H k8) =
      HonestStoredRoots.setRoot (semOf Pf (g32SemRaw c x w hwh pc H k8))
        (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts) :=
    semOf_setRoot_causal Pf (g32SemRaw c x w hwh pc H k8)
      (fun P => root1OfN AspisRR.RoundKS23.node H (HonestWordPacking.c2 (g32C2Rule c x w hwh pc H k8 P))
        (g32Rand c pc H k8).salts)
  have hop_eq : oOf Pf (g32OpenRule c x w hwh pc H k8) =
      HonestStoredRoots.setFoldedRoot (oOf Pf (g32OpenRaw c x w hwh pc H k8))
        (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts) :=
    oOf_setFolded_causal Pf (g32OpenRaw c x w hwh pc H k8)
      (fun P => root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 P))
        (g32Rand c pc H k8).salts)
  rw [hsem_eq, hop_eq, result_setRoots_eq]

/-! ## 3. Complete `front_openings_eq` (`8..28,359`, 28,351 bytes) -/

/-- **All 28,351 front + openings bytes (`8..28,359`) match byte-for-byte** between
`compactProofVecOfPublication modelPub` and the zero-padded G32 wire `p.wire`. -/
theorem front_openings_eq_of_modelOpenAligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (k8 : Fin 8) (st_k : Store) (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (nodeVal : Nat → Nat × Nat → Array U8 32#usize)
    (hpub : HonestCompactPub modelPub nodeVal)
    (al : ModelOpenAligned c x w hwh pc H D k8 st_k
      modelPub pub q hpub.ops_len) :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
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
    (((alloc.vec.Vec.deref (compactProofVecOfPublication modelPub)).val.slice 0 28359).drop 8).map
      AspisRefine.codecByte = (p.wire.drop 8).take 28351 := by
  intro B Pf E q22 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p
  have hp_eq := p_eq_honestStoredRoots_zeroPad c x w hwh pc H k8 pub q22 pairs
  dsimp only at hp_eq
  dsimp only [p]
  rw [hp_eq]
  have ho_eq : oOf Pf (g32OpenRule c x w hwh pc H k8) =
      HonestStoredRoots.setFoldedRoot (oOf Pf (g32OpenRaw c x w hwh pc H k8))
        (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts) :=
    oOf_setFolded_causal Pf (g32OpenRaw c x w hwh pc H k8)
      (fun P => root2OfN AspisRR.RoundKS23.node H (foldedZeroPad (g32VRule c x w hwh pc H k8 P))
        (g32Rand c pc H k8).salts)
  have hsr := al.sem_records_eq
  have hor := al.open_records_eq
  dsimp only at hsr hor
  rw [ho_eq] at hsr hor
  have hrows := setFoldedRoot_rows_eq (oOf Pf (g32OpenRaw c x w hwh pc H k8))
    (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
  rw [hrows.1, hrows.2.1] at hsr
  rw [hrows.2.2.1, hrows.2.2.2.1, hrows.2.2.2.2.1, hrows.2.2.2.2.2.1, hrows.2.2.2.2.2.2] at hor
  exact front_openings_eq_of_stage_eq modelPub nodeVal hpub
    (g32R0 c x w hwh pc H k8)
    (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts)
    (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
    (semOf Pf (g32SemRaw c x w hwh pc H k8))
    (oOf Pf (g32OpenRaw c x w hwh pc H k8))
    c1D c2D vD (g32Rand c pc H k8).salts q22 n0 n1 n2 pairs
    al.roots_eq.1 al.roots_eq.2.1
    hsr.1 hsr.2.1 hsr.2.2.1 hsr.2.2.2.1 hsr.2.2.2.2.1 hsr.2.2.2.2.2
    hor.1 hor.2.1 hor.2.2.1 hor.2.2.2.1 hor.2.2.2.2
    al.openings_eq

/-! ## 4. Complete `merged_slots_eq` (`28,359..55,431`, 27,072 bytes) -/

/-- **All 27,072 merged-multiproof bytes (`28,359..55,431`) match byte-for-byte** between
`paddedTreeSlot 0/1/2` over `nodeValOfEvents es` and the zero-padded G32 wire `p.wire`. -/
theorem merged_slots_eq_of_modelOpenAligned
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w) (pc : PC50) (H : Bytes → State) (D : LiteralByteProtocol.Decoder)
    (k8 : Fin 8) (st_k : Store) (modelPub : PVSim.Causal.Publication) (pub : AspisRR.Public)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_ops_len : modelPub.openings.length = 22)
    (al : ModelOpenAligned c x w hwh pc H D k8 st_k
      modelPub pub q hpub_ops_len)
    (qVec : Array U32 22#usize)
    (hq_vec : qVec.val.map UScalar.val = modelPub.queries)
    (M0 M1 M2 : List Nat)
    (hM0_pw : M0.Pairwise (· < ·)) (hM1_pw : M1.Pairwise (· < ·)) (hM2_pw : M2.Pairwise (· < ·))
    (hM0_mem : ∀ y, y ∈ M0 ↔ ∃ u ∈ qVec.val, y = u.val)
    (hM1_mem : ∀ y, y ∈ M1 ↔ ∃ u ∈ qVec.val, y = u.val)
    (hM2_mem : ∀ y, y ∈ M2 ↔ ∃ u ∈ qVec.val, y = u.val / 4) :
    let B := g32B c x w hwh pc H k8
    let Pf := g32Pf c x w hwh pc H k8 pub
    let E : LiteralByteProtocol.Extractor := fun _ _ => none
    let q22 := Classical.choose (queries_ok D E [] H pub B 40 (by omega) _
      (baseC_31 _ _ _ _ _ _ _) al.notRef31)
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
    let es := (body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
      (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
      q.op.tree
    (paddedTreeSlot 0 M0 (nodeValOfEvents es 0) ++
     paddedTreeSlot 1 M1 (nodeValOfEvents es 1) ++
     paddedTreeSlot 2 M2 (nodeValOfEvents es 2)).map AspisRefine.codecByte =
      (p.wire.drop 28359).take 27072 := by
  intro B Pf E q22 c1D c2D vD n0 n1 n2 pre sem o rhoV data F U pairs p es
  have hp_eq := p_eq_honestStoredRoots_zeroPad c x w hwh pc H k8 pub q22 pairs
  dsimp only at hp_eq
  dsimp only [p]
  rw [hp_eq]
  rw [stored_drop_28359_take_27072_eq_slots H
    (g32R0 c x w hwh pc H k8)
    (root1OfN AspisRR.RoundKS23.node H c2D (g32Rand c pc H k8).salts)
    (root2OfN AspisRR.RoundKS23.node H vD (g32Rand c pc H k8).salts)
    (semOf Pf (g32SemRaw c x w hwh pc H k8))
    (oOf Pf (g32OpenRaw c x w hwh pc H k8))
    c1D c2D vD (g32Rand c pc H k8).salts q22 pairs]
  have hmem_qvec : ∀ y, (∃ u ∈ qVec.val, y = u.val) ↔ ∃ i : Fin 22, y = (q22 i).val := by
    intro y
    have hq_map : qVec.val.map UScalar.val = List.ofFn (fun i : Fin 22 => (q22 i).val) :=
      hq_vec.trans al.queries_eq
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : u.val ∈ List.ofFn (fun i : Fin 22 => (q22 i).val) := by
        rw [← hq_map]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      have hmem : (q22 i).val ∈ qVec.val.map UScalar.val := by
        rw [hq_map, List.mem_ofFn]; exact ⟨i, rfl⟩
      obtain ⟨u, hu, huv⟩ := List.mem_map.mp hmem
      exact ⟨u, hu, huv.symm⟩
  have hM0_eq : M0 = kept q22 0 :=
    kept_eq_of_mem_iff q22 0 M0 hM0_pw (fun y => by rw [hM0_mem y, hmem_qvec y]; rfl)
  have hM1_eq : M1 = kept q22 1 :=
    kept_eq_of_mem_iff q22 1 M1 hM1_pw (fun y => by rw [hM1_mem y, hmem_qvec y]; rfl)
  have hM2_eq : M2 = kept q22 2 :=
    kept_eq_of_mem_iff q22 2 M2 hM2_pw (fun y => by
      rw [hM2_mem y]
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨i, hi⟩ := (hmem_qvec u.val).mp ⟨u, hu, rfl⟩
        exact ⟨i, by rw [hi]; rfl⟩
      · rintro ⟨i, hi⟩
        obtain ⟨u, hu, huv⟩ := (hmem_qvec (q22 i).val).mpr ⟨i, rfl⟩
        exact ⟨u, hu, by rw [hi, ← huv]; rfl⟩)
  have hnodes := al.nodes_eq
  dsimp only at hnodes
  refine merged_slots_eq_of_nodeVal_eq H c1D c2D vD (g32Rand c pc H k8).salts q22
    M0 M1 M2 hM0_eq hM1_eq hM2_eq (nodeValOfEvents es) ?_ ?_ ?_
  · intro d hd pos hpos
    change (PTOP.R2L.sourceState ((nodeData8 es PVSim.Round23.Provenance.Tree.C1 d pos).getD zero)).val.map
      AspisRefine.codecByte = _
    dsimp only [es]
    rw [hnodes.1 d hd pos hpos, Option.getD_some]
    exact sourceState_map_codecByte _
  · intro d hd pos hpos
    change (PTOP.R2L.sourceState ((nodeData8 es PVSim.Round23.Provenance.Tree.C2 d pos).getD zero)).val.map
      AspisRefine.codecByte = _
    dsimp only [es]
    rw [hnodes.2.1 d hd pos hpos, Option.getD_some]
    exact sourceState_map_codecByte _
  · intro d hd pos hpos
    change (PTOP.R2L.sourceState ((nodeData8 es PVSim.Round23.Provenance.Tree.folded d pos).getD zero)).val.map
      AspisRefine.codecByte = _
    dsimp only [es]
    rw [hnodes.2.2 d hd pos hpos, Option.getD_some]
    exact sourceState_map_codecByte _

/-! ## 5. Unconditional `¬ LeafDupColl` on Honest Zero-Padded Proofs -/

/-- On any honest `HonestStoredRoots.result` proof built with `(c1Q q c1D, c2Q q c2D, vQ q vD, sQ q salts)`,
two query slots targeting the same tree leaf index carry the exact same leaf preimage, so
`AspisRefine.Collision.LeafDupColl H p q` is unconditionally impossible (ZERO collision assumption). -/
theorem not_leafDupColl_honestStoredRoots
    (H : Bytes → State) (r0 r1 r2 : State)
    (sem : SemanticPrefixCodec.Full) (o : SelectedOpeningData.Payloads)
    (c1D : Nat → MixedLeafEncoding.C1) (c2D : Nat → MixedLeafEncoding.C2)
    (vD : Nat → FoldedLeafCodec.Folded) (salts : Nat → Nat → State)
    (q : Fin 22 → Fin 262144)
    (n0 n1 : Fin (32 * 296) → Fin 256) (n2 : Fin (32 * 254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) :
    ¬ AspisRefine.Collision.LeafDupColl H
      (HonestStoredRoots.result r0 r1 r2 sem o
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2 pairs) q := by
  rintro ⟨kind, i, j, hidx, hne, _⟩
  apply hne
  let sem' := HonestStoredRoots.setRoot sem r1
  let o' := HonestStoredRoots.setFoldedRoot o r2
  let front := HonestStoredProof.front r0 r2 sem' o'.row25 o'.row26
    o'.row27 (HonestStoredOpening.inactive o') (HonestStoredOpening.polynomials o')
  have hfront_len : front.length = 10055 := HonestStoredProof.front_length ..
  let extra := List.ofFn n0 ++ List.ofFn n1 ++ List.ofFn n2 ++ HonestCertificate.certificate pairs
  have hwire : (HonestStoredRoots.result r0 r1 r2 sem o
      (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2 pairs).wire =
      front ++ HonestPackedOpenings.region (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) ++ extra := by
    simp only [HonestStoredRoots.result, HonestStoredOpening.result, HonestStoredRun.parsed,
      HonestStoredRun.stored, HonestStoredRun.preCertificate, front, o', sem',
      HonestStoredRoots.setFoldedRoot, extra, List.append_assoc]
  have hleaf_at : ∀ pos : Fin 22,
      leaf (HonestStoredRoots.result r0 r1 r2 sem o
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2 pairs) kind.val pos.val =
      preimage c1D c2D vD salts kind.val (index q kind.val pos.val) := by
    intro pos
    have hw := HonestAuthenticationAssembly.leaf_wire
      (HonestStoredRoots.result r0 r1 r2 sem o
        (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) n0 n1 n2 pairs)
      ⟨front ++ HonestPackedOpenings.region (c1Q q c1D) (c2Q q c2D) (vQ q vD) (sQ q salts) ++ extra, []⟩
      kind.val pos.val hwire
    rw [hw, HonestPackedOpenings.leaf_read _ _ _ _ front extra hfront_len [] pos kind]
    have hidx_m := HonestMergedOrder.index_read kind.val pos.val pos.isLt
    rw [hidx_m]
    have h4 : (4 * pos.val) / 4 = pos.val := Nat.mul_div_cancel_left pos.val (by decide)
    have h02 : (0 : Nat) ≠ 2 := by decide
    have h12 : (1 : Nat) ≠ 2 := by decide
    fin_cases kind
    · simp only [preimage, index, c1Q, sQ, qv, h02, h4, Nat.mod_eq_of_lt pos.isLt, ↓reduceIte]
    · simp only [preimage, index, c2Q, sQ, qv, h12, h4, Nat.mod_eq_of_lt pos.isLt,
        show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    · simp only [preimage, index, vQ, sQ, qv, Nat.mod_eq_of_lt pos.isLt,
        show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [hleaf_at i, hleaf_at j, hidx]

end CpAlign
end
