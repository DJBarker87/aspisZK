import AspisHonestConcreteAttemptW17

/-! W17, part 5a (2 December 2026):
Causal reply agreement of `wAttempt` with the W14/W15 run (`explicit_accept_ks23`),
discharging `hAcc` (`wAttempt_accepts`) with NO acceptance hypothesis (Goal 2),
and exact per-attempt refusal characterization (`attemptRefusedW17_iff`, Goal 4). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestConcreteCompleteW17
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase AspisWideTower
open AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisRefine.Semantic AspisR1
open FS FS2 FS2.Duplex
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortStoredDecisionDraftC4 AspisR1.OraclePortStoredExperimentC4
open AspisAcceptance (EW KQ natVec uvecg)
open PVSim.Round23.Provenance
open AspisRR.Repaired
open HonestTranscriptW5 HonestFieldsW5 HonestFinalRowsW5 HonestSemanticReadW5
open HonestOpeningReadW5 HonestStoredW5 HonestRunW5 HonestExistsW5 HonestFrontW5
open HonestMerkleWireW5 HonestFrontCausalW13
open AspisRefine.IdentifyW6 AspisRefine.ComposeW8 AspisRefine.NonVacuityW12
open AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.OpeningW10 AspisRefine.OpeningRustW12
open AspisRefine.HonestOpeningCausalW13
open AspisRefine.NodeMerkleW14
open AspisRefine.PublicWitnessW14
open AspisRefine.HonestOpeningCausalW14
open AspisRefine.HonestOpeningCausalW15
open AspisRefine.CompleteV2
open AspisRefine.HonestProviderW15
open AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestExplicitAcceptW17
open AspisRefine.HonestConcreteAttemptW17
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings
attribute [local instance] Classical.propDecidable

/-! ### 1. Exact framing, erased-event lookup, and oracle-congruence helpers -/

theorem semRow_frame_bytes (i : Fin 25) (rp : SemanticRecordCodec.RowPayload i) :
    (HonestSemanticReader.rowBytes i rp).val =
      [SemanticRecordCodec.payloadTag rp] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes (SemanticRecordCodec.payloadBytes rp).length ++
        SemanticRecordCodec.payloadBytes rp := rfl

theorem circleRow_frame_bytes (row : Fin 2) (pl : CircleRecordCodec.Payload row) :
    (CircleRecordCodec.message pl).val =
      [CircleRecordCodec.tag row] ++
        AspisR1.RawTranscriptFrameBytes.lengthBytes (SelectedFieldSequenceCodec.encodeLow pl).length ++
        SelectedFieldSequenceCodec.encodeLow pl := rfl

theorem openRow_frame_bytes (row : OpeningRecordCodec.Row) (pl : OpeningRecordCodec.Payload row) :
    (OpeningRecordCodec.message pl).val =
      AspisR1.RawTranscriptFrameBytes.lengthBytes (OpeningRecordCodec.encodePayload row pl).length ++
        OpeningRecordCodec.encodePayload row pl := rfl

theorem claimsRow_frame_bytes (a b : EW) :
    (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload a b) (AspisR33.claimsPayload_length a b)).val =
      AspisR1.RawTranscriptFrameBytes.lengthBytes (AspisR33.claimsPayload a b).length ++
        AspisR33.claimsPayload a b := by
  simp [AspisRows40.Protocol.finalMessage, AspisR33.claimsPayload_length]
  rfl

theorem derived33_eq_claimsMessage (stored : Bytes) (P : LiteralTranscript.Prefix) :
    AspisR33.derived33 stored P =
      AspisR33.claimsMessage ((AspisR33.read33 stored P).getD (0, 0)).1
        ((AspisR33.read33 stored P).getD (0, 0)).2 := by
  unfold AspisR33.derived33
  cases AspisR33.read33 stored P <;> rfl

theorem findStartRoot_append_none (xs ys : List PVSim.Round23.Event)
    (hx : findStartRoot xs = none) :
    findStartRoot (xs ++ ys) = findStartRoot ys := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
      cases e with
      | «prefix» _ _ _ | save _ | opening _ => exact ih hx
      | query f _ _ _ _ =>
          cases f with
          | start _ => cases hx
          | leaf _ _ _ | node _ _ | openingStart _ _ | semantic _ _ _ _ | opening _ _ _ | challenge _ | advance _ =>
              exact ih hx

theorem findStartRoot_append_some (xs ys : List PVSim.Round23.Event) {r0 : State}
    (hx : findStartRoot xs = some r0) :
    findStartRoot (xs ++ ys) = some r0 := by
  induction xs with
  | nil => cases hx
  | cons e t ih =>
      cases e with
      | «prefix» _ _ _ | save _ | opening _ => exact ih hx
      | query f _ _ _ _ =>
          cases f with
          | start r => simpa [findStartRoot] using hx
          | leaf _ _ _ | node _ _ | openingStart _ _ | semantic _ _ _ _ | opening _ _ _ | challenge _ | advance _ =>
              exact ih hx

theorem commitTreeProg_no_start (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i, findStartRoot
      ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase) = none
  | 0, i => rfl
  | n + 1, i => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase]
      rw [findStartRoot_append_none _ _ (by
        rw [findStartRoot_append_none _ _ (commitTreeProg_no_start node pub H iid tree tag payloadFn saltFn n (2 * i))]
        exact commitTreeProg_no_start node pub H iid tree tag payloadFn saltFn n (2 * i + 1))]
      rfl

theorem findRowBytes_append_some (row : Nat) (xs ys : List PVSim.Round23.Event) {b : Bytes}
    (hx : findRowBytes row xs = some b) :
    findRowBytes row (xs ++ ys) = some b := by
  induction xs with
  | nil => cases hx
  | cons e t ih =>
      cases e with
      | «prefix» _ _ _ | save _ | opening _ => exact ih hx
      | query f _ _ _ _ =>
          cases f with
          | semantic _ r _ _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx ⊢; exact hx
              · simp [hr] at hx ⊢; exact ih hx
          | opening _ r _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx ⊢; exact hx
              · simp [hr] at hx ⊢; exact ih hx
          | leaf _ _ _ | node _ _ | openingStart _ _ | start _ | challenge _ | advance _ =>
              exact ih hx

theorem findRowBytes_append_none' (row : Nat) (xs ys : List PVSim.Round23.Event)
    (hx : findRowBytes row xs = none) :
    findRowBytes row (xs ++ ys) = findRowBytes row ys := by
  induction xs with
  | nil => rfl
  | cons e t ih =>
      cases e with
      | «prefix» _ _ _ | save _ | opening _ => exact ih hx
      | query f _ _ _ _ =>
          cases f with
          | semantic _ r _ _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx
              · simp [hr] at hx ⊢; exact ih hx
          | opening _ r _ =>
              simp only [List.cons_append, findRowBytes] at hx ⊢
              by_cases hr : r = row
              · simp [hr] at hx
              · simp [hr] at hx ⊢; exact ih hx
          | leaf _ _ _ | node _ _ | openingStart _ _ | start _ | challenge _ | advance _ =>
              exact ih hx

theorem commitTreeProg_no_row (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) (row : Nat) :
    ∀ n i, findRowBytes row
      ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase) = none
  | 0, i => rfl
  | n + 1, i => by
      simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, SEvent.erase]
      rw [findRowBytes_append_none' _ _ _ (by
        rw [findRowBytes_append_none' _ _ _ (commitTreeProg_no_row node pub H iid tree tag payloadFn saltFn row n (2 * i))]
        exact commitTreeProg_no_row node pub H iid tree tag payloadFn saltFn row n (2 * i + 1))]
      rfl

theorem queryChainProg_no_row (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (row : Nat) :
    ∀ n s bs xs, findRowBytes row ((eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap SEvent.erase) = none
  | 0, _, _, _ => rfl
  | n + 1, s, bs, xs => by
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, findRowBytes]
      exact queryChainProg_no_row node pub H row n _ _ _

theorem semRowsProg_findLeaf_none (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State)
    (tag : Fin 256) (pos : Nat) :
    ∀ start count P,
      findLeaf tag pos ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap SEvent.erase) = none
  | _, 0, _ => rfl
  | start, count + 1, P => by
      unfold semRowsProg
      by_cases h : start < 25
      · rw [dite_eq_left h]
        simp only [eval_bind, eval, List.flatMap_append]
        rw [findLeaf_append_right _ _ _ _ rfl]
        exact semRowsProg_findLeaf_none pub r0 c1w c2w semRule H tag pos (start + 1) count _
      · rw [dite_eq_right h]; rfl

theorem queryChainProg_findLeaf_none (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (tag : Fin 256) (pos : Nat) :
    ∀ n s bs xs, findLeaf tag pos ((eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap SEvent.erase) = none
  | 0, _, _, _ => rfl
  | n + 1, s, bs, xs => by
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, findLeaf]
      exact queryChainProg_findLeaf_none node pub H tag pos n _ _ _

theorem semRowsProg_findRow_other (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State)
    (row : Nat) :
    ∀ start count P, (row < start ∨ start + count ≤ row) →
      findRowBytes row ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap SEvent.erase) = none
  | _, 0, _, _ => rfl
  | start, count + 1, P, hout => by
      unfold semRowsProg
      by_cases h : start < 25
      · rw [dite_eq_left h]
        simp only [eval_bind, eval, List.flatMap_append]
        have hne : start ≠ row := by omega
        have h1 : findRowBytes row ((eval H (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) start
            (SemanticRecordCodec.payloadTag (semRule P ⟨start, h⟩))
            (SemanticRecordCodec.payloadBytes (semRule P ⟨start, h⟩)))).2.2.flatMap SEvent.erase) = none := by
          simp [plainSemRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes, hne]
        rw [findRowBytes_append_none' _ _ _ h1]
        exact semRowsProg_findRow_other pub r0 c1w c2w semRule H row (start + 1) count _ (by omega)
      · rw [dite_eq_right h]; rfl

theorem semRowsProg_prefix_eq (pub : AspisRR.Public) (H : Bytes → State)
    (r0 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (B : Step)
    (hB : ∀ i (hi : i < 25), 2 ≤ i →
      B i (prefixOf [] H pub B i) = HonestSemanticReader.message ⟨i, hi⟩ (semRule (prefixOf [] H pub B i) ⟨i, hi⟩) r0 c1w c2w) :
    ∀ start count, 2 ≤ start → start + count ≤ 25 →
      (eval H (semRowsProg pub r0 c1w c2w semRule start count (prefixOf [] H pub B start))).2.1 =
        prefixOf [] H pub B (start + count)
  | start, 0, _, _ => by simp [semRowsProg, eval]
  | start, count + 1, h2, hhi => by
      unfold semRowsProg
      have hst : start < 25 := by omega
      rw [dite_eq_left hst]
      simp only [eval_bind, eval]
      have hmsg : rowMsg [] B start (prefixOf [] H pub B start) =
          HonestSemanticReader.message ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩) r0 c1w c2w := by
        simp only [rowMsg, ite_eq_right (show start ≠ 33 by omega)]
        exact hB start hst h2
      have herase : LiteralTranscript.erase (rowMsg [] B start (prefixOf [] H pub B start)) =
          .payload (HonestSemanticReader.rowBytes ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩)) := by
        rw [hmsg]
        unfold HonestSemanticReader.message
        rw [ite_eq_right (show start ≠ 0 by omega)]
        by_cases h2' : start = 2 <;> simp [h2', LiteralTranscript.erase]
      have hrep := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B start)
        (prefix_statement [] H pub B start) start (by omega) (by omega) (by omega) (by omega)
        (rowMsg [] B start (prefixOf [] H pub B start)) _ herase _ _ (semRow_frame_bytes ⟨start, hst⟩ _)
      rw [hrep]
      have hnext : (prefixOf [] H pub B start).ext
          (HonestSemanticReader.message ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩) r0 c1w c2w)
          (eval H (LiteralByteSampler.samp start (prefixOf [] H pub B start)
            (rowMsg [] B start (prefixOf [] H pub B start))).toProgram).2 =
          prefixOf [] H pub B (start + 1) := by
        rw [← hmsg]; rfl
      rw [hnext]
      have ih := semRowsProg_prefix_eq pub H r0 c1w c2w semRule B hB (start + 1) count (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 count] using ih

theorem semRowsProg_findRow_hit (pub : AspisRR.Public) (H : Bytes → State)
    (r0 : State) (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (B : Step)
    (hB : ∀ i (hi : i < 25), 2 ≤ i →
      B i (prefixOf [] H pub B i) = HonestSemanticReader.message ⟨i, hi⟩ (semRule (prefixOf [] H pub B i) ⟨i, hi⟩) r0 c1w c2w) :
    ∀ start count row (hrow : row < 25), 2 ≤ start → start ≤ row → row < start + count → start + count ≤ 25 →
      findRowBytes row ((eval H (semRowsProg pub r0 c1w c2w semRule start count (prefixOf [] H pub B start))).2.2.flatMap SEvent.erase) =
        some (SemanticRecordCodec.encode (semRule (prefixOf [] H pub B row) ⟨row, hrow⟩))
  | _, 0, _, _, _, _, hlt, _ => by omega
  | start, count + 1, row, hrow, h2, hlo, hlt, hhi => by
      unfold semRowsProg
      have hst : start < 25 := by omega
      rw [dite_eq_left hst]
      simp only [eval_bind, eval, List.flatMap_append]
      by_cases heq : start = row
      · subst heq
        apply findRowBytes_append_some
        simp [plainSemRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes]
        rfl
      · have h1 : findRowBytes row ((eval H (plainSemRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix (prefixOf [] H pub B start))) start
            (SemanticRecordCodec.payloadTag (semRule (prefixOf [] H pub B start) ⟨start, hst⟩))
            (SemanticRecordCodec.payloadBytes (semRule (prefixOf [] H pub B start) ⟨start, hst⟩)))).2.2.flatMap SEvent.erase) = none := by
          simp [plainSemRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes, heq]
        rw [findRowBytes_append_none' _ _ _ h1]
        have hmsg : rowMsg [] B start (prefixOf [] H pub B start) =
            HonestSemanticReader.message ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩) r0 c1w c2w := by
          simp only [rowMsg, ite_eq_right (show start ≠ 33 by omega)]
          exact hB start hst h2
        have herase : LiteralTranscript.erase (rowMsg [] B start (prefixOf [] H pub B start)) =
            .payload (HonestSemanticReader.rowBytes ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩)) := by
          rw [hmsg]
          unfold HonestSemanticReader.message
          rw [ite_eq_right (show start ≠ 0 by omega)]
          by_cases h2' : start = 2 <;> simp [h2', LiteralTranscript.erase]
        have hrep := plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B start)
          (prefix_statement [] H pub B start) start (by omega) (by omega) (by omega) (by omega)
          (rowMsg [] B start (prefixOf [] H pub B start)) _ herase _ _ (semRow_frame_bytes ⟨start, hst⟩ _)
        rw [hrep]
        have hnext : (prefixOf [] H pub B start).ext
            (HonestSemanticReader.message ⟨start, hst⟩ (semRule (prefixOf [] H pub B start) ⟨start, hst⟩) r0 c1w c2w)
            (eval H (LiteralByteSampler.samp start (prefixOf [] H pub B start)
              (rowMsg [] B start (prefixOf [] H pub B start))).toProgram).2 =
            prefixOf [] H pub B (start + 1) := by
          rw [← hmsg]; rfl
        rw [hnext]
        exact semRowsProg_findRow_hit pub H r0 c1w c2w semRule B hB (start + 1) count row hrow
          (by omega) (by omega) (by omega) (by omega)

theorem finalRowsProg_findRow_hit (pub : AspisRR.Public) (H : Bytes → State)
    (stored : Bytes) (F : ℕ → EW) (U : KQ → ℕ → EW) (B : Step) :
    ∀ start count row, 34 ≤ start → start ≤ row → row < start + count → start + count ≤ 40 →
      findRowBytes row ((eval H (finalRowsProg pub F U start count
        (prefixOf stored H pub (finalStep F U B) start))).2.2.flatMap SEvent.erase) =
        some (AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++
          AspisR33.claimsPayload
            (finalPair F U (prefixOf stored H pub (finalStep F U B) row) (row - 34)).1
            (finalPair F U (prefixOf stored H pub (finalStep F U B) row) (row - 34)).2)
  | _, 0, _, _, _, hlt, _ => by omega
  | start, count + 1, row, h34, hlo, hlt, hhi => by
      simp only [finalRowsProg, eval_bind, eval, List.flatMap_append]
      let P := prefixOf stored H pub (finalStep F U B) start
      let pair := finalPair F U P (start - 34)
      by_cases heq : start = row
      · subst heq
        apply findRowBytes_append_some
        simp [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes,
          AspisR33.claimsPayload_length]
      · have h1 : findRowBytes row ((eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P)) start
            (AspisR33.claimsPayload pair.1 pair.2))).2.2.flatMap SEvent.erase) = none := by
          simp [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, SEvent.erase, findRowBytes, heq]
        rw [findRowBytes_append_none' _ _ _ h1]
        have hmsg : rowMsg stored (finalStep F U B) start P = AspisR33.claimsMessage pair.1 pair.2 := by
          simp only [rowMsg, ite_eq_right (show start ≠ 33 by omega), finalStep,
            ite_eq_left (show 34 ≤ start ∧ start < 40 by omega)]
          rfl
        have hrep := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H P
          start (by omega) (by omega) (by omega) (by omega)
          (AspisR33.claimsMessage pair.1 pair.2)
          (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload pair.1 pair.2)
            (AspisR33.claimsPayload_length pair.1 pair.2))
          rfl (AspisR33.claimsPayload pair.1 pair.2) (claimsRow_frame_bytes pair.1 pair.2)
        rw [hrep]
        have hnext : P.ext (AspisR33.claimsMessage pair.1 pair.2)
            (eval H (LiteralByteSampler.samp start P (AspisR33.claimsMessage pair.1 pair.2)).toProgram).2 =
            prefixOf stored H pub (finalStep F U B) (start + 1) := by
          simp only [prefixOf, P, hmsg]
        rw [hnext]
        exact finalRowsProg_findRow_hit pub H stored F U B (start + 1) count row
          (by omega) (by omega) (by omega) (by omega)

/-! ### 2. Tree-read membership & `H_ev` agreement on Merkle trees and transcript rows -/

theorem commitTreeProg_layerN_mem (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ n i l j, l ≤ n → i * 2 ^ (n - l) ≤ j → j < (i + 1) * 2 ^ (n - l) →
      let evs := ((eval H (commitTreeProg node pub iid tree tag payloadFn saltFn n i)).2.2.flatMap SEvent.erase)
      let reads := evs.flatMap (eventReadsNode node pub)
      match l with
      | 0 => (BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)),
              H (BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)))) ∈ reads
      | l' + 1 =>
          let lf := fun idx => H (BinMerkle32Leaf.leafInput tag (payloadFn idx) (bytes (saltFn idx)))
          (node ![layerN node H lf l' (2 * j), layerN node H lf l' (2 * j + 1)],
           H (node ![layerN node H lf l' (2 * j), layerN node H lf l' (2 * j + 1)])) ∈ reads
  | 0, i, 0, j, _, hlo, hhi => by
      have hj : j = i := by simp at hlo hhi; omega
      subst hj
      simp [commitTreeProg, eval, SEvent.erase, eventReadsNode, frameAddressNode,
        AspisRR.Repaired.frameAddress, AspisRR.Fixed.saltedLeafAddress]
  | 0, _, _ + 1, _, hle, _, _ => by omega
  | n + 1, i, l, j, hle, hlo, hhi => by
      by_cases heq : l = n + 1
      · subst heq
        have hj : j = i := by simp at hlo hhi; omega
        subst hj
        simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, SEvent.erase, eventReadsNode, frameAddressNode,
          List.mem_append, List.mem_cons]
        right; left
        rw [commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * j),
          commitTreeProg_root_eq node pub H iid tree tag payloadFn saltFn n (2 * j + 1)]
      · have hln : l ≤ n := by omega
        have hpow : 2 ^ (n + 1 - l) = 2 * 2 ^ (n - l) := by
          rw [show n + 1 - l = (n - l) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hlo hhi
        simp only [commitTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, SEvent.erase, eventReadsNode]
        by_cases hmid : j < (2 * i + 1) * 2 ^ (n - l)
        · have ih := commitTreeProg_layerN_mem node pub H iid tree tag payloadFn saltFn n (2 * i) l j hln
            (by linarith) hmid
          cases l with
          | zero => exact List.mem_append_left _ (List.mem_append_left _ ih)
          | succ l' => exact List.mem_append_left _ (List.mem_append_left _ ih)
        · have ih := commitTreeProg_layerN_mem node pub H iid tree tag payloadFn saltFn n (2 * i + 1) l j hln
            (by omega) (by linarith)
          cases l with
          | zero => exact List.mem_append_left _ (List.mem_append_right _ ih)
          | succ l' => exact List.mem_append_left _ (List.mem_append_right _ ih)

theorem layerN_eq_of_commitTree_reads (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H H_ev : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State)
    (hag : ∀ kv ∈ ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode node pub), H_ev kv.1 = H kv.1) :
    ∀ l ≤ 18, ∀ j < 2 ^ (18 - l),
      layerN node H_ev (fun idx => H_ev (BinMerkle32Leaf.leafInput tag (payloadFn idx) (bytes (saltFn idx)))) l j =
      layerN node H (fun idx => H (BinMerkle32Leaf.leafInput tag (payloadFn idx) (bytes (saltFn idx)))) l j
  | 0, _, j, hj => by
      have hmem := commitTreeProg_layerN_mem node pub H iid tree tag payloadFn saltFn 18 0 0 j (by omega)
        (by omega) (by simpa using hj)
      have hmem' : (BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)),
          H (BinMerkle32Leaf.leafInput tag (payloadFn j) (bytes (saltFn j)))) ∈
          ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap
            SEvent.erase).flatMap (eventReadsNode node pub) := by
        simpa only [commitFullTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, SEvent.erase] using hmem
      exact hag _ hmem'
  | l + 1, hle, j, hj => by
      have ihL := layerN_eq_of_commitTree_reads node pub H H_ev iid tree tag payloadFn saltFn hag l
        (by omega) (2 * j) (by
          have hpow : 2 ^ (18 - l) = 2 * 2 ^ (18 - (l + 1)) := by
            rw [show 18 - l = (18 - (l + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega)
      have ihR := layerN_eq_of_commitTree_reads node pub H H_ev iid tree tag payloadFn saltFn hag l
        (by omega) (2 * j + 1) (by
          have hpow : 2 ^ (18 - l) = 2 * 2 ^ (18 - (l + 1)) := by
            rw [show 18 - l = (18 - (l + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          omega)
      simp only [layerN, ihL, ihR]
      let lf := fun idx => H (BinMerkle32Leaf.leafInput tag (payloadFn idx) (bytes (saltFn idx)))
      have hmem := commitTreeProg_layerN_mem node pub H iid tree tag payloadFn saltFn 18 0 (l + 1) j hle
        (by omega) (by simpa using hj)
      have hmem' : (node ![layerN node H lf l (2 * j), layerN node H lf l (2 * j + 1)],
          H (node ![layerN node H lf l (2 * j), layerN node H lf l (2 * j + 1)])) ∈
          ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap
            SEvent.erase).flatMap (eventReadsNode node pub) := by
        simpa only [commitFullTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, SEvent.erase] using hmem
      exact hag _ hmem'

theorem eval_congr_log {α : Type} (H₁ H₂ : Bytes → State) :
    ∀ (prog : Program Bytes State α),
      (∀ kv ∈ (eval H₁ prog).1, H₂ kv.1 = H₁ kv.1) →
      eval H₂ prog = eval H₁ prog
  | .done a, _ => rfl
  | .ask addr k, hag => by
      have ha : H₂ addr = H₁ addr := hag (addr, H₁ addr) (List.mem_cons_self ..)
      simp only [eval, ha]
      have ih := eval_congr_log H₁ H₂ (k (H₁ addr)) (fun kv hkv => hag kv (List.mem_cons_of_mem _ hkv))
      rw [ih]

theorem oracleOfEvents_eq_of_sound (pub : AspisRR.Public) (H : Bytes → State)
    (evs : List PVSim.Round23.Event)
    (hsound : ∀ kv ∈ evs.flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1)
    (a : Bytes) (hmem : ∃ v, (a, v) ∈ evs.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) :
    oracleOfEvents AspisRR.RoundKS23.node pub evs a = H a :=
  lookupLog_eq_of_mem H (evs.flatMap (eventReadsNode AspisRR.RoundKS23.node pub)) hsound a hmem

theorem commitFullTreeProg_reads_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) (iid : CommitmentId) (tree : Tree) (tag : Fin 256)
    (payloadFn : Nat → Bytes) (saltFn : Nat → State) :
    ∀ kv ∈ ((eval H (commitFullTreeProg node pub iid tree tag payloadFn saltFn)).2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode node pub), kv.2 = H kv.1 := by
  intro kv hkv
  simp only [commitFullTreeProg, eval_bind, eval, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, SEvent.erase] at hkv
  exact commitTreeProg_reads_sound node pub H iid tree tag payloadFn saltFn 18 0 kv hkv

theorem semRowsProg_reads_sound (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ start count P,
      ∀ kv ∈ ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1
  | _, 0, _ => by intro kv hkv; cases hkv
  | start, count + 1, P => by
      intro kv hkv
      unfold semRowsProg at hkv
      by_cases h : start < 25
      · rw [dite_eq_left h] at hkv
        simp only [eval_bind, eval, List.flatMap_append, List.mem_append] at hkv
        rcases hkv with h1 | h2
        · simp only [plainSemRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase,
            eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl <;> rfl
        · exact semRowsProg_reads_sound pub r0 c1w c2w semRule H (start + 1) count _ kv h2
      · rw [dite_eq_right h] at hkv; cases hkv

theorem finalRowsProg_reads_sound (pub : AspisRR.Public) (F : ℕ → EW) (U : KQ → ℕ → EW)
    (H : Bytes → State) :
    ∀ start count P,
      ∀ kv ∈ ((eval H (finalRowsProg pub F U start count P)).2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub), kv.2 = H kv.1
  | _, 0, _ => by intro kv hkv; cases hkv
  | start, count + 1, P => by
      intro kv hkv
      simp only [finalRowsProg, eval_bind, eval, List.flatMap_append, List.mem_append] at hkv
      rcases hkv with h1 | h2
      · simp only [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, SEvent.erase,
          eventReadsNode, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl <;> rfl
      · exact finalRowsProg_reads_sound pub F U H (start + 1) count _ kv h2

theorem queryChainProg_reads_sound (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs,
      ∀ kv ∈ ((eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap
        SEvent.erase).flatMap (eventReadsNode node pub), kv.2 = H kv.1
  | 0, _, _, _ => by intro kv hkv; cases hkv
  | n + 1, s, bs, xs => by
      intro kv hkv
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.flatMap_cons,
        List.cons_append, List.nil_append, SEvent.erase, eventReadsNode, List.mem_cons] at hkv
      rcases hkv with rfl | rfl | ht
      · rfl
      · rfl
      · exact queryChainProg_reads_sound node pub H n _ _ _ kv ht

theorem semRowsProg_log_sub_reads (pub : AspisRR.Public) (r0 : State)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full) (H : Bytes → State) :
    ∀ start count P,
      ∀ kv ∈ (eval H (semRowsProg pub r0 c1w c2w semRule start count P)).1,
        kv ∈ ((eval H (semRowsProg pub r0 c1w c2w semRule start count P)).2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub)
  | _, 0, _ => by intro kv hkv; cases hkv
  | start, count + 1, P => by
      intro kv hkv
      unfold semRowsProg at hkv ⊢
      by_cases h : start < 25
      · rw [dite_eq_left h] at hkv ⊢
        simp only [eval_bind, eval, List.append_nil, List.mem_append, List.flatMap_append] at hkv ⊢
        rcases hkv with h1 | h2
        · left
          simp only [plainSemRowProg, eval_bind, eval, askFrameNode_eval, List.append_nil,
            List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
            eventReadsNode] at h1 ⊢
          exact h1
        · right
          exact semRowsProg_log_sub_reads pub r0 c1w c2w semRule H (start + 1) count _ kv h2
      · rw [dite_eq_right h] at hkv; cases hkv

theorem queryChainProg_log_sub_reads (node : AspisRR.RoundKS14.Node) (pub : AspisRR.Public)
    (H : Bytes → State) :
    ∀ n s bs xs,
      ∀ kv ∈ (eval H (queryChainProg node pub n s bs xs)).1,
        kv ∈ ((eval H (queryChainProg node pub n s bs xs)).2.2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode node pub)
  | 0, _, _, _ => by intro kv hkv; cases hkv
  | n + 1, s, bs, xs => by
      intro kv hkv
      simp only [queryChainProg, eval_bind, eval, askFrameNode_eval, List.cons_append,
        List.nil_append, List.flatMap_cons, SEvent.erase, eventReadsNode, List.mem_cons] at hkv ⊢
      rcases hkv with rfl | rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rw [List.append_nil] at ht
        exact Or.inr (Or.inr (queryChainProg_log_sub_reads node pub H n _ _ _ kv ht))

theorem finalRowsProg_log_sub_reads (pub : AspisRR.Public) (F : ℕ → EW) (U : KQ → ℕ → EW)
    (H : Bytes → State) :
    ∀ start count P,
      ∀ kv ∈ (eval H (finalRowsProg pub F U start count P)).1,
        kv ∈ ((eval H (finalRowsProg pub F U start count P)).2.2.flatMap
          SEvent.erase).flatMap (eventReadsNode AspisRR.RoundKS23.node pub)
  | _, 0, _ => by intro kv hkv; cases hkv
  | start, count + 1, P => by
      intro kv hkv
      simp only [finalRowsProg, eval_bind, eval, List.append_nil, List.mem_append, List.flatMap_append] at hkv ⊢
      rcases hkv with h1 | h2
      · left
        simp only [plainOpenRowProg, eval_bind, eval, askFrameNode_eval, List.append_nil,
          List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
          eventReadsNode] at h1 ⊢
        exact h1
      · right
        exact finalRowsProg_log_sub_reads pub F U H (start + 1) count _ kv h2

/-! ### 3. Causal prefix independence for `c2Rule`, `vRule`, `semRule`, `openRule` -/

theorem c2Rule_prefix_eq (H : Bytes → State) (pub : AspisRR.Public) (B : Step)
    (gCol : Fin 1024 → QM31Exact) (reg : List (HelperColumnW8.RLink QM31Exact))
    (sorted : List (Fin 1024)) (padQ : Fin 1024 → QM31Exact) (n : Nat) (hn : 2 ≤ n) :
    c2RuleOfR gCol reg sorted padQ (prefixOf [] H pub B n) =
      c2RuleOfR gCol reg sorted padQ (prefixOf [] H pub B 2) := by
  unfold c2RuleOfR h1OfPrefix PayloadW10.prefixQ
  simp only [Fin.val_zero, Fin.val_one]
  rw [readChal_prefix [] H pub B n 0 (by omega), readChal_prefix [] H pub B 2 0 (by omega),
    readChal_prefix [] H pub B n 1 (by omega), readChal_prefix [] H pub B 2 1 (by omega)]

theorem vRule_prefix_eq (H : Bytes → State) (pub : AspisRR.Public) (B : Step)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (n : Nat) (hn : 30 ≤ n) :
    vRuleOfR C gCol dCol reg sorted padQ (prefixOf [] H pub B n) =
      vRuleOfR C gCol dCol reg sorted padQ (prefixOf [] H pub B 30) := by
  unfold vRuleOfR coeffsRuleOfR h1OfPrefix PayloadW10.prefixQ
  simp only [Fin.val_zero, Fin.val_one]
  rw [readChal_prefix [] H pub B n 0 (by omega), readChal_prefix [] H pub B 30 0 (by omega),
    readChal_prefix [] H pub B n 1 (by omega), readChal_prefix [] H pub B 30 1 (by omega),
    readChal_prefix [] H pub B n 27 (by omega), readChal_prefix [] H pub B 30 27 (by omega),
    readChal_prefix [] H pub B n 29 (by omega), readChal_prefix [] H pub B 30 29 (by omega)]

theorem semRuleOfRoot1_eq_at1
    (pubR : r0.Public) (sp : SemanticPublic) (hsem : r0.Public.semantic pubR = .ok sp)
    (pc : TerminalW7.PubCanon sp)
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (checks : TerminalW10.PublicChecks sp)
    (r1 r1' : State) (P : LiteralTranscript.Prefix) :
    semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1 P ⟨1, by omega⟩ =
    semRuleOfRoot1 pubR sp hsem pc C gCol dCol reg sorted padQ checks r1' P ⟨1, by omega⟩ := rfl

theorem openRuleOfRoot2_eq_low
    (C : R0P.Trace HonestSpend.M31) (gCol dCol : Fin 1024 → QM31Exact)
    (reg : List (HelperColumnW8.RLink QM31Exact)) (sorted : List (Fin 1024))
    (padQ : Fin 1024 → QM31Exact) (r2 r2' : State) (P : LiteralTranscript.Prefix) :
    (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 P).row25 = (openRuleOfRoot2 C gCol dCol reg sorted padQ r2' P).row25 ∧
    (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 P).row26 = (openRuleOfRoot2 C gCol dCol reg sorted padQ r2' P).row26 ∧
    (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 P).row27 = (openRuleOfRoot2 C gCol dCol reg sorted padQ r2' P).row27 ∧
    (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 P).row28 = (openRuleOfRoot2 C gCol dCol reg sorted padQ r2' P).row28 ∧
    (openRuleOfRoot2 C gCol dCol reg sorted padQ r2 P).row29 = (openRuleOfRoot2 C gCol dCol reg sorted padQ r2' P).row29 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem quickGuardsW17_eq_of_prefix_agree
    (tr₁ tr₂ : RawCutTranscriptRun.ErasedPrefix) (p₁ p₂ : Parsed) (q₁ q₂ : Fin 22 → Fin 262144)
    (h25 : tr₁.rounds[25]? = tr₂.rounds[25]?)
    (h26 : tr₁.rounds[26]? = tr₂.rounds[26]?)
    (h27 : tr₁.rounds[27]? = tr₂.rounds[27]?)
    (h28 : tr₁.rounds[28]? = tr₂.rounds[28]?) :
    quickGuardsW17 tr₁ p₁ q₁ = quickGuardsW17 tr₂ p₂ q₂ := by
  unfold quickGuardsW17 chalQM31At
  rw [h25, h26, h27, h28]

end AspisRefine.HonestConcreteCompleteW17
end
