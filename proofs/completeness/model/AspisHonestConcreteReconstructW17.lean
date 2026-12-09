import AspisHonestConcretePhase2bW17

/-! W17, part 5f (2 December 2026):
Pure erased-event reconstruction (`reconstructInputW17_eq`) and final-row congruence
lemmas connecting `wAttemptPhase3` to `explicit_accept_ks23`. -/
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
open HonestMerkleSlotW5 HonestMerkleWireW5 HonestFrontCausalW13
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

/-! ### 1. Word-packing index roundtrips -/

theorem initialIndex_div_mod (idx : Fin 1048576) :
    HonestWordPacking.initialIndex (idx.val / 4) ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩ = idx := by
  apply Fin.ext
  unfold HonestWordPacking.initialIndex
  have hlt := idx.isLt
  have hdiv : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod idx.val 4
  simpa [Nat.mod_eq_of_lt (by omega : 4 * (idx.val / 4) + idx.val % 4 < 1048576)] using hdiv

theorem finalIndex_div_mod (idx : Fin 262144) :
    HonestWordPacking.finalIndex (idx.val / 4) ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩ = idx := by
  apply Fin.ext
  unfold HonestWordPacking.finalIndex
  have hlt := idx.isLt
  have hdiv : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod idx.val 4
  simpa [Nat.mod_eq_of_lt (by omega : 4 * (idx.val / 4) + idx.val % 4 < 262144)] using hdiv

theorem drop4_lengthBytes64_append (pl : Bytes) :
    (AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ pl).drop 4 = pl := rfl

/-! ### 2. `reconstructInputW17` exact recovery theorem -/

theorem reconstructInputW17_eq
    (slicer : CoinSlicer) (pub : AspisRR.Public) (coins : Bytes)
    (lastEvs : List PVSim.Round23.Event)
    (k : Nat) (hk : findAttemptIndex lastEvs = some k)
    (r0 : State) (hr0 : findStartRoot lastEvs = some r0)
    (c1w : LiteralTranscript.C1Word) (c2w : LiteralTranscript.C2Word) (vw : LiteralTranscript.VWord)
    (sem : SemanticPrefixCodec.Full) (hsem0 : sem ⟨0, by omega⟩ = ⟨.empty, by simp [SemanticRecordCodec.validRow]⟩)
    (o : SelectedOpeningData.Payloads) (pairs : Fin 6 → HonestCertificate.Pair)
    (hleaf0 : ∀ pos < 2 ^ 18, findLeaf 0x71 pos lastEvs = some (encodeC1 (HonestWordPacking.c1 c1w pos)))
    (hleaf1 : ∀ pos < 2 ^ 18, findLeaf 0xf1 pos lastEvs = some (encodeC2 (HonestWordPacking.c2 c2w pos)))
    (hleaf2 : ∀ pos < 2 ^ 18, findLeaf 0x72 pos lastEvs = some (encodeFolded (HonestFoldedPadded.foldedPadded vw pos)))
    (hsemRow : ∀ row (hrow : row < 25), 1 ≤ row →
      findRowBytes row lastEvs = some (SemanticRecordCodec.encode (sem ⟨row, hrow⟩)))
    (hr25 : findRowBytes 25 lastEvs = some (CircleRecordCodec.message o.row25))
    (hr26 : findRowBytes 26 lastEvs = some (CircleRecordCodec.message o.row26))
    (hr27 : findRowBytes 27 lastEvs = some (OpeningRecordCodec.message o.row27))
    (hr28 : findRowBytes 28 lastEvs = some (OpeningRecordCodec.message o.row28))
    (hr29 : findRowBytes 29 lastEvs = some (OpeningRecordCodec.message o.row29))
    (hr30 : findRowBytes 30 lastEvs = some (OpeningRecordCodec.message o.row30))
    (hr31 : findRowBytes 31 lastEvs = some (OpeningRecordCodec.message o.row31))
    (hfinRow : ∀ b : Fin 6, findRowBytes (34 + b.val) lastEvs =
      some (AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ AspisR33.claimsPayload (pairs b).1 (pairs b).2))
    (q : Fin 22 → Fin 262144) :
    let msgAt : Nat → LiteralTranscript.Message := fun i =>
      if h25 : i < 25 then HonestSemanticReader.rowMessage sem r0 c1w c2w ⟨i, h25⟩
      else if i = 25 then .payload (CircleRecordCodec.message o.row25)
      else if i = 26 then .payload (CircleRecordCodec.message o.row26)
      else if i = 27 then .payload (OpeningRecordCodec.message o.row27)
      else if i = 28 then .payload (OpeningRecordCodec.message o.row28)
      else if i = 29 then .payload (OpeningRecordCodec.message o.row29)
      else if i = 30 then .second (OpeningRecordCodec.message o.row30) vw
      else if i = 31 then .payload (OpeningRecordCodec.message o.row31)
      else if i = 32 then .payload rhoMsg
      else if i = 33 then .payload rhoMsg
      else if h40 : i < 40 then
        let pr := pairs ⟨i - 34, by omega⟩
        AspisR33.claimsMessage pr.1 pr.2
      else .payload rhoMsg
    let H_ev := oracleOfEvents AspisRR.RoundKS23.node pub lastEvs
    OraclePortSelectedDraft.queries
        (AspisOneTx.take33 (LiteralTranscript.erasePrefix (prefixOf [] H_ev pub (fun i _ => msgAt i) 33))) = some q →
    let s := (slicer.slice coins ⟨k % 8, Nat.mod_lt _ (by decide)⟩).salts
    let c1D := HonestWordPacking.c1 c1w
    let c2D := HonestWordPacking.c2 c2w
    let vD := HonestFoldedPadded.foldedPadded vw
    let n0 := merkleN0 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
    let n1 := merkleN1 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
    let n2 := merkleN2 AspisRR.RoundKS23.node H_ev c1D c2D vD s q
    let p := PackedW10.result q r0 sem o c1w c2w vw s n0 n1 n2 pairs
    let tr := LiteralTranscript.erasePrefix (prefixOf p.wire H_ev pub (fun i _ => msgAt i) 40)
    reconstructInputW17 slicer pub coins lastEvs = some (⟨pub, msgAt, p.wire⟩, tr, p, q) := by
  intro msgAt H_ev hq s c1D c2D vD n0 n1 n2 p tr
  have hc1w : (fun idx : Fin 1048576 =>
      (((findLeaf 0x71 (idx.val / 4) lastEvs).bind MixedLeafDecoder.decodeC1).map
        (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD
        (rustC1Word (fun _ _ => 0) (fun _ => 0) idx)) = c1w := by
    funext idx
    have hpos : idx.val / 4 < 2 ^ 18 := by have := idx.isLt; omega
    rw [hleaf0 _ hpos]
    simp only [Option.bind_some, MixedLeafDecoder.decodeC1_encode, Option.map_some, Option.getD_some]
    exact congrArg c1w (initialIndex_div_mod idx)
  have hc2w : (fun idx : Fin 1048576 =>
      (((findLeaf 0xf1 (idx.val / 4) lastEvs).bind MixedLeafDecoder.decodeC2).map
        (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD
        (rustC2Word (fun _ _ => 0) idx)) = c2w := by
    funext idx
    have hpos : idx.val / 4 < 2 ^ 18 := by have := idx.isLt; omega
    rw [hleaf1 _ hpos]
    simp only [Option.bind_some, MixedLeafDecoder.decodeC2_encode, Option.map_some, Option.getD_some]
    exact congrArg c2w (initialIndex_div_mod idx)
  have hvw : (fun idx : Fin 262144 =>
      (((findLeaf 0x72 (idx.val / 4) lastEvs).bind FoldedLeafCodec.decodeFolded).map
        (fun c => c ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)).getD (0 : WideExact)) = vw := by
    funext idx
    have hpos : idx.val / 4 < 2 ^ 18 := by have := idx.isLt; omega
    rw [hleaf2 _ hpos]
    simp only [Option.bind_some, FoldedLeafCodec.decodeFolded_encode, Option.map_some, Option.getD_some]
    rw [HonestFoldedPadded.foldedPadded_of_lt vw _ (by have := idx.isLt; omega)]
    exact congrArg vw (finalIndex_div_mod idx)
  have hsem : ∀ d : (i : Fin 25) → SemanticRecordCodec.RowPayload i,
      (fun i : Fin 25 =>
        if h0 : i.val = 0 then ⟨.empty, by simp [SemanticRecordCodec.validRow, h0]⟩
        else ((findRowBytes i.val lastEvs).bind (SemanticRecordCodec.decode i)).getD (d i)) = sem := by
    intro d
    funext i
    rcases i with ⟨iv, hil⟩
    by_cases h0 : iv = 0
    · subst h0
      simp only [↓reduceDIte]
      exact hsem0.symm
    · simp only [h0, ↓reduceDIte]
      rw [hsemRow iv hil (by omega)]
      simp only [Option.bind_some, SemanticRecordCodec.decode_encode, Option.getD_some]
  have ob : ∀ {α β : Type} (a : α) (f : α → Option β), (some a >>= f) = f a := fun _ _ => rfl
  have op : ∀ {α β : Type} (a : α) (f : α → Option β), (pure a >>= f) = f a := fun _ _ => rfl
  have hdecFin : ∀ b : Fin 6,
      (do
        let rb ← findRowBytes (34 + b.val) lastEvs
        let pl := rb.drop 4
        if h : pl.length = 64 then
          AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage pl h))
        else none) = some (pairs b) := by
    intro b
    have hdrop : (AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ AspisR33.claimsPayload (pairs b).1 (pairs b).2).drop 4 =
        AspisR33.claimsPayload (pairs b).1 (pairs b).2 := drop4_lengthBytes64_append _
    have hlen : ((AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ AspisR33.claimsPayload (pairs b).1 (pairs b).2).drop 4).length = 64 := by
      rw [hdrop]; exact AspisR33.claimsPayload_length _ _
    rw [hfinRow b, ob]
    dsimp only
    rw [dite_eq_left hlen]
    have hmsg : AspisRows40.Protocol.finalMessage
        ((AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ AspisR33.claimsPayload (pairs b).1 (pairs b).2).drop 4) hlen =
        AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload (pairs b).1 (pairs b).2)
          (AspisR33.claimsPayload_length (pairs b).1 (pairs b).2) := by
      congr 1
    rw [hmsg]
    exact AspisR33.decodePairS_claimsMessage (pairs b).1 (pairs b).2
  have hpairs : ![pairs 0, pairs 1, pairs 2, pairs 3, pairs 4, pairs 5] = pairs := by
    funext b; fin_cases b <;> rfl
  have hr39 : findRowBytes 39 lastEvs =
      some (AspisR1.RawTranscriptFrameBytes.lengthBytes 64 ++ AspisR33.claimsPayload (pairs 5).1 (pairs 5).2) :=
    hfinRow ⟨5, by omega⟩
  unfold reconstructInputW17
  rw [hk, ob, hr0, ob, hr39, ob]
  rw [hc1w, hc2w, hvw, hsem _]
  have hdecC0 : CircleRecordCodec.decode 0 (CircleRecordCodec.message o.row25 : Bytes) = some o.row25 :=
    CircleRecordCodec.decode_encode _
  have hdecC1 : CircleRecordCodec.decode 1 (CircleRecordCodec.message o.row26 : Bytes) = some o.row26 :=
    CircleRecordCodec.decode_encode _
  have hdecO27 : OpeningRecordCodec.decode .gamma (OpeningRecordCodec.message o.row27 : Bytes) = some o.row27 :=
    OpeningRecordCodec.decode_encode _
  have hdecO28 : OpeningRecordCodec.decode .kappa (OpeningRecordCodec.message o.row28 : Bytes) = some o.row28 :=
    OpeningRecordCodec.decode_encode _
  have hdecO29 : OpeningRecordCodec.decode .first (OpeningRecordCodec.message o.row29 : Bytes) = some o.row29 :=
    OpeningRecordCodec.decode_encode _
  have hdecO30 : OpeningRecordCodec.decode .second (OpeningRecordCodec.message o.row30 : Bytes) = some o.row30 :=
    OpeningRecordCodec.decode_encode _
  have hdecO31 : OpeningRecordCodec.decode .final (OpeningRecordCodec.message o.row31 : Bytes) = some o.row31 :=
    OpeningRecordCodec.decode_encode _
  rw [hr25, ob, op, hdecC0, ob]
  rw [hr26, ob, op, hdecC1, ob]
  rw [hr27, ob, op, hdecO27, ob]
  rw [hr28, ob, op, hdecO28, ob]
  rw [hr29, ob, op, hdecO29, ob]
  rw [hr30, ob, op, hdecO30, ob]
  rw [hr31, ob, op, hdecO31, ob]
  have h0 := hdecFin 0; have h1 := hdecFin 1; have h2 := hdecFin 2
  have h3 := hdecFin 3; have h4 := hdecFin 4; have h5 := hdecFin 5
  dsimp only
  rw [h0, ob, h1, ob, h2, ob, h3, ob, h4, ob, h5, ob]
  rw [hpairs, hq, ob]

/-! ### 3. Final rows `H_ev` agreement & `prefixOf` static-step equivalence -/

theorem prefixOf_step_congr (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (step₁ step₂ : Step) :
    ∀ n,
      (∀ i < n, i ≠ 33 → step₁ i (prefixOf stored H pub step₁ i) = step₂ i (prefixOf stored H pub step₁ i)) →
      prefixOf stored H pub step₁ n = prefixOf stored H pub step₂ n :=
  fun n hstep => prefixOf_H_congr stored H H pub step₁ step₂ n hstep (fun _ _ => rfl)

theorem finalRowsProg_H_congr (pub : AspisRR.Public) (H H_ev : Bytes → State)
    (stored : Bytes) (F : ℕ → EW) (U : KQ → ℕ → EW) (B : Step) :
    ∀ start count, 34 ≤ start → start + count ≤ 40 →
      (∀ kv ∈ ((eval H (finalRowsProg pub F U start count
        (prefixOf stored H pub (finalStep F U B) start))).2.2.flatMap SEvent.erase).flatMap
        (eventReadsNode AspisRR.RoundKS23.node pub), H_ev kv.1 = H kv.1) →
      ∀ j, start ≤ j → j < start + count →
        (eval H (LiteralByteSampler.samp j
          (prefixOf stored H pub (finalStep F U B) j)
          (rowMsg stored (finalStep F U B) j (prefixOf stored H pub (finalStep F U B) j))).toProgram).2 =
        (eval H_ev (LiteralByteSampler.samp j
          (prefixOf stored H pub (finalStep F U B) j)
          (rowMsg stored (finalStep F U B) j (prefixOf stored H pub (finalStep F U B) j))).toProgram).2
  | _, 0, _, _, _, _, hlo, hhi => by omega
  | start, count + 1, h34, hhi, hag, j, hjlo, hjhi => by
      let P := prefixOf stored H pub (finalStep F U B) start
      let pr := finalPair F U P (start - 34)
      have hmsg : rowMsg stored (finalStep F U B) start P = AspisR33.claimsMessage pr.1 pr.2 := by
        simp only [rowMsg, ite_eq_right (show start ≠ 33 by omega), finalStep,
          ite_eq_left (show 34 ≤ start ∧ start < 40 by omega)]
        rfl
      have hrepH := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H P
        start (by omega) (by omega) (by omega) (by omega)
        (AspisR33.claimsMessage pr.1 pr.2)
        (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload pr.1 pr.2)
          (AspisR33.claimsPayload_length pr.1 pr.2))
        rfl (AspisR33.claimsPayload pr.1 pr.2) (claimsRow_frame_bytes pr.1 pr.2)
      have hrepHev := plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H_ev P
        start (by omega) (by omega) (by omega) (by omega)
        (AspisR33.claimsMessage pr.1 pr.2)
        (AspisRows40.Protocol.finalMessage (AspisR33.claimsPayload pr.1 pr.2)
          (AspisR33.claimsPayload_length pr.1 pr.2))
        rfl (AspisR33.claimsPayload pr.1 pr.2) (claimsRow_frame_bytes pr.1 pr.2)
      have hnext : P.ext (AspisR33.claimsMessage pr.1 pr.2)
          (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
            (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
            start (AspisR33.claimsPayload pr.1 pr.2))).2.1 =
          prefixOf stored H pub (finalStep F U B) (start + 1) := by
        rw [hrepH, ← hmsg]; rfl
      by_cases heq : j = start
      · subst heq
        have hpeq : eval H_ev (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
              j (AspisR33.claimsPayload pr.1 pr.2)) =
            eval H (plainOpenRowProg AspisRR.RoundKS23.node pub
              (UnifiedSampler.stateOf SelectedTranscriptParams.params (LiteralTranscript.erasePrefix P))
              j (AspisR33.claimsPayload pr.1 pr.2)) := by
          apply eval_congr_log H H_ev
          intro kv hkv
          apply hag kv
          simp only [finalRowsProg, eval_bind, eval_done_w17, List.flatMap_append, List.mem_append]
          left
          simp only [plainOpenRowProg, eval_bind, eval_done_w17, askFrameNode_eval, List.append_nil,
            List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, SEvent.erase,
            eventReadsNode] at hkv ⊢
          exact hkv
        rw [hmsg, ← hrepH, ← hrepHev, hpeq]
      · apply finalRowsProg_H_congr pub H H_ev stored F U B (start + 1) count (by omega) (by omega) ?_ j (by omega) (by omega)
        intro kv hkv
        apply hag kv
        simp only [finalRowsProg, eval_bind, eval_done_w17, List.flatMap_append, List.mem_append]
        right
        rw [hnext]
        exact hkv

end AspisRefine.HonestConcreteCompleteW17
