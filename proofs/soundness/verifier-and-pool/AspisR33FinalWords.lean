import AspisR33WordRun

/-! Causal W3, model only: deployed packed `verify_hooked`, two-fold schedule;
`verify_with_certificate` and one-fold variants excluded. Arbitrary actual prover
queries remain in the trace, including repeated and cached row-33 queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalWords
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open RawCutWordsFromView (frame frameFromView)
open WordRun
open AspisRec40.FinalWords (params payload_of_valid next_prefix next_state frame_eq_absorb)
open BinMerkle32Path BinMerkle32Leaf BinMerkleTable BinMerkleLeafRecovery BinMerkleRecordedLog

section
attribute [local irreducible] WordRun.Run40

theorem advance_read40 (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    {i : Nat} (hi : i < 40) (hi0 : i ≠ 0) (hi26 : i ≠ 26) (hi31 : i ≠ 31)
    (hm : ∃ b, LiteralTranscript.erase ((Run40 D P H).2.1.2 i) = .payload b) :
    Read (Run40 D P H).1 ((advanceA params
      (H (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i))).toBytes) := by
  let p := SelectedTranscriptParams.params
  let pub := (Run40 D P H).2.1.1
  let pf := (Run40 D P H).2.1.2
  let Pp := (LiteralByteProtocol.protocol D).transcript H pub pf i
  obtain ⟨payloadBytes, hbytes⟩ := hm
  have hframe := frame_eq_absorb D H pub pf hi0 payloadBytes hbytes
  let H' : FS2.Duplex.Addr SelectedTranscriptParams.L → State := fun a => H a.toBytes
  let a := UnifiedSampler.absorb p i (LiteralTranscript.erasePrefix Pp) payloadBytes
  let adv := advanceA p (H' a)
  have hD : 5 ≤ p.D := by
    norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have htyped : LiteralTranscript.samp i Pp (pf i) =
      LiteralTranscript.samp i Pp (.payload payloadBytes) := by
    unfold LiteralTranscript.samp
    rw [hbytes]
    rfl
  have hbyte : LiteralByteSampler.samp i Pp (pf i) =
      LiteralByteSampler.samp i Pp (.payload payloadBytes) :=
    congrArg (ProgramSamplerMap.map Addr.toBytes) htyped
  have hbase : adv ∈
      (eval H' (LiteralTranscript.samp i Pp (.payload payloadBytes)).toProgram).1.map Prod.fst := by
    change adv ∈ (eval H' (UnifiedSampler.samp p hD i
      (LiteralTranscript.erasePrefix Pp) (.payload payloadBytes)).toProgram).1.map Prod.fst
    rw [UnifiedSampler.row_ordinary p hD i hi0 hi26 hi31
      (LiteralTranscript.erasePrefix Pp) payloadBytes]
    rw [DuplexSamplers.plain_eval]
    simp only [List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil]
    exact Or.inr (Or.inr (Or.inl rfl))
  have htraceBytes : adv.toBytes ∈
      (eval H (LiteralByteSampler.samp i Pp (.payload payloadBytes)).toProgram).1.map Prod.fst := by
    rw [LiteralByteSampler.eval_eq]
    simp only [AspisV8R19.OracleProgramOps.mapView, List.map_map, Function.comp_def]
    rcases List.mem_map.mp hbase with ⟨q, hpair, haddr⟩
    rcases q with ⟨addr, state⟩
    apply List.mem_map.mpr
    refine ⟨(addr, state), hpair, ?_⟩
    exact congrArg Addr.toBytes haddr
  have htrace : adv.toBytes ∈
      (eval H ((AspisRows40.Protocol.protocol D).chain H pub pf i).toProgram).1.map Prod.fst := by
    rw [AspisRows40.Protocol.chain_eq]
    have hchain : (LiteralByteProtocol.protocol D).chain H pub pf i =
        LiteralByteSampler.samp i Pp (pf i) := rfl
    rw [hchain, hbyte]
    exact htraceBytes
  have hverifier := FS2.verifier_reads (AspisRows40.Protocol.protocol D)
    (fun _ _ => true) H pub pf i hi adv.toBytes htrace
  have hread : Read (Run40 D P H).1 adv.toBytes :=
    verifier_read40 D P H adv.toBytes hverifier
  have hadv : adv = advanceA p (H (frame D H pub pf i)) := by
    change advanceA p (H a.toBytes) = _
    rw [← hframe]
  rw [← hadv]
  exact hread

/-- Frames of rows i and i+1 (32 ≤ i < 39) are read in order on the 40-row run. -/
theorem adjacent40 (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable
      (Run40 D P H).1)
    (i : Nat) (hlo : 32 ≤ i) (hi : i + 1 < 40)
    (hpi : ∃ b, LiteralTranscript.erase ((Run40 D P H).2.1.2 i) = .payload b)
    (hpj : ∃ b, LiteralTranscript.erase ((Run40 D P H).2.1.2 (i + 1)) = .payload b) :
    Before (Run40 D P H).1
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i)
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 (i + 1)) := by
  have hcons := consistent40 D P H
  have hfi := frame_read40 D P H i (by omega)
  have hfj := frame_read40 D P H (i + 1) hi
  have hadv := advance_read40 D P H (i := i) (by omega) (by omega) (by omega) (by omega) hpi
  have h1 := BinRawByteCollisionTargets.duplex_state_before_frame iv H _ Q hcons hQ hout
    _ _ hfi hadv (toBytes_advanceA params _)
  have hpre := next_prefix D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 (j := i + 1)
    (by omega) hpj
  rw [next_state D H _ _ (i := i) (by omega) (by omega) (by omega) hpi] at hpre
  have h2 := BinRawByteCollisionTargets.duplex_state_before_frame iv H _ Q hcons hQ hout
    _ _ hadv hfj hpre
  exact before_trans _ h1 h2

theorem frames_before (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable (Run40 D P H).1)
    (hv : ∀ i < 33, LiteralTranscript.valid i ((Run40 D P H).2.1.2 i))
    (hs : AspisRec40.FinalShape.LatePayload (Run40 D P H).2.1.2)
    (c : Nat) : ∀ n, c < n → n < 40 →
    Before (Run40 D P H).1
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 c)
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 n) := by
  have hadj (i : Nat) (hi : i + 1 < 40) : Before (Run40 D P H).1
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i)
      (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 (i+1)) := by
    by_cases h32 : i < 32
    · obtain ⟨tail, ht⟩ := split D P H
      have hQR : firstReads emptyTable (Run33 D P H).1 ≤ Q :=
        (TraceAppend.firstReads_le_append emptyTable _ tail).trans (by rw [← ht]; exact hQ)
      have houtR : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
          emptyTable (Run33 D P H).1 := by
        intro h; apply hout; rw [ht]; exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
      have hvR : ∀ j < 33, LiteralTranscript.valid j ((Run33 D P H).2.1.2 j) := by
        intro j hj
        rw [← early_proof D P H j (by omega)]
        exact hv j hj
      have hR := RWireRawCutLiteralAllFrames.all_adjacent_frame_order D (fun _ _ => true)
        (project P) H (Run33 D P H) rfl iv Q hQR houtR hvR i h32
      rw [early_frame D P H i (by omega), early_frame D P H (i+1) (by omega), ht]
      apply AspisRec40.FinalWords.before_append H _ tail
        (by rw [← ht]; exact consistent40 D P H) _ _
        (RawCutWordsFromView.frame_read D (fun _ _ => true) (project P) H (i+1) (by omega)) hR
    · have hp (j : Nat) (hj : 32 ≤ j) (hj40 : j < 40) :
          ∃ b, LiteralTranscript.erase ((Run40 D P H).2.1.2 j) = .payload b := by
        by_cases hj33 : j < 33
        · exact payload_of_valid (by omega) _ (hv j hj33)
        · exact hs j (by omega) hj40
      exact adjacent40 D P H iv Q hQ hout i (by omega) hi
        (hp i (by omega) (by omega)) (hp (i+1) (by omega) hi)
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hcn hn
    have hstep := hadj n hn
    by_cases hc : c = n
    · subst c; exact hstep
    · exact before_trans _ (ih (by omega) (by omega)) hstep

end

/-- W3 on the pointwise effective view, with exactly the old format,
budget, collision, tag-independent word and submitted late-shape premises. -/
theorem constructed_components40 (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (hQ : firstReads emptyTable (Run40 D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable (Run40 D P H).1)
    (format : RWireCheckedFormat.Format (eval H P).2.proof)
    (late : FinalShape.LatePayload (eval H P).2.proof)
    (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40) :
    let i := (eval H P).2
    let raw := (firstCell (chainR33 (pr D) i.stored H i.statement i.proof n)).getD []
    LiteralTableWordChoiceBin.choose raw (tableBefore emptyTable (Run40 D P H).1 raw)
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
      (LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n)) =
      BinCompiledRunWordStability.wordsFromRun D (Run40 D P H) := by
  obtain ⟨hv, r1, w1, b2, w2, r2, b30, w30, v30, h0, h2, h30, hp2, hp30⟩ := format
  let v := Run40 D P H
  have off (j : Nat) (hj : j ≠ 33) : v.2.1.2 j = (eval H P).2.proof j :=
    effectiveProof_off33 D _ H _ _ j hj
  have hvE : ∀ j < 33, LiteralTranscript.valid j (v.2.1.2 j) := by
    intro j hj; rw [off j (by omega)]; exact hv j hj
  have hsE : AspisRec40.FinalShape.LatePayload v.2.1.2 :=
    FinalShape.effective_latePayload D _ H _ _ late
  have h0E : v.2.1.2 0 = .initial r1 w1 := (off 0 (by decide)).trans h0
  have h2E : v.2.1.2 2 = .c2 b2 w2 := (off 2 (by decide)).trans h2
  have h30E : v.2.1.2 30 = .second b30 w30 := (off 30 (by decide)).trans h30
  have hc := consistent40 D P H
  have hr := frame_read40 D P H
  have hord := frames_before D P H iv Q hQ hout hvE hsE
  have p0 := RWireConstructedWords.initial_root D H v.2.1.1 v.2.1.2 r1 w1 h0E
  have p2 := RWireConstructedWords.c2_root D H v.2.1.1 v.2.1.2 b2 w2 r2 h2E hp2
  have p30 := RWireConstructedWords.second_root D H v.2.1.1 v.2.1.2 b30 w30 v30 h30E hp30
  have builder : BinCompiledRunWordStability.wordsFromRun D v =
      CanonicalCutEnrichedTranscript.wordsFromMaps (BinCanonicalCutWords.fullC1Map v.1 r1)
        (BinCanonicalCutWords.fullC2Map v.1 r2) (BinCanonicalCutWords.fullFoldedMap v.1 v30.1) := by
    unfold BinCompiledRunWordStability.wordsFromRun
    rw [frameFromView_eq40 D P H 0 (by decide), frameFromView_eq40 D P H 2 (by decide),
      frameFromView_eq40 D P H 30 (by decide)]
    have old0 := RawCutConstructedWords.initial_root D H v.2.1.1 v.2.1.2 r1 w1 h0E
    have old2 := RawCutConstructedWords.c2_root D H v.2.1.1 v.2.1.2 b2 w2 r2 h2E hp2
    have old30 := RawCutConstructedWords.second_root D H v.2.1.1 v.2.1.2 b30 w30 v30 h30E hp30
    dsimp only [v] at old0 old2 old30
    simp only [RawCutWordsFromView.rootFrom, old0, old2, old30, Option.getD_some]
    exact BinCanonicalCutWords.wordsFromRawCuts_eq_full iv H v.1 Q hc hQ hout
      _ _ _ _ _ _ 2 2 3 (hr 0 (by decide)) (hr 2 (by decide)) (hr 30 (by decide)) p0 p2 p30
  let recoverEq (j : Fin 5) (c : Nat) (hc32 : c < 33) (root : State)
      (hp : BinRawByteCollisionTargets.pred j (frame D H v.2.1.1 v.2.1.2 c) = some root)
      (tag : BinMerkle32Path.Byte) (width : Nat) :=
    RWireRawCutLaterTableLiteralWords.recover_current_table_eq_full iv H v.1 Q hc hQ hout
      (frame D H v.2.1.1 v.2.1.2 n) (frame D H v.2.1.1 v.2.1.2 c) root tag width j
      (hr n hhi) (hr c (by omega)) hp (Or.inl (hord c n (by omega) hhi))
  dsimp only
  rw [chain_effective, transcript_effective, effectiveMessage_eq,
    ← AspisRec40.Frames.frame_eq]
  change LiteralTableWordChoiceBin.choose (frame D H v.2.1.1 v.2.1.2 n)
    (tableBefore emptyTable v.1 (frame D H v.2.1.1 v.2.1.2 n))
    (LiteralTranscript.erasePrefix ((AspisRows40.Protocol.protocol D).transcript H v.2.1.1 v.2.1.2 n))
    (LiteralTranscript.erase (v.2.1.2 n)) = _
  rw [builder]
  unfold LiteralTableWordChoiceBin.choose
  rw [AspisRows40.Protocol.transcript_eq,
    LiteralTableChoiceRun.c1_root D H _ _ n r1 w1 h0E,
    LiteralTableChoiceRun.c2_root D H _ _ n (by omega) b2 w2 r2 h2E hp2,
    LiteralTableChoiceRun.final_root D H _ _ n (by omega) b30 w30 v30 h30E hp30]
  have e1 : RawByteTableWordsBin.c1Map (tableBefore emptyTable v.1 (frame D H v.2.1.1 v.2.1.2 n)) r1 =
      BinCanonicalCutWords.fullC1Map v.1 r1 := by
    funext q; exact congrArg (Option.map Prod.fst) (congrFun (recoverEq 2 0 (by decide) r1 p0 _ _) _)
  have e2 : RawByteTableWordsBin.c2Map (tableBefore emptyTable v.1 (frame D H v.2.1.1 v.2.1.2 n)) r2 =
      BinCanonicalCutWords.fullC2Map v.1 r2 := by
    funext q; exact congrArg (Option.map Prod.fst) (congrFun (recoverEq 2 2 (by decide) r2 p2 _ _) _)
  have e3 : RawByteTableWordsBin.foldedMap (tableBefore emptyTable v.1 (frame D H v.2.1.1 v.2.1.2 n)) v30.1 =
      BinCanonicalCutWords.fullFoldedMap v.1 v30.1 := by
    funext q; exact congrArg (Option.map Prod.fst) (congrFun (recoverEq 3 30 (by decide) v30.1 p30 _ _) _)
  unfold RawByteTableWordsBin.words
  rw [e1, e2, e3]

#print axioms advance_read40
#print axioms adjacent40
#print axioms frames_before
#print axioms constructed_components40
end AspisR33.FinalWords
end
