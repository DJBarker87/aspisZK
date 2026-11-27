import AspisFinalCertificateRows
import AspisFinalRoundSchedule

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

/-- The saved state of a causal successor prefix is exactly the previous
row's continuation. The protocol remains abstract during this proof. -/
theorem transcript_next_state (pr : AspisR33.ProtocolR33) (stored : Bytes) (H : Oracle)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (j : Nat) :
    UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 pr stored H pub pf (j+1))) =
      (eval H (pr.samp j (AspisR33.transcriptR33 pr stored H pub pf j)
        (pr.msg stored pf j (AspisR33.transcriptR33 pr stored H pub pf j))).toProgram).2.2 := by
  rw [AspisR33.transcriptR33]
  change UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix
    ((AspisR33.transcriptR33 pr stored H pub pf j).ext _ _)) = _
  rw [LiteralTranscript.erasePrefix_ext,UnifiedSampler.stateOf_ext]

abbrev causalPrefix (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Oracle) (j : Nat) :=
  AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub
    (Messages.msgsOf D X pub stored parsed H) j

abbrev causalState (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Oracle) (j : Nat) :=
  UnifiedSampler.stateOf p (LiteralTranscript.erasePrefix (causalPrefix D X pub stored parsed H j))

/-- One literal final payload fixes both its challenge and next causal state. -/
theorem causal_final_step (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (j : Nat) (lo : 33 ≤ j) (hi : j < 40)
    (row : U8) (hr : row.val = j) (payload : Slice U8) (m : SelectedTranscriptParams.Message)
    (hm : (AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) j
      (causalPrefix D X pub stored parsed H j) = .payload m)
    (hf : m.val = framed payload) :
    let st := finalRoundDuplex H (causalState D X pub stored parsed H j) row payload
    (typedRows parsed q (Messages.transcript D X pub stored parsed H 40))[j]? =
      some (.payload m,(TranscriptView.Value.ordinary (R0P.SemSource.semChal st.1),st.2)) ∧
    causalState D X pub stored parsed H (j+1) = st.2 := by
  dsimp only
  have hv := final_value H j lo hi (causalPrefix D X pub stored parsed H j) m
  have he := final_entry_exact D X pub stored parsed H q j lo hi m hm
  rw [hv] at he
  have hn := transcript_next_state (AspisR33.protocolR33 D X) stored H pub
    (Messages.msgsOf D X pub stored parsed H) j
  change causalState D X pub stored parsed H (j+1) =
    (eval H (LiteralByteSampler.samp j (causalPrefix D X pub stored parsed H j)
      ((AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) j
        (causalPrefix D X pub stored parsed H j))).toProgram).2.2 at hn
  rw [hm,hv] at hn
  simpa only [hf,← hr,finalRoundDuplex,framed] using And.intro he hn

/-- Framing and strict length make the schedule decoder exactly decodePairS. -/
theorem pair_model_message (payload : Slice U8) (hl : payload.val.length = 64)
    (m : SelectedTranscriptParams.Message) (hf : m.val = framed payload) :
    AspisOneTx.decodePairS (.payload m) = finalRoundPairModel payload := by
  unfold finalRoundPairModel
  rw [dif_pos hl]
  congr 2
  apply Subtype.ext
  rw [hf]
  simp only [AspisRows40.Protocol.finalMessage,framed,codecModelBytes,List.length_map,
    Messages.le32_public]
  rw [← Messages.le32_eq,Messages.le32_public,hl]
  rfl

/-- Every successful source schedule triple is identified with its literal
row, including the causal challenge. This is an induction on the small suffix,
not a reduction of the forty-row prefix or the field arithmetic. -/
theorem schedule_rows (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (certificate : Slice U8)
    (messages : ∀ b, b < 6 → ∃ m : SelectedTranscriptParams.Message,
      (AspisR33.protocolR33 D X).msg stored (Messages.msgsOf D X pub stored parsed H) (34+b)
        (causalPrefix D X pub stored parsed H (34+b)) = .payload m ∧
      m.val = framed (finalRoundBytes certificate b))
    (n b : Nat) (hb : b+n ≤ 6) (state : State)
    (rounds : List (AspisV8R15.ExactTowerBase.QM31Exact × AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hs : finalRoundSchedule H certificate n b
      (causalState D X pub stored parsed H (34+b)) = .done rounds state) :
    ∀ t (ht : t < n), ∃ m v s,
      (typedRows parsed q (Messages.transcript D X pub stored parsed H 40))[34+(b+t)]? =
        some (m,(TranscriptView.Value.ordinary v,s)) ∧
      AspisOneTx.decodePairS m = some ((rounds[t]'(by
        rw [final_round_schedule_length _ _ _ _ _ _ _ hs]; exact ht)).2.1,
        (rounds[t]'(by rw [final_round_schedule_length _ _ _ _ _ _ _ hs]; exact ht)).2.2) ∧
      (rounds[t]'(by rw [final_round_schedule_length _ _ _ _ _ _ _ hs]; exact ht)).1 =
        SelectedChallengeMap.rhoOf v := by
  induction n generalizing b state rounds with
  | zero => intro t ht; omega
  | succ n ih =>
    unfold finalRoundSchedule at hs
    split at hs
    · rename_i hlen
      cases hp : finalRoundPairModel (finalRoundBytes certificate b) with
      | none => simp [hp] at hs
      | some pair =>
        rcases pair with ⟨c0,c2⟩
        simp only [hp] at hs
        cases hn : finalRoundSchedule H certificate n (b+1)
            (finalRoundDuplex H (causalState D X pub stored parsed H (34+b))
              (finalRoundRow b) (finalRoundBytes certificate b)).2 with
        | abort => simp [hn] at hs
        | parse s => simp [hn] at hs
        | done tail s =>
          simp only [hn,FinalRoundOutcome.done.injEq] at hs
          rcases hs with ⟨rfl,rfl⟩
          obtain ⟨m,hm,hf⟩ := messages b (by omega)
          have hr : (finalRoundRow b).val = 34+b := by
            simp only [finalRoundRow,U8.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega : 34+b < 256)]
          obtain ⟨he,es⟩ := causal_final_step D X pub stored parsed H q (34+b)
            (by omega) (by omega) (finalRoundRow b) hr (finalRoundBytes certificate b) m hm hf
          have hn' : finalRoundSchedule H certificate n (b+1)
              (causalState D X pub stored parsed H (34+(b+1))) = .done tail s := by
            rw [show 34+(b+1) = (34+b)+1 by omega,es]
            exact hn
          intro t ht
          cases t with
          | zero =>
            let st := finalRoundDuplex H (causalState D X pub stored parsed H (34+b))
              (finalRoundRow b) (finalRoundBytes certificate b)
            refine ⟨.payload m,R0P.SemSource.semChal st.1,st.2,?_,?_,?_⟩
            · simpa only [Nat.add_zero] using he
            · simpa only [List.getElem_cons_zero] using
                (pair_model_message (finalRoundBytes certificate b)
                  (by simp [finalRoundBytes,List.slice_length]; omega) m hf).trans hp
            · simp only [List.getElem_cons_zero,SelectedChallengeMap.semChal_re]
              rfl
          | succ t =>
            have h := ih (b+1) (by omega) s tail hn' t (by omega)
            simpa only [List.getElem_cons_succ,show b+(t+1) = (b+1)+t by omega] using h
    · simp at hs

/-- A typed final entry retains the continuation selected by the next
causal prefix. Restoration changes no challenge or state. -/
theorem causal_state_of_entry
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (stored : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (j : Nat) (hj : j < 40)
    (m : LiteralTranscript.Message) (c : LiteralTranscript.Challenge)
    (he : (typedRows parsed q (Messages.transcript D X pub stored parsed H 40))[j]? = some (m,c)) :
    causalState D X pub stored parsed H (j+1) = c.2 := by
  have hmap := congrArg (Option.map (fun mc : LiteralTranscript.Message × LiteralTranscript.Challenge => mc.2.2)) he
  have hmap' : ((causalPrefix D X pub stored parsed H 40).rounds[j]?).map (fun mc => mc.2.2) = some c.2 := by
    simpa only [typedRows,Messages.transcript,LiteralTranscript.erasePrefix,List.getElem?_mapIdx,
      List.getElem?_map,Option.map_map,Function.comp_def,Option.map_some] using hmap
  have entry := transcript_entry_exact (AspisR33.protocolR33 D X) stored H pub
    (Messages.msgsOf D X pub stored parsed H) 40 j hj
  have estate := congrArg (Option.map (fun mc : LiteralTranscript.Message × LiteralTranscript.Challenge => mc.2.2)) entry
  simp only [Option.map_some] at estate
  exact (transcript_next_state (AspisR33.protocolR33 D X) stored H pub
    (Messages.msgsOf D X pub stored parsed H) j).trans (Option.some.inj (estate.symm.trans hmap'))

#print axioms causal_state_of_entry
/-- The guarded certificate slice supplies exactly the messages consumed by
schedule_rows; no caller message-alignment premise remains. -/
theorem context_certificate_messages
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Bytes → State)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : aspis_r1_cost_probe.verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (certificate : Slice U8) (hc : Join.CertificateSlice proof certificate) :
    ∀ b, b < 6 → ∃ m : SelectedTranscriptParams.Message,
      (AspisR33.protocolR33 D X).msg (codecModelBytes proof)
        (Messages.msgsOf D X mpub (codecModelBytes proof) parsed H) (34+b)
        (causalPrefix D X mpub (codecModelBytes proof) parsed H (34+b)) = .payload m ∧
      m.val = framed (finalRoundBytes certificate b) := by
  intro b hb
  obtain ⟨m,hm,hf⟩ := Messages.certificate_supplier D X mpub (codecModelBytes proof) parsed H
    certificate (certificate_slice_projection proof certificate hc) b
  refine ⟨m,?_,?_⟩
  · rw [AspisR33.message_off33 D X (codecModelBytes proof) _ (34+b) _ (by omega)]
    have h := Messages.msgsOf_off33 D X mpub (codecModelBytes proof) parsed H (34+b) (by omega)
    rw [h] at hm ⊢
    simp only [Messages.baseMsgs,show ¬(34+b=0) by omega,show ¬(34+b<33) by omega,
      show ¬(34+b=33) by omega,ite_false,LiteralTranscript.erase,
      TranscriptView.Message.payload.injEq] at hm ⊢
    exact congrArg LiteralTranscript.Message.payload hm
  · rw [← hf]
    congr 1
    apply Aeneas.Std.Slice.ext
    simp [Messages.nativeSlice,finalRoundBytes,List.slice]

#print axioms context_certificate_messages
#print axioms transcript_next_state
#print axioms causal_final_step
#print axioms pair_model_message
#print axioms schedule_rows
end AspisRefine.FinalRows
end
