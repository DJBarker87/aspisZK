import AspisPinnedTranscriptState30
import AspisPinnedTranscriptFrame31
import AspisPinnedQueryDecode
import AspisHonestCausalTranscript
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] semanticRows AspisR33.transcriptR33
/-- The source-normalized literal query row, including its absorb and all
speculative reads. Selection uses the unchanged capped scanOut. -/
def pinnedQueryChallengeProgram : Program Bytes State LiteralTranscript.Challenge :=
  .ask request0095 (fun st => Operations.pairs
    (fun bs xs => UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 bs xs st))
    8 st [] [])

/-- Program equality at the actual reached prefix. The sole hypothesis is the
finite F1B agreement; for real SHA-256 this is MEASURED, not proved. -/
theorem actual_query_program_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram =
      pinnedQueryChallengeProgram := by
  rw [← Operations.row_eq]
  simp only [Operations.row, row31Erased, show (31:Nat) ≠ 26 by omega,
    ite_false, ite_true]
  rw [transcript_state31_of_recorded D E H h, frame31Address]
  rfl

theorem query_challenge_program_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H pinnedQueryChallengeProgram).2 = (.queries (.ok queryNumbers),reply0101) := by
  rw [pinnedQueryChallengeProgram, ask_result, recorded_answer0095 H h]
  rw [operation_pair_step H _ 7 reply0095 reply0096 reply0097 _ _
    (by change H request0096 = reply0096; exact recorded_answer0096 H h)
    (by change H request0097 = reply0097; exact recorded_answer0097 H h)]
  rw [operation_pair_step H _ 6 reply0097 reply0098 reply0099 _ _
    (by change H request0098 = reply0098; exact recorded_answer0098 H h)
    (by change H request0099 = reply0099; exact recorded_answer0099 H h)]
  rw [operation_pair_step H _ 5 reply0099 reply0100 reply0101 _ _
    (by change H request0100 = reply0100; exact recorded_answer0100 H h)
    (by change H request0101 = reply0101; exact recorded_answer0101 H h)]
  rw [operation_pair_step H _ 4 reply0101 reply0102 reply0103 _ _
    (by change H request0102 = reply0102; exact recorded_answer0102 H h)
    (by change H request0103 = reply0103; exact recorded_answer0103 H h)]
  rw [operation_pair_step H _ 3 reply0103 reply0104 reply0105 _ _
    (by change H request0104 = reply0104; exact recorded_answer0104 H h)
    (by change H request0105 = reply0105; exact recorded_answer0105 H h)]
  rw [operation_pair_step H _ 2 reply0105 reply0106 reply0107 _ _
    (by change H request0106 = reply0106; exact recorded_answer0106 H h)
    (by change H request0107 = reply0107; exact recorded_answer0107 H h)]
  rw [operation_pair_step H _ 1 reply0107 reply0108 reply0109 _ _
    (by change H request0108 = reply0108; exact recorded_answer0108 H h)
    (by change H request0109 = reply0109; exact recorded_answer0109 H h)]
  rw [operation_pair_step H _ 0 reply0109 reply0110 reply0111 _ _
    (by change H request0110 = reply0110; exact recorded_answer0110 H h)
    (by change H request0111 = reply0111; exact recorded_answer0111 H h)]
  change UnifiedSampler.liftQuery (R0C.V3.Q22.scanOut 8 R0C.V3.Q22.q0 queryBlocks queryAdvances reply0095) = _
  rw [query_selected]
  rfl
theorem query_challenge_trace_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H pinnedQueryChallengeProgram).1 =
      [pair0095,pair0096,pair0097,pair0098,pair0099,pair0100,pair0101,pair0102,
       pair0103,pair0104,pair0105,pair0106,pair0107,pair0108,pair0109,pair0110,pair0111] := by
  change (request0095,H request0095)::(eval H (Operations.pairs _ 8 (H request0095) [] [])).1 = _
  rw [recorded_answer0095 H h]
  rw [operation_pair_trace H _ 7 reply0095 reply0096 reply0097 _ _
    (by change H request0096 = reply0096; exact recorded_answer0096 H h)
    (by change H request0097 = reply0097; exact recorded_answer0097 H h)]
  rw [operation_pair_trace H _ 6 reply0097 reply0098 reply0099 _ _
    (by change H request0098 = reply0098; exact recorded_answer0098 H h)
    (by change H request0099 = reply0099; exact recorded_answer0099 H h)]
  rw [operation_pair_trace H _ 5 reply0099 reply0100 reply0101 _ _
    (by change H request0100 = reply0100; exact recorded_answer0100 H h)
    (by change H request0101 = reply0101; exact recorded_answer0101 H h)]
  rw [operation_pair_trace H _ 4 reply0101 reply0102 reply0103 _ _
    (by change H request0102 = reply0102; exact recorded_answer0102 H h)
    (by change H request0103 = reply0103; exact recorded_answer0103 H h)]
  rw [operation_pair_trace H _ 3 reply0103 reply0104 reply0105 _ _
    (by change H request0104 = reply0104; exact recorded_answer0104 H h)
    (by change H request0105 = reply0105; exact recorded_answer0105 H h)]
  rw [operation_pair_trace H _ 2 reply0105 reply0106 reply0107 _ _
    (by change H request0106 = reply0106; exact recorded_answer0106 H h)
    (by change H request0107 = reply0107; exact recorded_answer0107 H h)]
  rw [operation_pair_trace H _ 1 reply0107 reply0108 reply0109 _ _
    (by change H request0108 = reply0108; exact recorded_answer0108 H h)
    (by change H request0109 = reply0109; exact recorded_answer0109 H h)]
  rw [operation_pair_trace H _ 0 reply0109 reply0110 reply0111 _ _
    (by change H request0110 = reply0110; exact recorded_answer0110 H h)
    (by change H request0111 = reply0111; exact recorded_answer0111 H h)]
  rfl
theorem actual_query_challenge_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram).2 =
      (.queries (.ok queryNumbers),reply0101) := by
  rw [actual_query_program_of_recorded D E H h]
  exact query_challenge_program_of_recorded H h

/-- The actual forty-row transcript's strict query reader returns the same
ordered coordinate function used by all three merged-slot certificates. -/
theorem actual_queries_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    LiteralQueryRead.queriesAt (pinnedTranscript D E H 40).rounds 31 = some pinnedQueries := by
  have entry := HonestCausalTranscript.transcript_entry (AspisR33.protocolR33 D E)
    pinnedInput.stored H pinnedInput.statement pinnedInput.proof 40 31 (by omega)
  dsimp only at entry
  rw [AspisR33.message_off33 D E pinnedInput.stored pinnedInput.proof 31 _ (by omega)] at entry
  rw [LiteralQueryRead.queriesAt, entry]
  change (match (eval H (LiteralByteSampler.samp 31 (pinnedTranscript D E H 31) (pinnedInput.proof 31)).toProgram).2.1 with
    | .queries (.ok xs) => LiteralQueryRead.decode xs
    | _ => none) = some pinnedQueries
  rw [actual_query_challenge_of_recorded D E H h]
  exact query_numbers_decode

#print axioms actual_query_program_of_recorded
#print axioms query_challenge_program_of_recorded
#print axioms query_challenge_trace_of_recorded
#print axioms actual_query_challenge_of_recorded
#print axioms actual_queries_of_recorded
end AspisRefine.Pinned
