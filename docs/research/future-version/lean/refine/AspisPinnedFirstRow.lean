import AspisPinnedInput

/-! Exact first-row queries of the causal model runner, conditional only on
finite recorded agreement. No evaluation of the pinned verifier is used. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1

theorem first_row_trace_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (AspisR33.chainR33 (AspisR33.protocolR33 D E)
      pinnedInput.stored H pinnedInput.statement pinnedInput.proof 0).toProgram).1 =
      [pair0000,pair0001,pair0002,pair0003] := by
  change (eval H (LiteralByteSampler.samp 0 ⟨pinnedPublic,[]⟩
    (pinnedInput.proof 0)).toProgram).1 = _
  rw [pinned_message_zero, PinnedCertificates.initial_trace]
  change [(request0000,H request0000),
    (bytes (H request0000) ++ [0,160,0,0,0,0,0],
      H (bytes (H request0000) ++ [0,160,0,0,0,0,0])),
    (bytes (H (bytes (H request0000) ++ [0,160,0,0,0,0,0])) ++ [1],
      H (bytes (H (bytes (H request0000) ++ [0,160,0,0,0,0,0])) ++ [1])),
    (bytes (H (bytes (H request0000) ++ [0,160,0,0,0,0,0])) ++ [2],
      H (bytes (H (bytes (H request0000) ++ [0,160,0,0,0,0,0])) ++ [2]))] = _
  rw [answer0000 H h]
  change [(request0000,reply0000),(request0001,H request0001),
    (bytes (H request0001) ++ [1],H (bytes (H request0001) ++ [1])),
    (bytes (H request0001) ++ [2],H (bytes (H request0001) ++ [2]))] = _
  rw [answer0001 H h]
  change [(request0000,reply0000),(request0001,reply0001),
    (request0002,H request0002),(request0003,H request0003)] = _
  rw [answer0002 H h, answer0003 H h]
  rfl

theorem first_row_addresses_of_recorded (D : LiteralByteProtocol.Decoder)
    (E : LiteralByteProtocol.Extractor) (H : Bytes → State) (h : RecordedAgreement H) :
    ∀ q ∈ (eval H (AspisR33.chainR33 (AspisR33.protocolR33 D E)
      pinnedInput.stored H pinnedInput.statement pinnedInput.proof 0).toProgram).1,
      q ∈ recordedPairs := by
  rw [first_row_trace_of_recorded D E H h]
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact pairs00_subset pair0000_mem
  · exact pairs00_subset pair0001_mem
  · exact pairs00_subset pair0002_mem
  · exact pairs00_subset pair0003_mem

#print axioms first_row_trace_of_recorded
#print axioms first_row_addresses_of_recorded
end AspisRefine.Pinned
