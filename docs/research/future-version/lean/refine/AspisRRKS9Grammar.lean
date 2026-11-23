import AspisRRKS6Data
import AspisRR216Node

/-! RR-KS round 9, step 1: the frame grammar of the concrete decoder `decFinal`.

`decFinal a T` is `Starts.decAspis FinalByte.fin a T`: R1's byte decoder `dec` (rows 0 to 32), and,
where `dec` rejects, the final-row decoder `fin n` on a frame whose label row `n` is `33 .. 39`.

`decFinal_grammar`: if `decFinal a T` decodes at any table `T`, then `a` is
* an INITIALISATION frame, `InitFrame9 a`: `a = domain ++ [0] ++ lengthBytes P ++ pub ++ bytes c1`
  for a public byte string `pub` of length `P` and a state `c1`; its first byte is 85 and its length
  is `75 + P` (so at least 75); or
* an ABSORB frame, `RowShape a` (round 5): length at least 34, byte 32 equal to 0, byte 33 (the
  label, row `byte33 - 160`) in `161 .. 199`.

Bytes `0 .. 31` of an absorb frame are the running state (free, except that `decFinal_anchor`
shows some table cell answers exactly them), byte 32 is the absorb domain byte `0`, byte 33 the
label, bytes `34 ..` the message.  The squeeze frame `bytes s ++ [1]` and the advance frame
`bytes s ++ [2]` have 33 bytes and byte 32 equal to 1 or 2: rejected at every table
(`frames_rejected`).  Nothing here says that a frame of either shape decodes at any table; see
`AspisRRKS9Counter.frame66_decodes` for a decoding 66-byte frame. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS9
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open AspisRR.RoundKS5

/-- The initialisation frame: the P3 domain, a zero byte, a four-byte length, the public bytes and
the root state. -/
def InitFrame9 (a : Bytes) : Prop :=
  ∃ (pb : Bytes) (c1 : State),
    a = PublicInitFrame.domain ++ [0] ++ PublicInitFrame.lengthBytes pb.length ++ pb ++ bytes c1

theorem initFrame9_first (a : Bytes) (h : InitFrame9 a) : (a.getD 0 0).val = 85 := by
  obtain ⟨pb, c1, rfl⟩ := h
  simp [PublicInitFrame.domain]

theorem initFrame9_length (a : Bytes) (h : InitFrame9 a) : ∃ pb : Bytes, a.length = 75 + pb.length := by
  obtain ⟨pb, c1, rfl⟩ := h
  refine ⟨pb, ?_⟩
  simp [PublicInitFrame.domain, PublicInitFrame.lengthBytes_length, AspisV8R19.SourceDuplexStep.bytes_length]
  omega

/-- R1's byte decoder decodes only an initialisation frame or an absorb frame of row `1 .. 32`
(round 5's `dec_shape` with the initialisation frame spelled out). -/
theorem dec_grammar (a : Bytes) (T : Table Bytes State)
    (h : RecordedBinaryExperimentBin.dec a T ≠ none) :
    InitFrame9 a ∨
      (34 ≤ a.length ∧ a.getD 32 1 = 0 ∧ 161 ≤ (a.getD 33 0).val ∧ (a.getD 33 0).val ≤ 192) := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode at h
  cases hs : RawFullPublicSelection.select a T with
  | none => simp [hs] at h
  | some pub =>
    simp only [hs, Option.bind_some] at h
    unfold RawLiteralDecoderDensity.decode RawUnifiedDecoder.decode at h
    cases hc : CanonicalRawTrace.decode SelectedTranscriptParams.L a with
    | none => simp [hc] at h
    | some ac =>
      have hb : ac.1.toBytes = a := (CanonicalRawTrace.decode_iff _ a ac).1 hc
      simp only [hc, Option.bind_some] at h
      cases hu : UnifiedDecoder.decode SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub ac.1
          (RawBoundedTrace.table SelectedTranscriptParams.L T) with
      | none =>
        rw [RawUnifiedDecoder.atCanonical_none _ _ pub ac T hu] at h
        simp at h
      | some result =>
        obtain ⟨own, pend, g⟩ := result
        rcases unified_shape _ _ pub ac.1 _ own pend g hu with hinit | ⟨s, label, data, hp, hlo, hhi⟩
        · left
          obtain ⟨c1, hpar⟩ := Option.isSome_iff_exists.mp hinit
          have hsd := (PublicInitParse.parse_sound _ _ _ hpar).2
          rw [hb] at hsd
          exact ⟨pub.pubBytes, c1, hsd⟩
        · right
          obtain ⟨h34, h32, h33⟩ := parseAbsorb_shape ac.1 s label data hp
          rw [hb] at h34 h32 h33
          refine ⟨h34, h32, ?_, ?_⟩ <;> rw [h33] <;> unfold UnifiedLabels.row at hlo hhi <;> omega

/-- THE GRAMMAR OF `decFinal`: a decoded frame is an initialisation frame or an absorb frame with a
label in `161 .. 199`. -/
theorem decFinal_grammar (a : Bytes) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal a T ≠ none) : InitFrame9 a ∨ RowShape a := by
  unfold AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis at h
  cases hd : RecordedBinaryExperimentBin.dec a T with
  | some r =>
    have hne : RecordedBinaryExperimentBin.dec a T ≠ none := by simp [hd]
    rcases dec_grammar a T hne with h0 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, h3, by omega⟩
  | none =>
    simp only [hd] at h
    cases hf : AspisRows40.Starts.finalRow a with
    | none => simp [hf] at h
    | some n =>
      obtain ⟨h1, h2, h3, h4⟩ := finalRow_shape a n hf
      exact Or.inr ⟨h1, h2, by omega, h4⟩

/-- Rejection from the grammar: a frame that is neither an initialisation frame nor of the absorb
shape is rejected at every table. -/
theorem decFinal_none_grammar (a : Bytes) (T : Table Bytes State) (h1 : ¬ InitFrame9 a)
    (h2 : ¬ RowShape a) : AspisRows40.FinalStarts.decFinal a T = none := by
  by_contra h
  rcases decFinal_grammar a T h with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- A decoded frame is an initialisation frame, which has at least 75 bytes and begins with 85, or
an absorb frame with at least 34 bytes; in particular a frame of fewer than 34 bytes is never
decoded. -/
theorem decFinal_length_ge (a : Bytes) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal a T ≠ none) : 34 ≤ a.length := by
  rcases decFinal_grammar a T h with h1 | h1
  · obtain ⟨pb, hl⟩ := initFrame9_length a h1
    omega
  · exact h1.1

/-- A frame of fewer than 75 bytes that does not have the absorb shape is rejected, whatever its
first byte. -/
theorem decFinal_none_short (a : Bytes) (T : Table Bytes State) (hl : a.length < 75)
    (h2 : ¬ RowShape a) : AspisRows40.FinalStarts.decFinal a T = none := by
  apply decFinal_none_grammar a T _ h2
  intro hi
  obtain ⟨pb, hl'⟩ := initFrame9_length a hi
  omega

/-- The squeeze (challenge) and advance frames are rejected at every table. -/
theorem frames_rejected (s : State) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.challengeInput s) T = none ∧
    AspisRows40.FinalStarts.decFinal (AspisRR.Fixed.advanceInput s) T = none :=
  ⟨AspisRR.Round216.challenge_dead s T, AspisRR.Round216.advance_dead s T⟩

#print axioms initFrame9_first
#print axioms initFrame9_length
#print axioms dec_grammar
#print axioms decFinal_grammar
#print axioms decFinal_none_grammar
#print axioms decFinal_length_ge
#print axioms decFinal_none_short
#print axioms frames_rejected
end AspisRR.RoundKS9
end
