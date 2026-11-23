import AspisRows40FinalStarts

/-! RR-KS round 5, step 1a: what a frame must look like for the concrete decoder `decFinal` to
decode it.

`decFinal_shape`: if `decFinal a T` decodes, then, for every table `T`, either `a` starts with the
byte 85 (the first byte of the public-initialisation domain separator) or `a` is an absorb frame
(length at least 34, byte 32 equal to 0) whose label byte (byte 33) lies in `161 .. 199`, that is
its row lies in `1 .. 39`.  A frame whose label byte is at most 160 has row 0, and row 0 decodes
only an initialisation frame (`UnifiedInitialDecoder.decode_sound`); a frame of row at least 40
is rejected by the dispatch.  Nothing here says that a frame of the shape does decode. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS5
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- The absorb shape with a label byte of a row `1 .. 39`. -/
def RowShape (a : Bytes) : Prop :=
  34 ≤ a.length ∧ a.getD 32 1 = 0 ∧ 161 ≤ (a.getD 33 0).val ∧ (a.getD 33 0).val ≤ 199

section generic
variable {M Cv : Type} {L : Nat}

/-- R1's unified dispatcher decodes only an initialisation frame or an absorb frame of row
`1 .. 32`. -/
theorem unified_shape (p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L)
    (a : Addr L) (T : Table (Addr L) State) (own : BS (Addr L) State (List State))
    (pend : List (Addr L × Option State))
    (g : List State → List State → JointTranscriptView.Output M Cv L)
    (h : UnifiedDecoder.decode p hD pub a T = some (own, pend, g)) :
    (PublicInitParse.parse pub.pubBytes a).isSome = true ∨
      ∃ s label data, parseAbsorb a = some (s, label, data) ∧
        1 ≤ UnifiedLabels.row label ∧ UnifiedLabels.row label < 33 := by
  unfold UnifiedDecoder.decode at h
  by_cases hinit : (PublicInitParse.parse pub.pubBytes a).isSome = true
  · exact Or.inl hinit
  · right
    rw [if_neg hinit] at h
    cases hp : parseAbsorb a with
    | none => simp [hp] at h
    | some parsed =>
      obtain ⟨s, label, data⟩ := parsed
      simp only [hp, Option.bind_some] at h
      refine ⟨s, label, data, rfl, ?_, ?_⟩
      · by_contra hlt
        have h0 : UnifiedLabels.row label = 0 := by omega
        rw [h0] at h
        rw [UnifiedDecoder.component_initial] at h
        obtain ⟨o0, p0, g0, hd0, _⟩ := DecoderStateList.lift_sound _ _ _ _ _ _ h
        obtain ⟨c1, hpar, _⟩ := UnifiedInitialDecoder.decode_sound p hD pub a T o0 p0 g0 hd0
        exact hinit (by simp [hpar])
      · by_contra hge
        have hn := UnifiedDecoder.component_none p hD pub (UnifiedLabels.row label) (by omega)
        rw [hn] at h
        simp at h

end generic

/-- Bytes of a parsed absorb frame. -/
theorem parseAbsorb_shape {L : Nat} (a : Addr L) (s : State) (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (h : parseAbsorb a = some (s, label, data)) :
    34 ≤ a.toBytes.length ∧ a.toBytes.getD 32 1 = 0 ∧ a.toBytes.getD 33 0 = label := by
  unfold parseAbsorb at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.2.1⟩
  · simp at h

/-- R1's byte decoder decodes only an initialisation-prefixed frame or an absorb frame of row
`1 .. 32`. -/
theorem dec_shape (a : Bytes) (T : Table Bytes State)
    (h : RecordedBinaryExperimentBin.dec a T ≠ none) :
    (a.getD 0 0).val = 85 ∨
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
          rw [hsd]
          simp [PublicInitFrame.domain]
        · right
          obtain ⟨h34, h32, h33⟩ := parseAbsorb_shape ac.1 s label data hp
          rw [hb] at h34 h32 h33
          refine ⟨h34, h32, ?_, ?_⟩ <;> rw [h33] <;> unfold UnifiedLabels.row at hlo hhi <;> omega

/-- The final-row shape: a frame that `finalRow` assigns to a row `33 .. 39`. -/
theorem finalRow_shape (a : Bytes) (n : Nat) (h : AspisRows40.Starts.finalRow a = some n) :
    34 ≤ a.length ∧ a.getD 32 1 = 0 ∧ 193 ≤ (a.getD 33 0).val ∧ (a.getD 33 0).val ≤ 199 := by
  obtain ⟨s, label, data, hp, hrow, hlo, hhi⟩ := AspisRows40.Starts.finalRow_sound a n h
  unfold AspisRows40.Starts.parseBytes at hp
  split at hp
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    unfold UnifiedLabels.row at hrow
    refine ⟨hc.1, hc.2, ?_, ?_⟩ <;> rw [hp.2.1] <;> omega
  · simp at hp

/-- THE DECODED CLASS.  If the concrete decoder `decFinal` decodes the frame `a` at some table,
then `a` begins with the byte 85, or `a` has the absorb shape with a label byte in `161 .. 199`. -/
theorem decFinal_shape (a : Bytes) (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    (a.getD 0 0).val = 85 ∨ RowShape a := by
  unfold AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis at h
  cases hd : RecordedBinaryExperimentBin.dec a T with
  | some r =>
    have hne : RecordedBinaryExperimentBin.dec a T ≠ none := by simp [hd]
    rcases dec_shape a T hne with h0 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2, h3, by omega⟩
  | none =>
    simp only [hd] at h
    cases hf : AspisRows40.Starts.finalRow a with
    | none => simp [hf] at h
    | some n =>
      obtain ⟨h1, h2, h3, h4⟩ := finalRow_shape a n hf
      exact Or.inr ⟨h1, h2, by omega, h4⟩

/-- The contrapositive used for rejection: a first byte other than 85 and a label byte below 161
(or a short frame, or byte 32 not zero) is rejected at every table. -/
theorem decFinal_none (a : Bytes) (T : Table Bytes State) (h0 : (a.getD 0 0).val ≠ 85)
    (hs : ¬ RowShape a) : AspisRows40.FinalStarts.decFinal a T = none := by
  by_contra h
  rcases decFinal_shape a T h with h1 | h1
  · exact h0 h1
  · exact hs h1

#print axioms unified_shape
#print axioms parseAbsorb_shape
#print axioms dec_shape
#print axioms finalRow_shape
#print axioms decFinal_shape
#print axioms decFinal_none
end AspisRR.RoundKS5
end
