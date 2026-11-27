import AspisRRKS5Decode

/-! RR-KS round 6, step 1b: the concrete decoder ignores the bytes of the message of the frame it
decodes (rows 1 to 25 and 27 to 31).

`dec_data_sub`: let `p` be the selected transcript parameters, `s` a state, `n` a row number with
`1 <= n <= 31` and `n <> 26`, and `d`, `d'` two data strings of length at most `p.D`.  If R1's byte
decoder decodes the absorb frame `(s, label n, d)` at a table `T`, it decodes the absorb frame
`(s, label n, d')` at the same table.  The decoded completions differ (own read, pending reads and
the output map are those of the parsed context); only whether the frame decodes is compared.

Why the statement is true: the public selector and the typed decoders of these rows read the
frame through `parseAbsorb` and recover the context from the state `s` and the table; the message
of the frame itself is read last, by `IndexedMessage.read`, which accepts every data string of
length at most `p.D` whose label is the row's label.  Rows 26 (reseed frame), 32 (joint row) and 33
to 39 (final rows) are not covered by this module.

This is a local decoder lemma.  It does not construct a table at which any frame decodes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS6
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.CanonicalAddressEmbedding

section generic
variable {M Cv : Type} {L : Nat}

theorem read_enc (p : Params M Cv L) (i : Nat) (label : AspisV8R19.DuplexFrames.Byte) (m : M)
    (h : label = p.lbl i) : IndexedMessage.read p i label (p.enc m) = some m := by
  subst h
  exact IndexedMessage.read_encoded p i m

/-- A context parsed from an absorb frame is parsed from the same frame with its message replaced
by any encoded message (opening parser, used by rows 27 to 31). -/
theorem open_parse_sub (p : Params M Cv L) (pub : UnifiedSampler.Public L) (s : State) (i : Nat)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : M) (T : Table (Addr L) State)
    (ctx : UnifiedSemanticContext.Context M)
    (h : UnifiedOpeningDecoder.parse p pub (absorbA p s (p.lbl i) d hd) T = some ctx) :
    UnifiedOpeningDecoder.parse p pub (absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) T =
      some ⟨ctx.c1, ctx.records, m'⟩ := by
  obtain ⟨endpoint, label, data, habs, htyped, hread⟩ :=
    UnifiedOpeningDecoder.parse_sound p pub _ T ctx h
  rw [parseAbsorb_absorbA] at habs
  simp only [Option.some.injEq, Prod.mk.injEq] at habs
  obtain ⟨rfl, rfl, rfl⟩ := habs
  have hlab := (IndexedMessage.read_sound p _ _ _ _ hread).1
  exact UnifiedOpeningDecoder.parse_of_checks p pub _ T s (p.lbl i) (p.enc m') ctx.c1
    ctx.records m' (parseAbsorb_absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) htyped
    (read_enc p _ _ m' hlab)

theorem sem_sub (p : Params M Cv L) (pub : UnifiedSampler.Public L) (s : State) (i : Nat)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : M) (T : Table (Addr L) State)
    (h : UnifiedSemanticDecoder.decode p pub (absorbA p s (p.lbl i) d hd) T ≠ none) :
    UnifiedSemanticDecoder.decode p pub (absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) T ≠ none := by
  obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨own, pend, g⟩ := res
  obtain ⟨ctx, hp, hlo, hhi, _⟩ := UnifiedSemanticDecoder.decode_sound p pub _ T own pend g hres
  obtain ⟨endpoint, label, data, habs, htyped, hread⟩ :=
    UnifiedSemanticContext.parse_sound p pub.pubBytes _ T ctx hp
  rw [parseAbsorb_absorbA] at habs
  simp only [Option.some.injEq, Prod.mk.injEq] at habs
  obtain ⟨rfl, rfl, rfl⟩ := habs
  have hlab := (IndexedMessage.read_sound p _ _ _ _ hread).1
  have hp' := UnifiedSemanticContext.parse_of_checks p pub.pubBytes
    (absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) T s (p.lbl i) (p.enc m') ctx.c1 ctx.records m'
    (parseAbsorb_absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) htyped (read_enc p _ _ m' hlab)
  rw [UnifiedSemanticDecoder.decode_of_parse p pub _ T ⟨ctx.c1, ctx.records, m'⟩ hp' hlo hhi]
  simp

theorem opening_sub (p : Params M Cv L) (pub : UnifiedSampler.Public L) (s : State) (i : Nat)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : M) (T : Table (Addr L) State)
    (h : UnifiedOpeningDecoder.decode p pub (absorbA p s (p.lbl i) d hd) T ≠ none) :
    UnifiedOpeningDecoder.decode p pub (absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) T ≠ none := by
  obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨own, pend, g⟩ := res
  obtain ⟨ctx, hp, hlo, hhi, _⟩ := UnifiedOpeningDecoder.decode_sound p pub _ T own pend g hres
  have hp' := open_parse_sub p pub s i d hd m' T ctx hp
  rw [UnifiedOpeningDecoder.decode_of_parse p pub _ T ⟨ctx.c1, ctx.records, m'⟩ hp' hlo hhi]
  simp

theorem query_sub (p : Params M Cv L) (pub : UnifiedSampler.Public L) (s : State) (i : Nat)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : M) (T : Table (Addr L) State)
    (h : UnifiedQueryDecoder.decode p pub (absorbA p s (p.lbl i) d hd) T ≠ none) :
    UnifiedQueryDecoder.decode p pub (absorbA p s (p.lbl i) (p.enc m') (p.encLen m')) T ≠ none := by
  obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨own, pend, g⟩ := res
  obtain ⟨ctx, hp, hlen, _⟩ := UnifiedQueryDecoder.decode_sound p pub _ T own pend g hres
  have hp' := open_parse_sub p pub s i d hd m' T ctx hp
  rw [UnifiedQueryDecoder.decode_of_parse p pub _ T ⟨ctx.c1, ctx.records, m'⟩ hp' hlen]
  simp

theorem lift_ne_none {X Mt C I A : Type} [Inhabited A]
    (dec : Dec X Mt C I A A) (a : I) (T : Table I A) :
    DecoderStateList.lift dec a T ≠ none ↔ dec a T ≠ none := by
  unfold DecoderStateList.lift
  cases dec a T <;> simp

end generic

abbrev p := SelectedTranscriptParams.params
abbrev L := SelectedTranscriptParams.L

theorem hD : 5 ≤ p.D := by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]

theorem lbl_eq (n : Nat) : p.lbl n = UnifiedLabels.label n := AspisRows40.Labels.params_lbl n

/-- The public selector does not read the message of an absorb frame of row `1 .. 31`. -/
theorem sel_indep (s : State) (n : Nat) (h31 : n ≤ 31) (e e' : Bytes) (he : e.length ≤ p.D)
    (he' : e'.length ≤ p.D) (T' : Table (Addr L) State) :
    FullPublicSelection.select p (absorbA p s (p.lbl n) e he) T' =
      FullPublicSelection.select p (absorbA p s (p.lbl n) e' he') T' := by
  by_cases h : n ≤ 26
  · rw [FullPublicSelection.early p T' s e he n h (lbl_eq n),
      FullPublicSelection.early p T' s e' he' n h (lbl_eq n),
      EarlyPublicSelection.ordinary_absorb, EarlyPublicSelection.ordinary_absorb]
  · rw [FullPublicSelection.opening p T' s e he n (by omega) h31 (lbl_eq n),
      FullPublicSelection.opening p T' s e' he' n (by omega) h31 (lbl_eq n)]

/-- The component decoder of row `n` (not 26) keeps decoding when the message is replaced. -/
theorem component_sub (pub : UnifiedSampler.Public L) (s : State) (n : Nat) (h1 : 1 ≤ n)
    (h31 : n ≤ 31) (h26 : n ≠ 26) (d : Bytes) (hd : d.length ≤ p.D) (m' : SelectedTranscriptParams.Message)
    (T : Table (Addr L) State)
    (h : UnifiedDecoder.component p hD pub n (absorbA p s (p.lbl n) d hd) T ≠ none) :
    UnifiedDecoder.component p hD pub n (absorbA p s (p.lbl n) (p.enc m') (p.encLen m')) T ≠ none := by
  by_cases hs : n < 26
  · rw [UnifiedDecoder.component_semantic p hD pub n (by omega) hs] at h ⊢
    exact (lift_ne_none _ _ _).2 (sem_sub p pub s n d hd m' T ((lift_ne_none _ _ _).1 h))
  by_cases ho : n < 31
  · rw [UnifiedDecoder.component_opening p hD pub n (by omega) ho] at h ⊢
    exact (lift_ne_none _ _ _).2 (opening_sub p pub s n d hd m' T ((lift_ne_none _ _ _).1 h))
  · have h31' : n = 31 := by omega
    subst h31'
    rw [UnifiedDecoder.component_query p hD pub] at h ⊢
    exact query_sub p pub s 31 d hd m' T h

/-- The byte decoder decodes exactly when a statement is selected and the raw unified decoder
decodes at it. -/
theorem dec_ne_none_iff (a : Bytes) (T : Table Bytes State) :
    RecordedBinaryExperimentBin.dec a T ≠ none ↔
      ∃ pub, RawFullPublicSelection.select a T = some pub ∧
        RawUnifiedDecoder.decode p hD pub a T ≠ none := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode
  cases hs : RawFullPublicSelection.select a T with
  | none => simp
  | some pub =>
    simp only [Option.bind_some]
    unfold RawLiteralDecoderDensity.decode
    cases hr : RawUnifiedDecoder.decode p hD pub a T <;> simp [hr]

/-- THE DATA SUBSTITUTION: R1's byte decoder decodes the absorb frame `(s, label n, d')` at `T`
whenever it decodes the absorb frame `(s, label n, d)` at `T`, for rows `1 .. 31` other than 26
and every `d'` that is an encoded message. -/
theorem dec_sub (s : State) (n : Nat) (h1 : 1 ≤ n) (h31 : n ≤ 31) (h26 : n ≠ 26)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : SelectedTranscriptParams.Message)
    (T : Table Bytes State)
    (h : RecordedBinaryExperimentBin.dec (absorbA p s (p.lbl n) d hd).toBytes T ≠ none) :
    RecordedBinaryExperimentBin.dec
      (absorbA p s (p.lbl n) (p.enc m') (p.encLen m')).toBytes T ≠ none := by
  have hc : ∀ (e : Bytes) (he : e.length ≤ p.D),
      CanonicalByteAddress.Canonical (absorbA p s (p.lbl n) e he) :=
    fun e he => CanonicalByteAddress.canonical_ofBytes _ _
  let ac : AddrC L := ⟨absorbA p s (p.lbl n) d hd, hc d hd⟩
  let ac' : AddrC L := ⟨absorbA p s (p.lbl n) (p.enc m') (p.encLen m'), hc _ _⟩
  have e1 : (absorbA p s (p.lbl n) d hd).toBytes = toBytes ac := rfl
  have e2 : (absorbA p s (p.lbl n) (p.enc m') (p.encLen m')).toBytes = toBytes ac' := rfl
  rw [e1] at h
  rw [e2]
  obtain ⟨pub, hsel, hraw⟩ := (dec_ne_none_iff _ _).1 h
  refine (dec_ne_none_iff _ _).2 ⟨pub, ?_, ?_⟩
  · unfold RawFullPublicSelection.select at hsel ⊢
    rw [RawPublicSelectionLift.of_canonical] at hsel ⊢
    exact (sel_indep s n h31 d (p.enc m') hd (p.encLen m') _).symm.trans hsel
  · rw [RawUnifiedDecoder.decode_of_canonical] at hraw ⊢
    have hu : UnifiedDecoder.decode p hD pub (absorbA p s (p.lbl n) d hd)
        (RawBoundedTrace.table L T) ≠ none := by
      intro hn
      exact hraw (RawUnifiedDecoder.atCanonical_none p hD pub ac T hn)
    rw [UnifiedDecoder.decode_of_absorb p hD pub _ s n d hd (by omega) (lbl_eq n)] at hu
    have hu' := component_sub pub s n h1 h31 h26 d hd m' _ hu
    rw [← UnifiedDecoder.decode_of_absorb p hD pub _ s n _ (p.encLen m') (by omega)
      (lbl_eq n)] at hu'
    obtain ⟨res, hres⟩ := Option.ne_none_iff_exists'.mp hu'
    obtain ⟨s0, ps, g⟩ := res
    rw [RawUnifiedDecoder.atCanonical_of_decode p hD pub ac' T s0 ps g hres]
    simp

/-- The same for the concrete decoder `decFinal`: a frame of row `1 .. 31` has no final-row
dispatch, so `decFinal` is R1's byte decoder on it. -/
theorem decFinal_sub (s : State) (n : Nat) (h1 : 1 ≤ n) (h31 : n ≤ 31) (h26 : n ≠ 26)
    (d : Bytes) (hd : d.length ≤ p.D) (m' : SelectedTranscriptParams.Message)
    (T : Table Bytes State)
    (h : AspisRows40.FinalStarts.decFinal (absorbA p s (p.lbl n) d hd).toBytes T ≠ none) :
    AspisRows40.FinalStarts.decFinal
      (absorbA p s (p.lbl n) (p.enc m') (p.encLen m')).toBytes T ≠ none := by
  have hf : ∀ (e : Bytes) (he : e.length ≤ p.D),
      AspisRows40.Starts.finalRow (absorbA p s (p.lbl n) e he).toBytes = none := by
    intro e he
    rw [AspisRows40.Starts.finalRow_absorb s n (by omega) e he, if_neg (by omega)]
  have hd0 : RecordedBinaryExperimentBin.dec (absorbA p s (p.lbl n) d hd).toBytes T ≠ none := by
    intro hn
    apply h
    unfold AspisRows40.FinalStarts.decFinal
    exact AspisRows40.Starts.decAspis_none _ _ T hn (hf d hd)
  have h' := dec_sub s n h1 h31 h26 d hd m' T hd0
  unfold AspisRows40.FinalStarts.decFinal
  rw [AspisRows40.Starts.decAspis_of_r1 _ _ T h']
  exact h'

#print axioms read_enc
#print axioms open_parse_sub
#print axioms sem_sub
#print axioms opening_sub
#print axioms query_sub
#print axioms sel_indep
#print axioms component_sub
#print axioms dec_ne_none_iff
#print axioms dec_sub
#print axioms decFinal_sub

end AspisRR.RoundKS6
end
