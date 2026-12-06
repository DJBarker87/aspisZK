import RplPremB2aPredicates

/-! Bounded forty-row conformance for the exact 115-point reconstruction.
Tag 2 is explicit: the reconstruction uses OpeningFrame5.start 2. -/
noncomputable section
open Classical
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 PVSim.Causal PVSim.Prelude PTOP.ComposeReplayX

theorem row_frame40 (x : AspisRR.Public) (r : Row4) (hr : r.row < 40) :
    ∀ qa ∈ r.reads x, TranscriptFrame40 x qa.1 := by
  intro qa h
  simp only [Row4.reads,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨r.before,r.row,_,hr,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))

theorem opening_start_frame40 (x : AspisRR.Public) (s : State) :
    TranscriptFrame40 x (OpeningFrame5.start x.tag s).address := by
  have hd : PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" =
      RawTranscriptFrameBytes.openingDomain := by decide +kernel
  refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s,?_⟩)))
  simp only [OpeningFrame5.address,RawTranscriptFrameBytes.reseed,hd]

theorem block_frame40 (x : AspisRR.Public) (b : Block5) (hr : b.row < 40) :
    ∀ qa ∈ b.reads, TranscriptFrame40 x qa.1 := by
  intro qa h
  simp only [Block5.reads,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨b.before,b.row,_,hr,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))

theorem pair_frame40 (x : AspisRR.Public) (b : Pair5) :
    ∀ qa ∈ b.reads, TranscriptFrame40 x qa.1 := by
  intro qa h
  simp only [Pair5.reads,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))

theorem frame40_append (x : AspisRR.Public) (xs ys : List (Bytes × State))
    (hx : ∀ qa ∈ xs, TranscriptFrame40 x qa.1)
    (hy : ∀ qa ∈ ys, TranscriptFrame40 x qa.1) :
    ∀ qa ∈ xs ++ ys, TranscriptFrame40 x qa.1 := by
  intro qa h
  exact (List.mem_append.mp h).elim (hx qa) (hy qa)

theorem transcript_frame40 (x : AspisRR.Public) (tag : x.tag = 2)
    (pub : PVSim.Causal.Publication) (tc : PTOP.ComposeChallenge40P.Reader40) :
    ∀ qa ∈ transcriptLogX x pub tc, TranscriptFrame40 x qa.1 := by
  let g : GamePublication := ⟨pub,transcriptAnswersX tc⟩
  have hs : ∀ qa ∈ [(AspisRR.Repaired.frameAddress x (.start pub.roots.1),g.answer10 0)],
      TranscriptFrame40 x qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    exact Or.inl ⟨_,rfl⟩
  have hr : ∀ qa ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x),
      TranscriptFrame40 x qa.1 := by
    intro qa h
    obtain ⟨r,hm,hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range.mp hm
    exact row_frame40 x _ (by change r < 40; omega) qa hr
  have ht : ∀ qa ∈ [((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82)],
      TranscriptFrame40 x qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    simpa only [tag] using opening_start_frame40 x (g.answer10 81)
  have ho : ∀ qa ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads),
      TranscriptFrame40 x qa.1 := by
    intro qa h
    obtain ⟨r,hm,hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range'.mp hm
    exact block_frame40 x _ (by change r < 40; omega) qa hr
  have hq : ∀ qa ∈ (scanner10 g).reads, TranscriptFrame40 x qa.1 := by
    intro qa h
    change qa ∈ _ :: _ at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr (Or.inl ⟨(scanner10 g).before,31,_,by omega,rfl⟩)
    · obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
      exact pair_frame40 x _ qa hr
  exact frame40_append x _ _
    (frame40_append x _ _ (frame40_append x _ _ (frame40_append x _ _
      (frame40_append x _ _ hs hr) ht) ho) hq)
    (block_frame40 x _ (by change 32 < 40; omega))

/-- Native wire exposures require a concrete reconstruction binding. This
predicate does not assert a serializer inverse or that all 115 points are shown. -/
def ExposureFromTranscript (exposed : ManySpend2.AspisPublication.Publication → List Bytes) : Prop :=
  ∀ wire q, q ∈ exposed wire →
    wire.statement.tag = 2 ∧ ∃ pub tc, q ∈ (transcriptLogX wire.statement pub tc).map Prod.fst

theorem exposed_frame40_of_transcript
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (h : ExposureFromTranscript exposed) :
    ∀ wire q, q ∈ exposed wire → TranscriptFrame40 wire.statement q := by
  intro wire q hq
  obtain ⟨tag,pub,tc,hm⟩ := h wire q hq
  obtain ⟨qa,hqa,he⟩ := List.mem_map.mp hm
  exact he ▸ transcript_frame40 wire.statement tag pub tc qa hqa
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.transcript_frame40
#print axioms ManySpend.RplPrem.B2a.exposed_frame40_of_transcript
