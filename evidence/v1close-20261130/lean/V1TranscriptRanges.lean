import V1ReplayTC

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def TranscriptRange (q : Block33 × Nat) : Prop :=
  match q.1 with
  | .prefixTranscript => q.2 < B40+44
  | .arithmetic => q.2 < 36
  | .opening => q.2 < B40+32
  | _ => False

theorem decoder_positions_range (q : Block33 × Nat) (h : q ∈ reads40) : TranscriptRange q := by
  have ha := A40_eq
  have hb := B40_eq
  simp only [reads40,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨r,hr,rfl⟩ := h
    change sqPrefix40 r < B40+44
    unfold sqPrefix40
    split <;> omega
  · obtain ⟨r,hr,rfl⟩ := h
    change 3*r+1 < 36
    omega
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> change _ < B40+32 <;> omega
  · obtain ⟨r,hr,rfl⟩ := h
    change B40+13+r < B40+32
    omega

theorem transcript_positions_range (i : Nat) (hi : i < 115) :
    TranscriptRange (transcriptCoordinateX i) := by
  have ha := A40_eq
  have hb := B40_eq
  unfold transcriptCoordinateX
  split
  · change 2*2^18-1 < B40+44
    omega
  · split
    · dsimp only
      split
      · change posPrefix40 ((i-1)/3) ((i-1)%3) < B40+44
        unfold posPrefix40
        split <;> omega
      · change 3*((i-1)/3-15)+(i-1)%3 < 36
        omega
    · split
      · change 0 < B40+32
        omega
      · split
        · dsimp only
          split <;> change _ < B40+32 <;> omega
        · split
          · change B40+12 < B40+32
            omega
          · split <;> change _ < B40+32 <;> omega

/-- Complete joint TC coverage follows from three explicit occurrence blocks.
The installed late-coverage theorem supplies these in the passing-guard branch. -/
theorem replayTC_coverage_from_blocks {O : Type} (p : Code33 O)
    (prefix : ∀ i, i < B40+44 → (.prefixTranscript,i) ∈ indexCover33 p)
    (arith : ∀ i, i < 36 → (.arithmetic,i) ∈ indexCover33 p)
    (opening : ∀ i, i < B40+32 → (.opening,i) ∈ indexCover33 p) : CoversReplayTC p := by
  intro q hq
  have hr : TranscriptRange q := by
    have h := (Finset.mem_filter.mp hq).1
    rcases Finset.mem_union.mp h with h | h
    · exact decoder_positions_range q (List.mem_toFinset.mp h)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact transcript_positions_range i (Finset.mem_range.mp hi)
  rcases q with ⟨b,i⟩
  cases b <;> simp only [TranscriptRange] at hr
  all_goals first | exact (False.elim hr) | exact prefix i hr | exact arith i hr | exact opening i hr

#print axioms decoder_positions_range
#print axioms transcript_positions_range
#print axioms replayTC_coverage_from_blocks
end V1Close
